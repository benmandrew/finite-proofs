/-!
# Section 3: Strong induction

From here on the post uses Lean's built-in `Nat`, whose addition is defined by
the same two equations as `N` in section 1.
-/

namespace FiniteProofs

/-- Strong induction: to prove `P n` for every `n`, prove `P n` while assuming
`P m` for every `m < n`. There is no separate base case.

Derived from ordinary induction on `Q k := ∀ m < k, P m`, which carries every
earlier case forward instead of only the last one. -/
theorem strong_induction (P : Nat → Prop)
    (step : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have hQ : ∀ k, ∀ m, m < k → P m := by
    intro k
    induction k with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ k ih =>
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
      · exact ih m h
      · exact step m ih
  intro n
  exact hQ (n + 1) n (Nat.lt_succ_self n)

/-- `p` is prime: at least 2, and its only divisors are 1 and itself. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- The product of a list of numbers. -/
def prod : List Nat → Nat
  | [] => 1
  | x :: xs => x * prod xs

theorem prod_append (xs ys : List Nat) : prod (xs ++ ys) = prod xs * prod ys := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih => simp [prod, ih, Nat.mul_assoc]

/-- A number of at least 2 that is not prime splits as `a * b` with both factors
between 2 and `n - 1`. -/
theorem split_of_not_prime (n : Nat) (hn : 2 ≤ n) (hp : ¬ Prime n) :
    ∃ a b, 2 ≤ a ∧ a < n ∧ 2 ≤ b ∧ b < n ∧ a * b = n := by
  have : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
    false_or_by_contra
    rename_i h
    exact hp ⟨hn, fun d hd => by
      by_cases h1 : d = 1
      · exact Or.inl h1
      · exact Or.inr (Classical.byContradiction fun h2 => h ⟨d, hd, h1, h2⟩)⟩
  obtain ⟨a, ⟨b, rfl⟩, ha1, han⟩ := this
  have hb0 : b ≠ 0 := by rintro rfl; simp at hn
  have ha0 : a ≠ 0 := by rintro rfl; simp at hn
  have hb1 : b ≠ 1 := by rintro rfl; simp at han
  refine ⟨a, b, by omega, ?_, by omega, ?_, rfl⟩
  · have := Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb0)
    omega
  · have : 2 * b ≤ a * b := Nat.mul_le_mul_right b (by omega)
    omega

/-- Every number of at least 2 is a product of primes. Ordinary induction would
offer only the case `n - 1`; the proof needs the cases `a` and `b`. -/
theorem prime_factorisation :
    ∀ n, 2 ≤ n → ∃ ps : List Nat, (∀ p ∈ ps, Prime p) ∧ prod ps = n := by
  refine strong_induction _ fun n ih hn => ?_
  by_cases hp : Prime n
  · exact ⟨[n], by simpa using hp, by simp [prod]⟩
  · obtain ⟨a, b, ha2, han, hb2, hbn, rfl⟩ := split_of_not_prime n hn hp
    obtain ⟨xs, hxs, rfl⟩ := ih a han ha2
    obtain ⟨ys, hys, rfl⟩ := ih b hbn hb2
    refine ⟨xs ++ ys, ?_, prod_append xs ys⟩
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hxs p h
    · exact hys p h

end FiniteProofs
