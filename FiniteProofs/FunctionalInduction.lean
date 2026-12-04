/-!
# Section 5: Functional induction
-/

namespace FiniteProofs

/-- Ackermann's function. The calls decrease in the lexicographic order on
pairs: `m` first, then `n`. -/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

/-- Functional induction: one case per equation of `ack`, with a hypothesis for
each recursive call. Lean generates `ack.induct` from the termination proof. -/
theorem ack_gt (m n : Nat) : n < ack m n := by
  induction m, n using ack.induct with
  | case1 n => simp [ack]
  | case2 m ih => simp only [ack]; omega
  | case3 m n ih_inner ih_outer => simp only [ack]; omega

/-- The same theorem by nested induction: outer on `m`, inner on `n`. -/
theorem ack_gt' : ∀ m n, n < ack m n := by
  intro m
  induction m with
  | zero => intro n; simp [ack]
  | succ m ihm =>
    intro n
    induction n with
    | zero => simp only [ack]; have := ihm 1; omega
    | succ n ihn => simp only [ack]; have := ihm (ack (m + 1) n); omega

end FiniteProofs
