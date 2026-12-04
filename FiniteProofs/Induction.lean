import FiniteProofs.Generalisation

/-!
# Section 2: Induction
-/

namespace FiniteProofs.N

/-- `0 + n = n` by induction, with the tactic. -/
theorem zero_add : ∀ n : N, 0 + n = n := by
  intro n
  induction n with
  | zero => rfl                                   -- 0 + 0 = 0, first equation
  | succ m ih =>                                  -- 0 + (m + 1) = (0 + m) + 1 = m + 1
    show succ (0 + m) = succ m
    rw [ih]

/-- The same proof as a term. `N.rec` is the recursor Lean derives from the two
constructors: a base case, and a step from a proof for `m` to a proof for `m + 1`.
Applied to a number `k`, it runs the step `k` times. -/
theorem zero_add' : ∀ n : N, 0 + n = n :=
  fun n => N.rec (motive := fun n => 0 + n = n)
    rfl
    (fun _ ih => congrArg succ ih)
    n

/-! ## Induction as a least fixpoint

A set of numbers is a predicate `N → Prop`. One round of building is
`F(X) = {0} ∪ {n + 1 | n ∈ X}`. A set is *closed* when `F(X) ⊆ X`. -/

/-- One round of building: add 0, and the successor of everything already in. -/
def F (X : N → Prop) : N → Prop :=
  fun n => n = zero ∨ ∃ m, X m ∧ n = succ m

/-- `X` is closed when one more round adds nothing new. -/
def Closed (X : N → Prop) : Prop :=
  ∀ n, F X n → X n

/-- Every number is in every closed set: the least fixpoint fits inside any
closed set. This is induction restated. -/
theorem least_closed (X : N → Prop) (h : Closed X) : ∀ n, X n := by
  intro n
  induction n with
  | zero => exact h zero (Or.inl rfl)
  | succ m ih => exact h (succ m) (Or.inr ⟨m, ih, rfl⟩)

/-- The set of all numbers is a fixpoint of `F`: applying a round to it changes nothing. -/
theorem univ_fixpoint (n : N) : F (fun _ => True) n ↔ True := by
  constructor
  · intro _; trivial
  · intro _
    cases n with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ⟨m, trivial, rfl⟩

/-- `0 + n = n` again, through `least_closed`: the property is a closed set. -/
example : ∀ n : N, 0 + n = n :=
  least_closed (fun n => 0 + n = n) <| by
    rintro n (rfl | ⟨m, ih, rfl⟩)
    · rfl
    · exact congrArg succ ih

end FiniteProofs.N
