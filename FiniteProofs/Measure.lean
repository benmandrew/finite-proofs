import FiniteProofs.StrongInduction

/-!
# Section 4: Measure induction
-/

namespace FiniteProofs

/-- Merge two lists. Some calls shorten `xs` and others shorten `ys`; every call
shortens the two together, which is how Lean accepts that it terminates. -/
def merge : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys
termination_by xs ys => xs.length + ys.length

/-- Measure induction: strong induction on `μ a` for a measure `μ : α → Nat`. -/
theorem measure_induction {α : Type} (μ : α → Nat) (P : α → Prop)
    (step : ∀ a, (∀ b, μ b < μ a → P b) → P a) : ∀ a, P a := by
  have h : ∀ k, ∀ a, μ a = k → P a :=
    strong_induction _ fun k ih a ha =>
      step a fun b hb => ih (μ b) (ha ▸ hb) b rfl
  exact fun a => h (μ a) a rfl

/-- Induction on `xs` alone gets stuck in the `else` branch, where `xs` does not
shrink, and induction on `ys` gets stuck in the `then` branch. The measure
`length xs + length ys` drops by one on every call. -/
theorem length_merge (xs ys : List Nat) :
    (merge xs ys).length = xs.length + ys.length := by
  have := measure_induction (fun p : List Nat × List Nat => p.1.length + p.2.length)
    (fun p => (merge p.1 p.2).length = p.1.length + p.2.length)
    (by
      rintro ⟨xs, ys⟩ ih
      match xs, ys with
      | [], ys => simp [merge]
      | x :: xs, [] => simp [merge]
      | x :: xs, y :: ys =>
        unfold merge
        split
        · have := ih (xs, y :: ys) (by simp)
          simp only [List.length_cons] at this ⊢
          omega
        · have := ih (x :: xs, ys) (by simp)
          simp only [List.length_cons] at this ⊢
          omega)
  exact this (xs, ys)

end FiniteProofs
