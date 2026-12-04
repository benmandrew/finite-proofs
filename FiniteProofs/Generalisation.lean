/-!
# Section 1: Generalisation

The natural numbers and addition, defined here so the equations match the post.
Addition recurses on its second argument:

    n + 0       = n
    n + (m + 1) = (n + m) + 1
-/

namespace FiniteProofs

inductive N where
  | zero : N
  | succ : N → N
  deriving Repr

namespace N

def add : N → N → N
  | n, zero => n
  | n, succ m => succ (add n m)

instance : Add N := ⟨add⟩
instance : OfNat N 0 := ⟨zero⟩
instance : OfNat N 1 := ⟨succ zero⟩

theorem add_zero_eq (n : N) : n + 0 = n := rfl
theorem add_succ_eq (n m : N) : n + succ m = succ (n + m) := rfl

def ofNat : Nat → N
  | 0 => zero
  | k + 1 => succ (ofNat k)

/-- The whole proof: a function that returns `refl` for any `n`.
The first equation rewrites `n + 0` to `n` before anything is known about `n`. -/
theorem add_zero : ∀ n : N, n + 0 = n :=
  fun _ => rfl

/-- An instance is a call. The proof term is the same for 5 as for any other number. -/
example : ofNat 5 + 0 = ofNat 5 := add_zero (ofNat 5)

/- The same proof fails for `0 + n = n`. Addition looks at its second argument,
which is the unknown `n`, so neither equation applies and evaluation is stuck:

    theorem zero_add_fails : ∀ n : N, 0 + n = n := fun _ => rfl   -- type error

Section 2 proves it by induction. -/

end N
end FiniteProofs
