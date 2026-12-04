/-!
# Section 6: Coinduction

Lean 4.35 has no coinductive data types, so this file defines its own stream.
A stream is its value at every position. Every proof below goes through
`head`, `tail` and the defining equations, never through positions, except the
proof of the coinduction principle itself.
-/

namespace FiniteProofs

/-- A stream: an infinite list, stored as its value at each position. -/
def Strm (α : Type) := Nat → α

namespace Strm
variable {α β : Type}

def head (s : Strm α) : α := s 0
def tail (s : Strm α) : Strm α := fun n => s (n + 1)
def cons (a : α) (s : Strm α) : Strm α
  | 0 => a
  | n + 1 => s n
infixr:67 " ::: " => Strm.cons

@[simp] theorem head_cons (a : α) (s : Strm α) : head (a ::: s) = a := rfl
@[simp] theorem tail_cons (a : α) (s : Strm α) : tail (a ::: s) = s := rfl

/-- Build a stream from a machine: a start state and a step that emits a value
and moves to the next state. -/
def corec {σ : Type} (step : σ → α × σ) (start : σ) : Strm α
  | 0 => (step start).1
  | n + 1 => corec step (step start).2 n

def map (f : α → β) (s : Strm α) : Strm β := fun n => f (s n)

@[simp] theorem map_cons (f : α → β) (a : α) (s : Strm α) :
    map f (a ::: s) = f a ::: map f s := by
  funext n; cases n <;> rfl

/-! ## The one-step check and the coinduction principle -/

/-- `R` is a bisimulation (consistent): related streams have equal heads and
related tails. In fixpoint terms, `R ⊆ G(R)`. -/
def IsBisim (R : Strm α → Strm α → Prop) : Prop :=
  ∀ s t, R s t → head s = head t ∧ R (tail s) (tail t)

/-- Any consistent relation fits inside equality. The proof is induction on the
position: a pair in `R` agrees at 0, and its tails are in `R`, so it agrees at
every later position too. -/
theorem coinduction (R : Strm α → Strm α → Prop) (hR : IsBisim R)
    (s t : Strm α) (h : R s t) : s = t := by
  funext n
  induction n generalizing s t with
  | zero => exact (hR s t h).1
  | succ n ih => exact ih (tail s) (tail t) (hR s t h).2

/-! ## Example 1: one pair -/

/-- `ones = 1 :: ones`, built by a machine with one state. -/
def ones : Strm Nat := corec (fun u : Unit => (1, u)) ()
/-- `twos = 2 :: twos`. -/
def twos : Strm Nat := corec (fun u : Unit => (2, u)) ()

theorem ones_eq : ones = 1 ::: ones := by funext n; cases n <;> rfl
theorem twos_eq : twos = 2 ::: twos := by funext n; cases n <;> rfl

@[simp] theorem head_map (h : α → β) (s : Strm α) : head (map h s) = h (head s) := rfl
@[simp] theorem tail_map (h : α → β) (s : Strm α) : tail (map h s) = map h (tail s) := rfl

-- Heads and tails, read off the defining equations.
@[simp] theorem head_ones : head ones = 1 := by rw [ones_eq]; rfl
@[simp] theorem tail_ones : tail ones = ones := congrArg tail ones_eq
@[simp] theorem head_twos : head twos = 2 := by rw [twos_eq]; rfl
@[simp] theorem tail_twos : tail twos = twos := congrArg tail twos_eq

/-- `R = {(map (2·) ones, twos)}`. Heads: 2 = 2. Tails: the same pair again,
which is in `R` because `R` was defined to hold it. -/
theorem map_ones : map (2 * ·) ones = twos := by
  refine coinduction (fun s t => s = map (2 * ·) ones ∧ t = twos) ?_ _ _ ⟨rfl, rfl⟩
  rintro s t ⟨rfl, rfl⟩
  simp

/-- `R = {(ones, twos)}` is not consistent: the heads are 1 and 2. -/
theorem ones_twos_not_bisim : ¬ IsBisim (fun s t => s = ones ∧ t = twos) := by
  intro h
  have := (h ones twos ⟨rfl, rfl⟩).1
  rw [ones_eq, twos_eq] at this
  simp at this

/-! ## Example 2: two pairs -/

/-- `alt = 0 :: 1 :: alt`, a two-state machine. -/
def alt : Strm Nat := corec (fun b : Bool => (if b then 1 else 0, !b)) false
/-- `f = 0 :: g` and `g = 1 :: f`, a different two-state machine. -/
def f : Strm Nat := corec (fun b : Bool => (if b then 0 else 1, !b)) true
def g : Strm Nat := corec (fun b : Bool => (if b then 0 else 1, !b)) false

theorem alt_eq : alt = 0 ::: 1 ::: alt := by funext n; rcases n with _ | _ | n <;> rfl
theorem f_eq : f = 0 ::: g := by funext n; cases n <;> rfl
theorem g_eq : g = 1 ::: f := by funext n; cases n <;> rfl

-- Heads and tails, read off the defining equations.
@[simp] theorem head_alt : head alt = 0 := by rw [alt_eq]; rfl
@[simp] theorem tail_alt : tail alt = 1 ::: alt := congrArg tail alt_eq
@[simp] theorem head_f : head f = 0 := by rw [f_eq]; rfl
@[simp] theorem tail_f : tail f = g := congrArg tail f_eq
@[simp] theorem head_g : head g = 1 := by rw [g_eq]; rfl
@[simp] theorem tail_g : tail g = f := congrArg tail g_eq

/-- `R = {(alt, f), (1 :: alt, g)}`. Each pair has equal heads, and the tails of
each pair are the other pair. -/
theorem alt_eq_f : alt = f := by
  refine coinduction
    (fun s t => (s = alt ∧ t = f) ∨ (s = 1 ::: alt ∧ t = g)) ?_ _ _ (Or.inl ⟨rfl, rfl⟩)
  rintro s t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-! ## Bisimilarity with Lean's `coinductive` command

Lean can define predicates coinductively. It generates `Bisim.coinduct`, which
is the same one-step check as `IsBisim`. -/

coinductive Bisim : Strm Nat → Strm Nat → Prop where
  | step (s t : Strm Nat) : head s = head t → Bisim (tail s) (tail t) → Bisim s t

theorem Bisim.eq {s t : Strm Nat} (h : Bisim s t) : s = t := by
  refine coinduction Bisim ?_ s t h
  intro s t h
  cases h with
  | step _ _ hh ht => exact ⟨hh, ht⟩

end Strm
end FiniteProofs
