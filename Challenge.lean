module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
-- Match the partial order instance used to elaborate Disjoint in DegreeSix.Blocks.
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Block sensitivity at real multilinear degree at most six

A block is sensitive at an input if toggling all its coordinates changes
the output. At most 19 pairwise disjoint blocks can be sensitive at the
same input. Taking singleton blocks gives the same upper bound on ordinary
sensitivity. Both claims hold on every finite Boolean cube.
-/

open Finset
namespace DegreeSix

/-- The numerical value of a Boolean bit. -/
def bit (b : Bool) : ℕ := if b then 1 else 0

/-- A real multilinear polynomial with no nonzero terms of degree above
six represents the function on the Boolean cube. -/
def LowDegree {I : Type} [Fintype I] (f : (I → Bool) → Bool) : Prop :=
  ∃ c : Finset I → ℝ, (∀ s, 6 < s.card → c s = 0) ∧ ∀ x : I → Bool,
    (bit (f x) : ℝ) = ∑ s, c s * ∏ i ∈ s, (bit (x i) : ℝ)

/-- The twenty sets of coordinates are pairwise disjoint. -/
def DisjointBlocks {I : Type} (b : Fin 20 → Set I) : Prop :=
  ∀ i j, i ≠ j → Disjoint (b i) (b j)

open scoped Classical in
/-- Toggle exactly the coordinates of the input that belong to the given set. -/
noncomputable def flip {I : Type} (x : I → Bool) (S : Set I) (i : I) : Bool :=
  if i ∈ S then !(x i) else x i

variable {I : Type} [Fintype I]

/-- Number of individual coordinates whose flip changes the value at `x`. -/
noncomputable def sensitivityAt (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

/-- Among twenty pairwise disjoint blocks, at least one preserves the output. -/
theorem block_sensitivity_le_nineteen {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hf : LowDegree f)
    (x : I → Bool) (b : Fin 20 → Set I) (hd : DisjointBlocks b) :
    ∃ j, f (flip x (b j)) = f x := by sorry

/-- At most nineteen individual coordinate flips change the output at any input. -/
theorem sensitivity_le_nineteen {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hf : LowDegree f) (x : I → Bool) :
    sensitivityAt f x ≤ 19 := by sorry

end DegreeSix
