module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Sensitivity of Boolean functions of degree at most six

A single flip toggles one coordinate. The sensitivity at x counts all such
flips that change f(x). The maximum ranges over arbitrary finite input types.
The block version allows each flip to toggle a whole set of coordinates.
-/

open Finset
namespace DegreeSix

/-- The numerical value of a Boolean bit. -/
def bit (b : Bool) : ℕ := if b then 1 else 0

/-- The degree of a multilinear polynomial is the largest size of a support
with nonzero coefficient. Here each input is a function on an arbitrary finite type. -/
def LowDegree {I : Type} [Fintype I] (f : (I → Bool) → Bool) : Prop :=
  ∃ c : Finset I → ℝ, (∀ s, 6 < s.card → c s = 0) ∧ ∀ x : I → Bool,
    (bit (f x) : ℝ) = ∑ s, c s * ∏ i ∈ s, (bit (x i) : ℝ)

/-- The blocks flipping x are pairwise disjoint. -/
def DisjointBlocks {I : Type} (b : Fin 20 → Set I) : Prop :=
  ∀ i j, i ≠ j → Disjoint (b i) (b j)

open scoped Classical in
noncomputable def flip {I : Type} (x : I → Bool) (S : Set I) (i : I) : Bool :=
  if i ∈ S then !(x i) else x i

variable {I : Type} [Fintype I]

/-- Number of individual coordinates whose flip changes the value at `x`. -/
noncomputable def sensitivityAt (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

/-- The set of actual counts, allowing every finite input dimension. -/
def sensitivities : Set ℕ :=
  {n | ∃ (J : Type) (_finite : Fintype J) (f : (J → Bool) → Bool) (x : J → Bool),
    LowDegree f ∧ sensitivityAt f x = n}

/-- Supremum of the attainable counts. Below we show that it is attained. -/
noncomputable def B₆ : ℕ := sSup sensitivities

/-- The supremum is realized by a function on a finite cube. -/
theorem maximum_attained : IsGreatest sensitivities B₆ := by sorry

/-- Bounds on the maximum over all finite dimensions. -/
theorem bounds : 18 ≤ B₆ ∧ B₆ ≤ 19 := by sorry

/-- The two possible values of the maximum sensitivity. -/
theorem eighteen_or_nineteen : B₆ = 18 ∨ B₆ = 19 := by sorry

/-- A pointwise version for an arbitrary input. -/
theorem sensitivity_le_nineteen {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hf : LowDegree f) (x : I → Bool) :
    sensitivityAt f x ≤ 19 := by sorry

/-- Among twenty pairwise disjoint blocks, at least one preserves the output. -/
theorem block_sensitivity_le_nineteen {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hf : LowDegree f)
    (x : I → Bool) (b : Fin 20 → Set I) (hd : DisjointBlocks b) :
    ∃ j, f (flip x (b j)) = f x := by sorry

end DegreeSix
