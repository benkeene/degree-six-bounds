module

public import DegreeSix.Lower
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# The extremal sensitivity at degree six

Count all sensitive coordinates at one input. Taking the maximum over pairs
of a function and an input is equivalent to maximizing first over inputs
and then over functions. The coordinate type may be any finite type.

This file keeps the finite certificate check as an explicit hypothesis.
-/

namespace DegreeSix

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

theorem eighteen_mem : 18 ∈ sensitivities := by
  obtain ⟨hcard, f, hf, hflip⟩ := Lower.eighteen
  refine ⟨Lower.Coord, inferInstance, f, fun _ => false, hf, ?_⟩
  simp [sensitivityAt, hflip, hcard]

/-- Twenty sensitive coordinates would give twenty disjoint singleton blocks. -/
theorem sensitivity_bound (hc : ∀ m < 2^20, good m)
    {f : (I → Bool) → Bool} (hf : LowDegree f) (x : I → Bool) :
    sensitivityAt f x ≤ 19 := by
  let S := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  by_contra! h
  have hcard : Fintype.card (Fin 20) ≤ Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hd : DisjointBlocks (fun j => {(e j).val}) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr fun heq => hij (e.injective (Subtype.ext heq))
  obtain ⟨j, hj⟩ := block_bound hc hf x _ hd
  exact (Finset.mem_filter.mp (e j).property).2 hj

theorem maximum_of_check (hc : ∀ m < 2^20, good m) :
    IsGreatest sensitivities B₆ ∧ B₆ ∈ Set.Icc 18 19 := by
  have hu : 19 ∈ upperBounds sensitivities := by
    rintro _ ⟨J, inst, f, x, hf, rfl⟩
    exact sensitivity_bound hc hf x
  have hb : BddAbove sensitivities := ⟨19, hu⟩
  have hm : IsGreatest sensitivities B₆ :=
    ⟨Nat.sSup_mem ⟨18, eighteen_mem⟩ hb, fun _ h => le_csSup hb h⟩
  exact ⟨hm, hm.2 eighteen_mem, hu hm.1⟩

end DegreeSix
