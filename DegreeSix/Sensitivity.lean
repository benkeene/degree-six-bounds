module

public import DegreeSix.Blocks
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Sensitivity as a consequence of the disjoint-block bound

The coordinate type may be any finite type. The finite certificate check
remains an explicit hypothesis until it is discharged in Solution.
-/

namespace DegreeSix

variable {I : Type} [Fintype I]

/-- Number of individual coordinates whose flip changes the value at `x`. -/
noncomputable def sensitivityAt (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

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

end DegreeSix
