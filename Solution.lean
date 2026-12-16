module

public import DegreeSix.Maximum
public import DegreeSix.CheckFast

@[expose] public section

/-!
# Maximum sensitivity at real multilinear degree at most six

The set `sensitivities` records the number of sensitive coordinates of each
eligible function at each input. Its supremum `B₆` is an attained maximum.
-/

namespace DegreeSix

/-- The supremum is realized by a function on a finite cube. -/
theorem maximum_attained : IsGreatest sensitivities B₆ :=
  (maximum_of_check checked_good).1

/-- Bounds on the maximum over all finite dimensions. -/
theorem bounds : 18 ≤ B₆ ∧ B₆ ≤ 19 :=
  (maximum_of_check checked_good).2

/-- The two possible values of the maximum sensitivity. -/
theorem eighteen_or_nineteen : B₆ = 18 ∨ B₆ = 19 := by
  obtain ⟨lower, upper⟩ := bounds
  omega

/-- A pointwise version for an arbitrary input. -/
theorem sensitivity_le_nineteen {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hf : LowDegree f) (x : I → Bool) :
    sensitivityAt f x ≤ 19 :=
  sensitivity_bound checked_good hf x

/-- Among twenty pairwise disjoint blocks, at least one preserves the output. -/
theorem block_sensitivity_le_nineteen {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hf : LowDegree f)
    (x : I → Bool) (b : Fin 20 → Set I) (hd : DisjointBlocks b) :
    ∃ j, f (flip x (b j)) = f x :=
  block_bound checked_good hf x b hd

/-- The normalized twenty-variable exclusion. -/
theorem no_fully_sensitive_sextic (f : Point → Bool) (hf : DegreeAtMostSix f)
    (h0 : f ∅ = false) : ∃ i, f {i} = false := by
  by_contra! h
  exact obstruction checked_good f hf h0 (fun i => by simpa using h i)

end DegreeSix
