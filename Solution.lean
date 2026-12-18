module

public import DegreeSix.Sensitivity
public import DegreeSix.CheckFast

@[expose] public section

/-!
# Block sensitivity at real multilinear degree at most six

The kernel-checked finite inequality rules out twenty disjoint sensitive
blocks at a common input. The second theorem specializes to singletons.
-/

namespace DegreeSix

/-- Among twenty pairwise disjoint blocks, at least one preserves the output. -/
theorem block_sensitivity_le_nineteen {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hf : LowDegree f)
    (x : I → Bool) (b : Fin 20 → Set I) (hd : DisjointBlocks b) :
    ∃ j, f (flip x (b j)) = f x :=
  block_bound checked_good hf x b hd

/-- At most nineteen individual coordinate flips change the output at any input. -/
theorem sensitivity_le_nineteen {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hf : LowDegree f) (x : I → Bool) :
    sensitivityAt f x ≤ 19 :=
  sensitivity_bound checked_good hf x

end DegreeSix
