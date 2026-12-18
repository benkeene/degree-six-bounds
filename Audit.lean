module

public import Solution

@[expose] public section

-- The proofs conditional on the finite inequality.
#print axioms DegreeSix.obstruction
#print axioms DegreeSix.block_bound
#print axioms DegreeSix.sensitivity_bound

-- The finite computation and the theorems that use it.
#print axioms DegreeSix.checked_good
#print axioms DegreeSix.block_sensitivity_le_nineteen
#print axioms DegreeSix.sensitivity_le_nineteen
