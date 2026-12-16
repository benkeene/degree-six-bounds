module

public import Solution

@[expose] public section

-- The construction and the proofs conditional on the finite inequality.
#print axioms DegreeSix.Lower.eighteen
#print axioms DegreeSix.eighteen_mem
#print axioms DegreeSix.obstruction
#print axioms DegreeSix.block_bound
#print axioms DegreeSix.maximum_of_check

-- The finite computation and the theorems that use it.
#print axioms DegreeSix.checked_good
#print axioms DegreeSix.no_fully_sensitive_sextic
#print axioms DegreeSix.block_sensitivity_le_nineteen
#print axioms DegreeSix.sensitivity_le_nineteen
#print axioms DegreeSix.maximum_attained
#print axioms DegreeSix.bounds
#print axioms DegreeSix.eighteen_or_nineteen
