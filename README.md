# Maximum sensitivity at degree six

For a Boolean function on a finite cube, count the coordinates whose individual
flips change the output at a given input. Let **B₆** be the largest such count
over all inputs, all finite dimensions, and all Boolean functions of real
multilinear degree at most six.

[Solution.lean](Solution.lean) proves

```lean
theorem eighteen_or_nineteen : B₆ = 18 ∨ B₆ = 19
```

[Maximum.lean](DegreeSix/Maximum.lean) defines `sensitivityAt` by counting
coordinates and `B₆` as the supremum of all attainable counts.
`maximum_attained` proves that this supremum is itself an attainable count.
The upper bound also holds for pairwise disjoint sensitive blocks.

## Verify the result

Use [elan](https://github.com/leanprover/elan) with the checked-in Lean
toolchain and Lake manifest. Run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v DegreeSix Solution
```

Allow several minutes for the finite computation on the first build.
[Audit.lean](Audit.lean) prints the axioms used by each result.
The final command replays declarations and retains their axioms.

**Trust boundary.** The 18-bit construction and `maximum_of_check` use
only `propext`, `Classical.choice`, and `Quot.sound`. The latter theorem
takes the finite statement `∀ m < 2^20, good m` as a hypothesis.
[CheckFast.lean](DegreeSix/CheckFast.lean) discharges it with one
`native_decide` computation. The upper bound and the final disjunction
therefore also trust Lean's native evaluation through
`DegreeSix.fast_checked._native.native_decide.ax_1_1`.

To check the integer certificate independently, run the following with
Python 3.10 or later. Only the standard library is needed.

```sh
python3 verify.py
```

```text
2136 orbits; 1048576 labelled graphs; minimum score 318936 > 300000
```

The [checker](verify.py) compares the rows in [certificate.json](certificate.json)
with their Lean transcription and checks the inequality on each relabeling
orbit. This cross-check leaves the Lean axiom report unchanged.

## Read the proof

1. **Attain 18.** [Lower.lean](DegreeSix/Lower.lean) applies three-input
   not-all-equal to three disjoint copies of Kushilevitz's six-bit cubic.
   The outer polynomial is quadratic, so the composition has degree at most
   six. Each of the 18 individual flips at zero changes the output.
2. **Reduce to twenty variables.** [Blocks.lean](DegreeSix/Blocks.lean)
   assigns one variable to each of twenty disjoint sensitive blocks.
   Every original bit becomes a constant, a variable, or its complement.
   This preserves the degree bound. After possibly complementing the
   output, the new function is zero at the empty set and one on singletons.
3. **Count triples.** [Polynomial.lean](DegreeSix/Polynomial.lean) passes to
   integral Walsh coefficients. For the triples where the function is zero,
   let $e$ count the triples and let $h(Q)$ count those inside a four-set $Q$.
   [Reduction.lean](DegreeSix/Reduction.lean) proves both
   $e \ge 408$ and $D = \sum_{|Q|=4} \max(0,h(Q)-2) \le 30$.
4. **Obtain the contradiction.** [Local.lean](DegreeSix/Local.lean) gives
   an integer score on six vertices. There are twenty possible triples,
   hence $2^{20}$ labelled triple systems. [Relabel.lean](DegreeSix/Relabel.lean)
   transfers the checked inequality from a minimum-key labeling to every
   labeling. [Average.lean](DegreeSix/Average.lean) and
   [Squares.lean](DegreeSix/Squares.lean) average over ordered samples
   and prove that the square terms have nonnegative average. This forces
   $10{,}000D + 24{,}304(408-e) > 300{,}000$, impossible under the two bounds.

The construction is recorded in the
[degree–sensitivity table](https://teorth.github.io/optimizationproblems/constants/37a.html).
The proof uses the integral Fourier approach discussed by
[Eriksson](https://airr.science/papers/ARR-2026-783NR17VBE9XSVWM/versions/v1/)
and a [flag algebra](https://doi.org/10.2178/jsl/1203350785) certificate.
