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

[Cite the upper bounds](#palomar-entry-and-citation)

## Statements of record

[Challenge.lean](Challenge.lean) states the problem using only Mathlib
imports. Each of its five theorem bodies is a deliberate placeholder.
[Solution.lean](Solution.lean) proves the same statements independently.
The [Comparator configuration](comparator.json) checks all five.

| Theorem in `DegreeSix` | Meaning |
| --- | --- |
| `maximum_attained` | Some function and input realize the supremum. |
| `bounds` | The maximum is at least 18 and at most 19. |
| `eighteen_or_nineteen` | These are the only two possible integer values. |
| `sensitivity_le_nineteen` | At each input, at most 19 individual flips change the output. |
| `block_sensitivity_le_nineteen` | Of any twenty disjoint sets of coordinates, at least one can be flipped without changing the output. |

## Palomar entry and citation

For the upper bounds on block sensitivity and ordinary sensitivity, cite
[PALOMAR-2026-12-19-000247, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000247&version=1).
The [`palomar/upper-bound` branch](https://github.com/benkeene/degree-six-bounds/tree/palomar/upper-bound)
contains the registered proofs. The three theorems about `B₆` on `main`
fall outside the registration.

Palomar registered [commit `423bb13c6a525cb9a520263544f77daddb803881`](https://github.com/benkeene/degree-six-bounds/tree/423bb13c6a525cb9a520263544f77daddb803881)
on December 19, 2026. [PalomarArchive](https://github.com/PalomarArchive/benkeene--degree-six-bounds--52409eac8298/tree/palomar/PALOMAR-2026-12-19-000247-v1/423bb13c6a525cb9a520263544f77daddb803881)
preserves a copy of that commit.

[Verification run 50307293491](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50307293491)
used Comparator to check `DegreeSix.block_sensitivity_le_nineteen` and
`DegreeSix.sensitivity_le_nineteen`. The `con-ron` and `nanoda` kernels
replayed both proofs with only `propext`, `Classical.choice`, and `Quot.sound`.
Palomar's automated review (`codex:gpt-6.2-sol`) reported no issues.

```bibtex
@misc{palomar-2026-12-19-000247-v1,
  author = {{Ben Keene}},
  title = {{Boolean functions of real degree at most six have block sensitivity at most 19}},
  year = {2026},
  howpublished = {Palomar, PALOMAR-2026-12-19-000247 v1},
  url = {https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000247&version=1},
}
```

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

On Linux with Bubblewrap installed, run `lake comparator` to compare
the standalone statements with the proof and replay the exported solution.

The five results use only `propext`, `Classical.choice`, and `Quot.sound`.
In particular, `maximum_of_check` isolates the finite premise
`∀ m < 2^20, good m`. [CheckFast.lean](DegreeSix/CheckFast.lean) proves
it by ordinary kernel reduction. The earlier version used native evaluation.
The current proof removes that dependency.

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

## How the finite check works

A six-vertex triple system is a mask of twenty bits. Its key reads these
bits in colexicographic order, starting with the most significant position
of the key. Lean proves that each mask either has a relabeling with a
strictly smaller key or has mean score above 300,000 over all 720 orders.

- [Table.lean](DegreeSix/Table.lean) checks two tables of contributions
  against the 30 integer rows. Each row packs 64 entries as base-32
  digits with 8 added. The lowest digit holds the first entry. The tables
  add a constant to each score contribution to allow natural arithmetic.
- [Orders.lean](DegreeSix/Orders.lean) records how the orders move the
  triples. [Validate.lean](DegreeSix/Validate.lean) checks the indices,
  inverses, and ranks, proving the enumeration is bijective.
  [Score.lean](DegreeSix/Score.lean) proves that the computed cost is
  2,236,080,672 minus the original score.
- [Tree.lean](DegreeSix/Tree.lean) branches on consecutive mask bits.
  A prefix is discarded only if a specific permutation makes its largest
  possible key smaller than the original prefix's smallest possible key.
  [Coverage.lean](DegreeSix/Coverage.lean) proves that this test covers
  every completion. At each remaining leaf the full score is checked.
  [Cases.lean](DegreeSix/Cases.lean) contains the tree and the individual
  kernel checks. The root has no fixed bits.

The independent Python enumeration uses lexicographic triple order and
marks complete orbits. Both checks cover all masks without assuming a
symmetry of the Boolean function.

## Provenance and scope

The lower bound uses a known construction. The upper-bound argument was
developed for this formalization. The result leaves two possible values and
makes no claim about priority or an improved asymptotic exponent.

Ben Keene directed the project. AI assistance contributed to the mathematics,
Lean code, certificate, tests and exposition. Numerical optimization suggested
the certificate rows. The Lean proof verifies their consequences using exact
arithmetic. [formalization.yaml](formalization.yaml) records sources,
automation and the scope of review. No independent peer review is claimed.
