# Block sensitivity at degree six

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000247.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000247) · [Cite the upper bounds](#palomar-entry-and-citation)

**Every Boolean function of real multilinear degree at most six has block
sensitivity at most 19.** This holds in every finite dimension, with no
symmetry assumption on the function.

Fix an input. A block is a set of coordinates whose bits we flip together.
It is sensitive if that flip changes the output. Block sensitivity at the
input is the largest number of pairwise disjoint sensitive blocks, each
tested from the same input. Ordinary sensitivity counts sensitive singleton
blocks, so it too is at most 19.

## What the bound improves

[Wei's Lean formalization](https://github.com/exusiaiwei/degree-sensitivity-lean/blob/f7a8c3809d42ae46e320923751cfc1deb499f9f9/Solution.lean)
proves an upper bound of 20 for ordinary sensitivity at degree six.
[Eriksson's working paper, Table 1](https://airr.science/papers/ARR-2026-783NR17VBE9XSVWM/versions/v1/ARR-2026-783NR17VBE9XSVWM-v1.pdf#page=8)
gives 20 for block sensitivity by excluding 21 blocks. The argument here
excludes **twenty**. The key is to control how often the triples where a
normalized function vanishes occur together inside four-element sets.

For context, the known construction attaining 18 composes the three-bit
not-all-equal function with three disjoint copies of the Kushilevitz cubic.
[Problem 37a](https://teorth.github.io/optimizationproblems/constants/37a.html)
gives both polynomials. An [earlier revision of this development](https://github.com/benkeene/degree-six-bounds/tree/dfe0a7785035a5ea03c91f91ca21cd1aecaa96fa)
included that construction alongside the upper bound. This version isolates
the upper bound, whose proof is independent of the construction. Whether
sensitivity 19 is attainable remains open in this work.

## Statements of record

[Challenge.lean](Challenge.lean) states the problem using only Mathlib
imports. Both theorem bodies are deliberate placeholders.
[Solution.lean](Solution.lean) proves the same statements independently.
The [Comparator configuration](comparator.json) checks both.

| Theorem in `DegreeSix` | Meaning |
| --- | --- |
| `block_sensitivity_le_nineteen` | Of any twenty disjoint sets of coordinates, at least one can be flipped without changing the output. |
| `sensitivity_le_nineteen` | At each input, at most 19 individual flips change the output. |

The block formulation permits empty sets. Flipping an empty set always
preserves the output, so a counterexample would require twenty nonempty
blocks. [Sensitivity.lean](DegreeSix/Sensitivity.lean) obtains the corollary
by selecting twenty distinct sensitive coordinates if the bound fails.

## Palomar entry and citation

For the upper bounds on block sensitivity and ordinary sensitivity, cite
[PALOMAR-2026-12-19-000247, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000247&version=1).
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
lake build Solution Challenge
lake env lean Audit.lean
lake env leanchecker -v DegreeSix Solution
```

Allow several minutes for the finite computation on the first build.
[Audit.lean](Audit.lean) prints the axioms used by each result.
The final command replays declarations and retains their axioms.

On Linux with Bubblewrap installed, run `lake comparator` to compare
the standalone statements with the proof and replay the exported solution.

Both results use only `propext`, `Classical.choice`, and `Quot.sound`.
The proofs of `block_bound` and `sensitivity_bound` take the finite premise
`∀ m < 2^20, good m` explicitly. [CheckFast.lean](DegreeSix/CheckFast.lean)
proves it by ordinary kernel reduction.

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

1. **Reduce to twenty variables.** [Blocks.lean](DegreeSix/Blocks.lean)
   assigns one variable to each of twenty disjoint sensitive blocks.
   Every original bit becomes a constant, a variable, or its complement.
   This preserves the degree bound. After possibly complementing the
   output, the new function is zero at the empty set and one on singletons.
2. **Count triples.** [Polynomial.lean](DegreeSix/Polynomial.lean) passes to
   integral Walsh coefficients for the scaled function $32-64f$.
   Using Parseval's identity and integrality,
   [Structure.lean](DegreeSix/Structure.lean) forces the odd levels to
   vanish and the normalized function to equal one on pairs.
   Let $e$ count the triples where the function is zero and let $h(Q)$
   count those contained in a four-element set $Q$.
   [Reduction.lean](DegreeSix/Reduction.lean) proves both
   $e \ge 408$ and $D = \sum_{|Q|=4} \max(0,h(Q)-2) \le 30$.
3. **Obtain the contradiction.** [Local.lean](DegreeSix/Local.lean) gives
   an integer score on six vertices. There are twenty possible triples,
   hence $2^{20}$ labelled triple systems. [Relabel.lean](DegreeSix/Relabel.lean)
   transfers the checked inequality from a minimum-key labeling to every
   labeling. [Average.lean](DegreeSix/Average.lean) and
   [Squares.lean](DegreeSix/Squares.lean) average over ordered samples
   and prove that the square terms have nonnegative average. This forces
   $10{,}000D + 24{,}304(408-e) > 300{,}000$. The bounds in step 2 make
   the left side at most $300{,}000$.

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

The argument excluding twenty blocks was developed for this formalization.
It draws on the integral Fourier approach discussed by Eriksson and on
[Razborov's flag algebra method](https://doi.org/10.2178/jsl/1203350785).
The result concerns fixed degree. We claim neither priority nor an
improvement to the asymptotic degree–sensitivity exponent.

Ben Keene directed the project. AI assistance contributed to the mathematics,
Lean code, certificate, tests and exposition. Numerical optimization suggested
the certificate rows. The Lean proof verifies their consequences using exact
arithmetic. [formalization.yaml](formalization.yaml) records sources,
automation and the scope of review. No independent peer review is claimed.
The repository is licensed under [Apache-2.0](LICENSE).
