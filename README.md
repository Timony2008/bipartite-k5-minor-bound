# A sharp edge bound for K₅-minor-free bipartite graphs of maximum degree at most six

**Tianyue Dai** · 2600010764@stu.pku.edu.cn · 17 December 2026

Preprint v1 · Not peer reviewed. The manuscript presents a proof of the full statement. **Lean verification is partial.** The construction of the counting data and several local reductions remain to be formalized.

## Manuscript

[PDF](main.pdf) · [LaTeX source](main.tex)

For a finite simple bipartite graph of order n ≥ 3, maximum degree at most six and no K₅ minor, the claimed bound is 2m ≤ 5n − 9. The claimed unique equality graph is K₃,₆. The question appears after Theorem 1.1 in [Chudnovsky, Scott, Seymour and Spirkl](https://arxiv.org/abs/2204.10119). The argument uses [Wagner's structure theorem](https://doi.org/10.1007/BF01594196).

Build the paper with `latexmk -pdf -halt-on-error main.tex` using TeX Live with newtx.

## Formal verification status

[Graphs.lean](lean/Graphs.lean) defines the unconditional proposition `Dai604.Target`. [Completion.lean](lean/Completion.lean) proves only

```lean
Dai604.conditional604 (step : Dai604.Remaining) : Dai604.Target
```

The type of the theorem matters even when the axiom report lists just the usual Lean axioms. The proof takes an explicit mathematical hypothesis. [The build log](lean/build.log) records a successful build. [The separate type check](lean/target-check.txt) records the expected rejection of `example : Target := conditional604` after importing Completion and opening Dai604. This check is separate from the library build.

### What has been proved

* Graphs and Minimal establish the branch-set definition, the bipartite size bound, the cases through seven vertices, sharpness for K₃,₆, reduction to a minimal counterexample, and its minimum degree.
* Completion obtains a maximal completion and a Wagner decomposition. Leaves excludes a single planar or Wagner piece. Separator excludes top-level separations of order below two. Rims propagates edge-maximality through the decomposition and proves adjacency of distinct consecutive neighbours in a planar piece.
* Patch bounds the size of a confined vertex set and the loss upon deletion. Small rules out triangle groups with at most two exterior vertices given the monochromatic patch data. Diamond builds the forbidden branch sets when two centres see a diamond. Reductions excludes the proposed smaller graphs if they exist. Arithmetic checks the numerical cases.
* Projection proves the edge-erasure estimate in Lemma 4.1 from incidence data. Counting combines the local and global bounds for a supplied frame.

### Unproved step

The missing theorem is `Dai604.Remaining`. Its statement is in Completion.lean. The precise required data are in Counting.lean and Reductions.lean.

1. Extract a globally consistent collection of pieces, groups and centres from the decomposition. Derive the edge deficit, the discarded-vertex bound, membership and disjointness, and the growth witness for each triangle group.
2. Prove the required neighbourhood connectivity and incidence properties, including the choice and ordering of projected trails, the one-edge overlap at cuts, and the two-face bound.
3. Prove the exceptional group shapes, derive the bowtie degree bound and construct the smaller graphs for the four-centre triangle case. Their colouring, degree, minor and size conditions must all be checked.

A proof of the final claim must supply this theorem or bypass it with a different proof of Target. The present conditional reduction must not be represented as a verification of the full claim.

## Reproduction

The Lean project uses Lean 4.35.0-rc3, Mathlib at c55e6e786f49471c72fbddbec5415808896aec1e and [Juan Pablo Traverso Gianini's Wagner library](https://github.com/jtraverso/planar-list-colouring/tree/5b262124ae6c99661cf1e75bd0351cc7faab80c5). The upstream library is licensed under Apache-2.0. The package manifest pins dependencies. With Lean and Lake available, run these commands from the project directory.

```sh
cd lean
lake exe cache get
lake build
```

The local build used the pinned upstream sources and a local Mathlib cache. No dependencies, compiled objects or credentials are bundled.

## Contribution

Tianyue Dai participated throughout the development of the proof. OpenAI Codex assisted with mathematical reasoning, writing and Lean code.


## Rights

Copyright © 2026 Tianyue Dai. All rights reserved. The manuscript and original Lean sources are publicly available for reading and download. No additional reuse licence is granted. Third-party materials remain subject to their respective licences.
