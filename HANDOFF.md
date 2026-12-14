# Handoff: generic rank in agda-qec

## Result

`Coding.Vector.Rank.Generic.rank≡elimination : rank H ≡ G.Solve.rank (enc H)`
for `H : Matrix m n` over `Bool`, where `G.Solve.rank` is the pivot count of
agda-linear-algebra `LinearAlgebra.Elimination` over `Fin 2`. Proved from the generic
`RankCertificate` (factorization through r dimensions and a nonzero r × r
minor); no third rank definition and no evaluation of independent subsets.
See `docs/009_rank-certificates.md`.

## Commits (branch `quest72/rank-bridge`, base `50aa807`)

| commit | content |
|---|---|
| 588de51 | `Rank.Selected`: biorthogonal duals give `r ≤ rank` |
| 3d2a8c3 | `Rank.Generic`, agda-math added to `agda-qec.agda-lib` |
| 5695503 | `Rank.GenericCSS`, `Examples.GenericRank` |

Dependency: agda-math branch `quest72/minor-inverse` at `558db0a`
(base `9116012`), which adds `RankMinors.right-inverse`. Unpublished;
nothing was pushed. Other libraries as in the working trees of
`~/agda_research` on 2026-12-14 (`quest72/libraries`).

## Checks

Agda 2.9.0 (2.10.0 is not installed here), `--safe --without-K`,
`+RTS -M8G`, one module at a time. `Rank.Selected` 3 s, `Rank.Generic`
11 s, `Rank.GenericCSS` 7 s, `Examples.GenericRank` 12 s. The agda-math
`ImageCount` import warning (`≤?`) predates this work. No aggregate build.

## Not done

- Equality with `LinearAlgebra.Binary.Elimination`.
- Hypergraph-product dimension. Missing: rank of the boundary maps
  `∂₂ = [I⊗B ; A⊗I]`-style block matrices in terms of `rank A`, `rank B`
  (kernel/image decomposition of the direct-sum boundary), and a link from
  Boolean `Coding.HypergraphProduct` (function-indexed) to `Vector.Matrix`.
  `RankKronecker.rank-kronecker` alone gives only `rank (A ⊗ B)`.
- BB18 (function-indexed `Fin n → Bool` rows) has no consumer yet.

## Hypergraph-product dimension

Proved (patched Agda 2.10.0, `--safe --without-K`, `-M8G`):
`Coding.HypergraphProduct.Dimension.logical-dimension`,
`N ∸ (rank hx + rank hz) ≡ (n ∸ rank A)(q ∸ rank B) + (m ∸ rank A)(p ∸ rank B)`
with `N = p·m + q·n`, for arbitrary `Coding.Binary` matrices `A : m × n`,
`B : p × q`. `hx = ∂₂ᵀ`, `hz = ∂₁` as `Coding.Vector` matrices.
`agree₂`, `agree₁`: the executable `Product.boundary₂/₁` equal the matrices
on flattened vectors; `Commutation.commutes`: ∂₁∂₂ = 0 from `Product.chain`.
`DimensionExamples`: zero, identity, rank-deficient, rectangular, 3 × 3 toric (k = 2).

Generic part (now agda-linear-algebra; originally agda-math branch `minor-inverse`): `KernelBasis`,
`TensorKernel`, `KernelDimension`, `TensorKernelNullity`,
`HypergraphDimension` (any finite field).

Check times (one module at a time): `Dimension` about 85 s and 3.3 GB on a
cold interface (`agree₁` and `logical-dimension` dominate), `Commutation`
31 s, `DimensionExamples` 35 s (toric case). No distance claim.

Not done: general-`l` toric theorem (rank of the cycle incidence matrix is
checked only for `l = 2`); equality with `LinearAlgebra.Binary.Elimination`;
BB18; use of `logical-dimension` inside `checkClaimedRanks` examples.

## Dependency on agda-math removed

`agda-qec.agda-lib` depends on `agda-linear-algebra` (local commit `a9d52d3`,
unpublished) instead of `agda-math`. The CI workflow checks out
agda-probability, agda-coding-theory and agda-linear-algebra at the pinned
local tips; those commits are not on any remote yet and must be pushed
before CI can run. Checked with a library file listing only stdlib,
agda-probability, agda-polynomial-algebra, agda-number-theory,
agda-finite-fourier, agda-coding-theory, agda-linear-algebra and agda-qec.

All 83 `src` modules type-check one by one (exit status 0 each) with
patched Agda 2.10.0, `-M8G`, and the library list above (no agda-math). The
slowest is `Coding.BB18Basis` (158 s); `Coding.HypergraphProduct.Dimension`
is cold-checked in about 85 s.
