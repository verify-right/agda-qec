# Handoff: generic rank in agda-qec

## Result

`Coding.Vector.Rank.Generic.rank≡elimination : rank H ≡ G.Solve.rank (enc H)`
for `H : Matrix m n` over `Bool`, where `G.Solve.rank` is the pivot count of
agda-math `LinearAlgebra.Elimination` over `Fin 2`. Proved from the generic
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

## Hypergraph-product dimension (follow-up, 2026-12-14)

Not proved. The generic part is in agda-math (branch `minor-inverse`,
`LinearAlgebra.KernelBasis`, `LinearAlgebra.TensorKernel`, see
`HANDOFF-CORPUS.md` there). Obligations in agda-qec: indexing equivalence
between `Coding.HypergraphProduct.Product` (`Matrix n p`, `Matrix n q × Matrix m p`)
and `Vector.Matrix` over `Fin (n * p)` etc.; the nullity count of D₂ and D₁ᵀ;
then `k = (n − a)(q − b) + (m − a)(p − b)` for the CSS code with checks D₁, D₂ᵀ.
