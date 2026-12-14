# Decision log

## Library dependencies

- **agda-finite-fourier as a library dependency.** Finite sums, finite
  abelian groups enumerated by `Fin n` (`Fourier.Enumeration.Group`),
  cyclic groups and group convolution are imported from
  [agda-finite-fourier](https://github.com/verify-right/agda-finite-fourier)
  instead of being copied. CI pins the revision.

- **agda-linear-algebra as a library dependency.** `Coding.Vector.Rank.Generic`
  and the hypergraph-product modules import `LinearAlgebra.Elimination`,
  `RankCertificate`, `RankMinors`, `TensorKernelNullity`,
  `HypergraphDimension` and `Ring.FiniteTable` to identify the rank by
  independent rows with the pivot count of generic elimination over 𝔽₂.
  The modules were extracted unchanged from agda-math, so qec no longer
  depends on agda-math. agda-linear-algebra depends on the standard library
  and agda-probability (`Matrix.Base`, `Probability.*`), which agda-qec
  already reaches through agda-coding-theory. `Coding.Vector.Rank.Selected`
  imports neither.

## Placement

- **`Coding.ProductGroup`.** The product of two `Fourier.Enumeration.Group`s,
  enumerated by `Fin (m * n)` via `Data.Fin.Base.combine` and `remQuot`, is
  not coding-specific. It is kept here until agda-finite-fourier provides
  product groups.

## Two representations

- **`Coding.Vector` and `Coding.Vector.Bridge`.** The SAT encoding and
  the rank certificates were developed over `Vec Bool n` with Boolean
  checkers, the remaining results over `Fin n → Bool` with finite sums.
  Both are kept for now, with proved equivalences of their operations
  and distance predicates. Results are transported through the bridge
  where a counterpart exists (for example `distance⇒correction`), and
  vector definitions are removed once nothing depends on them. The goal
  is a single representation.

Remaining duplicates, to be removed by transport through the bridge:

| Vector definition | Fin-indexed counterpart |
|---|---|
| `Vector.Decoder`, `DecoderSearch`, `DistanceDecoder` | `Coding.BoundedDecoder` |
| `Vector.Finite.allWithin` | `Coding.LowWeight.all-small`, `BoundedDecoder.bounded?` |
| `Vector.Separation.separator-outside` | `Coding.Distance.outside` |
| `Vector.LinearAlgebra` addition laws, `PauliAlgebra.dot-add` | pointwise ring laws, `Binary.dot-add` |
| `Vector.Certificate.StabilizerWitness` | `Bridge.Code.Stabilizer` |
| `Vector.CSS.rank` (largest independent row subset) | pivots of `LinearAlgebra.Binary.Elimination` (equality with generic elimination in agda-linear-algebra: `Vector.Rank.Generic.rank≡elimination`; with `Binary.Elimination` not yet proved) |
