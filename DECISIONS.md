# Decision log

## Library dependencies

- **agda-finite-fourier as a library dependency.** Finite sums, finite
  abelian groups enumerated by `Fin n` (`Fourier.Enumeration.Group`),
  cyclic groups and group convolution are imported from
  [agda-finite-fourier](https://github.com/verify-right/agda-finite-fourier)
  instead of being copied. CI pins the revision.

## Placement

- **`Coding.ProductGroup`.** The product of two `Fourier.Enumeration.Group`s,
  enumerated by `Fin (m * n)` via `Data.Fin.Base.combine` and `remQuot`, is
  not coding-specific. It is kept here until agda-finite-fourier provides
  product groups.
