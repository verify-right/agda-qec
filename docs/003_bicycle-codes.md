# Bicycle codes from commuting matrices

## Two commuting matrices

Let $A,B$ be square binary matrices satisfying $AB=BA$.

Construct two parity-check matrices:

$$
H_X=[A\;B],\qquad H_Z=[B^T\;A^T].
$$

Their product is

$$
H_XH_Z^T=AB+BA=0,
$$

because addition is XOR.

The theorem `Blocks.orthogonal` proves this construction
for arbitrary commuting binary matrices.

## Commuting shifts

Consider a periodic grid. Let $P$ move one step horizontally
and $Q$ one step vertically.

Moving horizontally and then vertically reaches the same
position as moving vertically and then horizontally:

$$
PQ=QP.
$$

Consequently, polynomials in $P$ and $Q$ commute.

For example,

$$
A=I+P+Q,\qquad B=I+P^2+Q^2
$$

satisfy $AB=BA$.

`Family.commute` proves the more general statement:
weighted sums of pairwise commuting coordinate maps commute
over a commutative ring.

## From shifts to convolution

For a finite abelian group $G$, define

$$
(a*f)(i)=\sum_{t\in G}a(t)f(i-t).
$$

Each term is a translated copy of $f$, multiplied by
the corresponding coefficient of $a$.

The convolution operator is therefore a weighted sum
of commuting translations.

`convolution-action` identifies these two representations.
Its proof reuses the group convolution theorem from
[agda-finite-fourier](https://github.com/verify-right/agda-finite-fourier).

Fourier inversion is not needed to prove commutation.

## BB18

Take the periodic group

$$
G=\mathbb{Z}_3\times\mathbb{Z}_3.
$$

There are nine grid positions and two blocks of nine
qubits. The matrices $A$ and $B$ are given by

$$
A=I+P+Q,\qquad B=I+P^2+Q^2.
$$

Number the positions by $3i+j$, starting at zero.

The first X-check row has support

$$
\{0,1,3,9,11,15\}.
$$

Since $P^3=Q^3=I$, the inverse shifts are $P^2$ and $Q^2$.
Hence $B=A^T$ in this particular example.

The X and Z check matrices have the same entries but
describe different Pauli operators.

The Agda theorems `x-entries` and `z-entries` compare
all 162 entries of each matrix with the corresponding
[Lean-QEC BB18 instance](https://github.com/VerifiedQC/Lean-QEC/blob/3ecc50283caaa257c9da3a000ab57c5401039e2e/LeanQEC/Stabilizer/Examples/BB/BB18.lean).

## References

- Bicycle codes were introduced by
  [MacKay, Mitchison and McFadden](https://doi.org/10.1109/TIT.2004.834737).
  Generalized bicycle codes over abelian group algebras are due to
  [Kovalev and Pryadko](https://doi.org/10.1103/PhysRevA.88.012311);
  bivariate bicycle codes on $\mathbb{Z}_\ell\times\mathbb{Z}_m$ are
  studied by [Bravyi et al.](https://doi.org/10.1038/s41586-024-07107-7).
- [QECLean BBChainComplex.lean](https://github.com/Stavan-Jain/QECLean/blob/47876ae4e0e204e850ae30993d12a3c22c6e4511/QEC/Stabilizer/Framework/Homological/BBChainComplex.lean)
  proves the chain-complex law `bbBoundary_comp` for group-algebra
  convolution over $\mathbb{Z}/2$.

## Agda sources

- [Commuting shifts](https://github.com/verify-right/agda-coding-theory/blob/b627749/src/Coding/CommutingShifts.agda).
- [Bicycle construction](../src/Coding/Bicycle.agda).
- [Product groups](../src/Coding/ProductGroup.agda).
- [BB18](../src/Coding/BB18.agda).
