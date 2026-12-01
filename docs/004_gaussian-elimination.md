# Certified Gaussian elimination over GF(2)

## Kernels as echelon shapes

Let $H$ be an $m\times n$ binary matrix. Its kernel is

$$
\ker H=\{x\in\mathbb{F}_2^n : Hx=0\}.
$$

Gaussian elimination processes one column at a time.
If some row has a one in the first column, that row expresses
$x_0$ in terms of the remaining coordinates:

$$
x_0=r\cdot(x_1,\dots,x_{n-1}).
$$

Adding this row to every other row with a leading one removes
$x_0$ from them. If no row has a leading one, $x_0$ is free.

The result is recorded in the type `Echelon n`, built from three
constructors: `end`, `free e` and `pivot r e`. Each `pivot r`
stores the row $r$ that determines its coordinate.
The type cannot represent a pivot without its defining equation.

`Fits e x` states that $x$ satisfies every pivot equation of $e$.
The theorem behind `eliminate` is

$$
Hx=0\iff \mathrm{Fits}(e,x).
$$

Both directions are stored in the record `Reduction`.

## Free coordinates parametrize the kernel

`encode e u` fills the free coordinates with $u$ and computes every
pivot by back-substitution. `project e x` reads the free coordinates
of $x$. For $H$ with nullity $k$ (the number of free columns):

- `sound`: every $\mathrm{encode}(u)$ lies in $\ker H$;
- `reconstruct`: every kernel word equals the encoding of its free
  coordinates;
- `unique`: projecting an encoding returns $u$;
- `additive`: encoding is linear.

Hence encoding is a linear isomorphism $\mathbb{F}_2^k\cong\ker H$.
`count-columns` proves $\mathrm{pivots}+k=n$; this is the
[rank–nullity theorem](https://en.wikipedia.org/wiki/Rank%E2%80%93nullity_theorem)
for $H$, with the number of pivots as the rank.

For the $[7,4]$ Hamming check, `hamming-rank` and
`hamming-nullity` evaluate to $3$ and $4$ during type checking.

## Inhomogeneous systems

To solve $Hx=s$, append $s$ as an extra column and look for a kernel
word of $[H\;s]$ whose last coordinate is one.
`System.solve?` returns either a solution with its proof, or a
function refuting every candidate solution.

## Kernel basis certificates

Elimination produces the free columns. A matrix $K$ with one row per
free column is a kernel basis when

1. $HK^T=0$, and
2. $K$ restricted to the free columns is the identity matrix.

Condition 2 makes $u\mapsto K^Tu$ injective, since the free
coordinates of $K^Tu$ equal $u$. Condition 1 places its image in
$\ker H$, and every kernel word is determined by its free
coordinates. `Basis.Check` proves `independent` and `spans`.

The free columns form an
[information set](https://en.wikipedia.org/wiki/Information_set_decoding):
knowing a codeword there determines it.

## Agda sources

- [Elimination](../src/LinearAlgebra/Binary/Elimination.agda).
- [Kernel parametrization](../src/LinearAlgebra/Binary/Kernel.agda).
- [Linear systems](../src/LinearAlgebra/Binary/Affine.agda).
- [Information sets](../src/LinearAlgebra/Binary/InformationSet.agda).
- [Examples](../src/LinearAlgebra/Binary/Examples.agda).
