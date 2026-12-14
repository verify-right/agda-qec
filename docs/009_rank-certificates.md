# Rank certificates

## Rank as a maximum

In `Coding.Vector.Rank.Base` the rank of a binary matrix is the
largest number of rows forming an independent family:

$$
\mathrm{rank}(H)=\max\{\lvert S\rvert : (H_i)_{i\in S}\text{ independent}\}.
$$

Independence is checked by enumerating every nonzero coefficient
vector supported on $S$. Evaluating this definition directly takes
time exponential in the number of rows. The certificates below prove
statements about it while checking only polynomially many
dot products.

## Lower bounds from dual vectors

Suppose rows $h_1,\dots,h_r$ are selected and vectors
$u_1,\dots,u_r$ are given with

$$
u_i\cdot h_i=1,\qquad u_i\cdot h_j=0\quad (j>i).
$$

If $\sum_j c_jh_j=0$ with some $c_j=1$, let $i$ be the first such
index. Pairing with $u_i$ gives $c_i=0$, a contradiction. Hence the
selected rows are independent (`dual-independent`). Only a
triangular part of the pairing matrix $(u_i\cdot h_j)$ is inspected.

## Upper bounds from factorizations

If every row of $H$ is a combination of $r$ given vectors,
$H=CB$ with $B$ having $r$ rows, then any independent selection $S$
injects into $\mathbb{F}_2^r$ by taking coefficients. Since there is
no injection $\mathbb{F}_2^k\to\mathbb{F}_2^r$ for $k>r$
(`bits-injection-bound`, a pigeonhole argument through
$\mathrm{Fin}(2^k)$), $\lvert S\rvert\le r$ (`factorized-upper`).

## Exact rank

`RankCertificate` combines both directions. Its `factored`
constructor carries $r$ selected rows, their dual vectors and a
factorization through $r$ basis rows; `rankCheck-sound` proves
$\mathrm{rank}(H)=r$. Simpler constructors cover full row rank and
corank one.

## CSS parameters

For a CSS code with checks $H_X,H_Z$ on $n$ qubits the number of
logical qubits is $k=n-\mathrm{rank}\,H_X-\mathrm{rank}\,H_Z$.
`Verified c k d w` records commutation, this formula for $k$, an
exhaustive distance lower bound, a logical witness of weight $d$, and
correction of all errors of weight at most $\lfloor(d-1)/2\rfloor$.
`checkDistance-sound` and `checkRankedCSS-sound` produce this record
from Boolean checks.

Examples are the $[[7,1,3]]$
[Steane code](https://arxiv.org/abs/quant-ph/9601029) and the
$[[13,1,4]]$ code DM13 of
[Su et al.](https://doi.org/10.1103/PhysRevApplied.23.034048).
The DM13 matrices printed in the
[arXiv v2 preprint](https://arxiv.org/abs/2305.06378v2) do not commute
(`preprint-rejected`); those of the published article do.

## Equality with generic elimination

`LinearAlgebra.Elimination` in agda-math computes the number of pivots
of a matrix over a finite field. `Coding.Vector.Rank.Generic` proves for
every Boolean matrix $H$

$$
\mathrm{rank}(H)=\mathrm{pivots}(\mathrm{enc}\,H)\qquad
(\texttt{rank≡elimination}),
$$

where $\mathrm{enc}$ replaces `false`, `true` by $0,1\in\mathrm{Fin}\,2=\mathbb{F}_2$.
No third rank is defined. The proof transports the generic certificate
of `LinearAlgebra.RankCertificate`: a factorization $H=CE$ through $r$
dimensions and a nonzero $r\times r$ minor $H[T,S]$.

- **Upper bound.** Decoding $C$ and $E$ to Boolean matrices gives
  $H_i=\sum_l C_{il}E_l$, so `factorized-upper` yields
  $\mathrm{rank}(H)\le r$. The pointwise laws `bit-dot` and
  `bit-lincomb` show that `lincomb` and `dot` encode to the generic sums.
- **Lower bound.** A nonzero determinant gives a right inverse $N$ of
  $M=H[T,S]$ (`right-inverse`, adjugate over the inverse of $\det M$).
  Put $u_i=\sum_b N_{bi}\,e_{S_b}$. Then
  $u_i\cdot h_{T_j}=\sum_b N_{bi}M_{jb}=(MN)_{ji}=\delta_{ij}$.
  `biorthogonal-rank` (`Coding.Vector.Rank.Selected`) shows that such
  pairs give $r$ independent rows. If $\sum_k c_kh_k=0$ with $c$
  supported on $T$, pairing with $u_i$ gives $c_{T_i}=0$.
  Unlike `dual-independent`, no triangular order is needed, so $T$ need
  not be sorted. Distinctness of the $T_i$ follows from the pairing.

The reference rank is exponential to evaluate; pivots are cubic.
`Coding.Vector.Rank.GenericCSS.checkEliminated-sound` therefore takes
the ranks from elimination instead of from a hand-written
`RankCertificate`. `Coding.Vector.Examples.GenericRank` computes the
ranks by `refl` for a zero matrix (rank 0), the Steane check matrix
(full row rank 3), a matrix with a repeated row, and five rows with two
dependencies, and verifies the Steane and DM13 parameters.

This identifies logical dimensions only. Distance bounds are unchanged:
`checkClaimedRanks` still runs the distance checks of
`Coding.Vector.DistanceCertificate`.

The equality with the Boolean elimination of
`LinearAlgebra.Binary.Elimination`, which uses `Fin n → Bool` rows, is
not proved.

## Agda sources

- [Rank](../src/Coding/Vector/Rank/Base.agda),
  [dual independence](../src/Coding/Vector/Rank/DualIndependence.agda),
  [factorization](../src/Coding/Vector/Rank/Factorization.agda),
  [certificates](../src/Coding/Vector/Rank/Dual.agda).
- [Generic elimination](../src/Coding/Vector/Rank/Generic.agda),
  [selected rows](../src/Coding/Vector/Rank/Selected.agda),
  [CSS ranks](../src/Coding/Vector/Rank/GenericCSS.agda),
  [examples](../src/Coding/Vector/Examples/GenericRank.agda).
- [CSS certificates](../src/Coding/Vector/Certificate.agda),
  [distance certificates](../src/Coding/Vector/DistanceCertificate.agda).
- [Steane](../src/Coding/Vector/Examples/Steane.agda),
  [DM13](../src/Coding/Vector/Examples/RL13.agda).
