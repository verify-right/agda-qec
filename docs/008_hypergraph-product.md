# Hypergraph products and larger bicycle codes

## The hypergraph product

Let $A$ be an $m\times n$ and $B$ a $p\times q$ binary matrix.
Arrange the variables of the product code on $n\times p$ faces,
$(n\times q)+(m\times p)$ edges and $m\times q$ vertices, with
boundary maps

$$
\partial_2 c=(cB^T,\;Ac),\qquad
\partial_1(u,v)=Au+vB^T.
$$

Then

$$
\partial_1\partial_2 c=AcB^T+AcB^T=0,
$$

because matrix multiplication is associative and addition is XOR.
`Product.chain` proves this for arbitrary rectangular $A$ and $B$;
the reassociation step reuses `adjoint`. By `boundary-cycle`, the
two boundary maps define a CSS code.

Taking $A$ and $B$ to be incidence matrices of cycles of lengths
$\ell$ and $m$ gives the periodic toric checks (`Torus`).

## Logical dimension

Let $a=\mathrm{rank}\,A$ and $b=\mathrm{rank}\,B$. The product code has
$N=nq+mp$ qubits, $X$ checks $\partial_2^T$ and $Z$ checks $\partial_1$, and

$$
k=N-\mathrm{rank}\,\partial_1-\mathrm{rank}\,\partial_2
=(n-a)(q-b)+(m-a)(p-b).
$$

`Dimension.logical-dimension` proves this for all rectangular Boolean
$A,B$, with `rank` the maximal independent row subset of
`Coding.Vector.CSS`.

The argument has four steps.

1. **Kernel of $\partial_2$.** $\ker\partial_2=\{C : AC=0,\ CB=0\}$.
   With kernel generators $K_A,K_T$ and coordinates $S_A,S_T$ of $A$ and
   $B^T$ (`LinearAlgebra.KernelBasis`), the maps
   $X\mapsto K_AXK_T^T$ and $C\mapsto S_ACS_T^T$ are inverse bijections
   between $\nu(A)\times\nu(B^T)$ matrices and this kernel
   (`LinearAlgebra.TensorKernel`).
2. **Nullity.** Vectorize $C$ by columns. By Roth's column lemma
   $\mathrm{vec}(AXB^T)=(B\otimes A)\mathrm{vec}\,X$, so the two maps
   become $E=K_T\otimes K_A$ and $D=S_T\otimes S_A$, and $\partial_2$
   becomes $[I\otimes A;\ B^T\otimes I]$. For the kernel generators $G$
   and coordinates $S$ of $\partial_2$ put $L=SE$ and $R=DG$. Then
   $LR=I$ and $RL=I$, so rank monotonicity gives
   $\nu(\partial_2)=\nu(A)\nu(B^T)$
   (`TensorKernelNullity.nullity-stacked`, `KernelDimension`).
   Nothing is enumerated.
3. **The other boundary.** $\partial_1^T$ is the same stacked map for
   $A^T,B^T$ with the blocks exchanged, so
   $\nu(\partial_1^T)=\nu(A^T)\nu(B)$ and rank-nullity with
   $\mathrm{rank}\,M^T=\mathrm{rank}\,M$ gives both ranks.
4. **Arithmetic.** Write $n=a+\nu(A)$ etc. The identity
   $k+\mathrm{rank}\,\partial_1+\mathrm{rank}\,\partial_2=N$ is proved
   before subtraction is introduced (`dimension-∸`).

`agree₂` and `agree₁` show that the executable `Product.boundary₂` and
`boundary₁` are these matrices on flattened vectors, and `commutes` derives
$\partial_1\partial_2=0$ for them from `Product.chain`. Ranks of $A$ and
$B$ in the Vec representation equal pivot counts by
[rank certificates](009_rank-certificates.md).

Examples (`DimensionExamples`): two $1\times1$ zero matrices give $k=2$;
$2\times2$ identities give $k=0$; $2\times2$ all-ones matrices (rank 1)
give $k=2$; the $1\times2$ check $(1\ 1)$ with itself gives $k=1$; the toric
code on the $3\times3$ torus gives $k=2$. Only the dimension is proved;
no distance bound follows.

Sources: the common-kernel parametrization is the standard
$\ker A\otimes\ker B^T$ description of the homology of a tensor product
of two-term complexes, see
[Tillich and Zémor](https://doi.org/10.1109/TIT.2013.2292061),
and W. E. Roth, *On direct product matrices*, Bull. AMS 40 (1934),
[doi:10.1090/S0002-9904-1934-05899-3](https://doi.org/10.1090/S0002-9904-1934-05899-3).

## BB72 and BB144

`BicycleGrid.Grid l m` places a bicycle code on the periodic grid
$\mathbb{Z}_{l+1}\times\mathbb{Z}_{m+1}$ with

$$
A=x^3+y+y^2,\qquad B=y^3+x+x^2.
$$

On the $6\times6$ grid this is the $[[72,12,6]]$ code, and on the
$12\times6$ grid the $[[144,12,12]]$ code, of
[Bravyi et al.](https://doi.org/10.1038/s41586-024-07107-7).
Commutation, and hence the CSS condition, follows from `ShiftCode`
because grid translations commute.

## A weight-six logical operator of BB72

Number the qubits of the left block by $6x+y$. The pure-X operator
with support $\{0,3,6,12,27,30\}$ has zero Z-syndrome. The dual
word with support $\{0,1,4,5,18,20\}$ lies in $\ker H_X$ and meets
it only at site $0$, so they pair to one and, by `outside`, the
operator is not a stabilizer. Hence the distance of BB72 is at
most six.

The matching lower bound is not proved here.

## Agda sources

- [Hypergraph product](../src/Coding/HypergraphProduct.agda),
  [dimension](../src/Coding/HypergraphProduct/Dimension.agda),
  [commutation](../src/Coding/HypergraphProduct/Commutation.agda),
  [examples](../src/Coding/HypergraphProduct/DimensionExamples.agda).
- [Bicycle grids and toric checks](../src/Coding/BicycleGrid.agda).
- [BB72 logical](../src/Coding/BB72Logical.agda).
