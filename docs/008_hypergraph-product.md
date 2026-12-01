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

- [Hypergraph product](../src/Coding/HypergraphProduct.agda).
- [Bicycle grids and toric checks](../src/Coding/BicycleGrid.agda).
- [BB72 logical](../src/Coding/BB72Logical.agda).
