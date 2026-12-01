# The BB18 code: kernel dimension and distance four

## Logical operators

A CSS code with checks $H_X$ and $H_Z$ detects a Pauli error
$X^xZ^z$ through the syndromes $H_Zx$ and $H_Xz$.
An error with zero syndrome is harmless when it is a product of
stabilizers, that is, when $x$ lies in the row space of $H_X$ and
$z$ lies in the row space of $H_Z$.

The record `Logical x z` collects the remaining case:

- $H_Zx=0$ and $H_Xz=0$;
- $x\notin\mathrm{row}(H_X)$ or $z\notin\mathrm{row}(H_Z)$.

The distance $d$ is the least weight of a logical operator, where
the weight counts positions on which $x$ or $z$ is nonzero.
A $Y$ error occupies one position.

## Certifying nonmembership

To show $v\notin\mathrm{row}(H)$, exhibit $w$ with $Hw=0$ and
$w\cdot v=1$. If $v=H^Ts$, then

$$
w\cdot v=w\cdot H^Ts=(Hw)\cdot s=0,
$$

a contradiction. This is `outside`; its proof reuses `adjoint`.

## A lower bound

`CSS.lower d` derives $d+1\le\mathrm{wt}(x,z)$ for every logical
operator from two finite checks: every cycle of weight at most $d$
on each side is a stabilizer. A logical operator of weight at most
$d$ would have two stabilizer components, contradicting
nontriviality.

For BB18 a stronger statement holds: no nonzero word of weight at
most three has zero syndrome. `LowWeight.all-small` enumerates all
$\binom{18}{0}+\dots+\binom{18}{3}=988$ such words,
branching on each bit and decreasing a budget for each one.
`sound` turns the Boolean result into a proof about all words.

Evaluating the matrix of a group-algebra convolution for each word
is slower than reading packed column masks, so `BB18Distance` checks
the packed columns `H` and then transfers the result to $H_X$ and
$H_Z$ by `apply-congˡ`.

## The upper bound

The pure-X operator `u` with support $\{0,1,7,10\}$ has zero
Z-syndrome. The word `v` with support $\{0,2,6,9\}$ is in the
kernel of $H_X$ and pairs to one with `u`, so `u` is not an X
stabilizer. Together with `lower-four`, this proves that the
distance is exactly four.

## Kernel dimension

Gaussian elimination on the BB18 check matrix finds seven pivots and
eleven free columns. Lean-QEC packs eleven kernel vectors into a
single constant. `identity-columns` shows that they restrict to the
identity matrix on the free columns, which makes them independent;
`orth` shows that they lie in the kernel. By the information set
argument of the [elimination tutorial](004_gaussian-elimination.md)
they form a basis.

Because $H_X$ and $H_Z$ have the same entries, `transfer` gives
a basis of both kernels.

With the standard formula $k=n-\mathrm{rank}\,H_X-\mathrm{rank}\,H_Z$
these counts give $k=18-7-7=4$ logical qubits, so BB18 is an
$[[18,4,4]]$ code. The formula itself is not formalized here.

## Agda sources

- [Bounded-weight enumeration](../src/Coding/LowWeight.agda).
- [Logical operators and distance](../src/Coding/Distance.agda).
- [BB18 distance](../src/Coding/BB18Distance.agda).
- [BB18 kernel basis](../src/Coding/BB18Basis.agda).
