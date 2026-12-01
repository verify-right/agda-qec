# Bounded-distance decoding of CSS codes

## Equal syndromes differ by a cycle

Let a CSS code have checks $H_X$ and $H_Z$. An error $X^xZ^z$
produces syndromes $(H_Zx,\;H_Xz)$. If a decoder returns
$X^yZ^t$ with the same syndromes, linearity gives

$$
H_Z(x+y)=0,\qquad H_X(z+t)=0.
$$

This is `same-syndrome`. The residual error $X^{x+y}Z^{z+t}$ has
zero syndrome, so it is either a stabilizer or a logical operator.

## The triangle inequality

The weight $w(x,z)$ counts positions on which $x$ or $z$ is nonzero.
At a single position the residual is nonzero only if one of the two
errors is nonzero there, which gives

$$
w(x+y,\;z+t)\le w(x,z)+w(y,t).
$$

`local-bound` checks the sixteen cases of one position; `triangle`
extends the inequality by induction on the length.

## Correction below half the distance

Suppose every logical operator has weight at least $d$, and both
errors have total weight $w(x,z)+w(y,t)<d$. By the triangle
inequality the residual has weight below $d$, so it cannot be
logical: both components lie in the stabilizer row spaces.
`correct-mod-stabilizers` returns explicit stabilizer coefficients.
The row-span decision `span?` solves $H^Ts=v$ by
[Gaussian elimination](004_gaussian-elimination.md), so no case
analysis is classical.

This is the standard fact that a code of distance $d$ corrects every
error of weight $r$ with $2r<d$, specialized to the binary CSS model.

## A decoder

`bounded?` searches all Pauli supports of weight at most $r$.
At each position it branches over $I$, $X$, $Z$ and $Y$ and spends
one unit of budget on any non-identity Pauli, so a $Y$ costs one.
Its result is a decision: either an error within the radius with the
required property, or a proof that none exists.

`Decode.recover?` searches for an error with prescribed syndromes.
`correct` states that, if $2r<d$ and the actual error has weight at
most $r$, the search succeeds and its answer differs from the actual
error by a stabilizer. The statement is phrased about the result of
the executable search through `Outcome`.

The search is exponential in the radius and is meant for small codes
and radii.

## BB18

`single-error` instantiates the guarantee with $d=4$ from
`lower-four` and $r=1$, since $1+1<4$.
`found-y` runs the decoder on the syndromes of a $Y$ error at
qubit 5 during type checking.

## Agda sources

- [Logical operators](../src/Coding/Logical.agda).
- [Correction modulo stabilizers](../src/Coding/Correction.agda).
- [Bounded decoder](../src/Coding/BoundedDecoder.agda).
- [BB18 decoder](../src/Coding/BB18Decoder.agda).
