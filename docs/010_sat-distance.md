# Distance bounds from SAT refutations

## Idea

The distance of a CSS code is at least $d$ when no logical operator
has weight below $d$. Exhaustive search over all such operators is
infeasible beyond small codes. Instead one writes a propositional
formula that every low-weight logical operator would satisfy, and
proves the formula unsatisfiable. An unsatisfiability proof found by
a SAT solver can be checked independently, so the solver need not be
trusted.

## Separators make nontriviality local

A zero-syndrome error $X^xZ^z$ is logical when
$x\notin\mathrm{row}(H_X)$ or $z\notin\mathrm{row}(H_Z)$.
Nonmembership is not directly a Boolean constraint on $x$. By the
separation theorem it is equivalent to the existence of a witness:

$$
v\notin\mathrm{row}(H)\iff\exists u.\;Hu=0\ \text{and}\ u\cdot v=1.
$$

The backward direction is `outside`. The forward direction
`Coding.Vector.Separation.separate` is proved by induction on the
rows: if the witness $w$ for the remaining rows detects the new row
$r$, combine it with a witness $u$ for $v+r$. `Coding.Separation`
states it for Fin-indexed matrices.

## The formula

The formula has four blocks of $n$ input variables: the components
$x,z$ of the error and separators $w,u$. It asserts

1. $H_Zx=0$ and $H_Xz=0$;
2. the Pauli weight of $(x,z)$ is at most $d-1$, counting $Y$ once;
3. $H_Xw=0$ and $w\cdot x=1$, or $H_Zu=0$ and $u\cdot z=1$.

`CSSExpression` builds this as a Boolean expression and proves that a
low-weight logical operator with its separator satisfies it.
`CircuitExpr` compiles expressions to straight-line gate programs and
`CircuitCNF` produces clauses with one fresh variable per gate, in
the style of the
[Tseitin transformation](https://en.wikipedia.org/wiki/Tseytin_transformation).
`formula-valid` proves that the computed gate values satisfy every
clause.

The theorem `low-error⇒satisfiable` combines these: every logical
operator of weight below $d$ yields a satisfying assignment.

## Checked refutations

`Sat.Resolution` represents a
[resolution](https://en.wikipedia.org/wiki/Resolution_(logic))
proof as a sequence of resolution steps from the input clauses.
`check` validates each step and that the final clause is empty, and
`unsat` proves that a checked proof leaves no satisfying assignment.
`resolution⇒distance` concludes `DistanceAtLeast c d`.

`checked-refutation⇒verified` combines such a refutation with
[rank certificates](009_rank-certificates.md) and a logical witness of
weight $d$ to obtain the full `Verified` record.
`Sat.Examples.OneRefutation` carries out the complete chain for a
one-qubit code with 24 variables and 48 clauses.

The encoding and checker are a prototype: refutations for larger codes
have not been produced, and checking them by normalization in Agda
may be slow.

## Agda sources

- [Separation](../src/Coding/Vector/Separation.agda),
  [Fin-indexed separation](../src/Coding/Separation.agda).
- [Resolution](../src/Sat/Resolution.agda),
  [circuits](../src/Sat/CircuitExpr.agda),
  [CNF](../src/Sat/CircuitCNF.agda).
- [CSS expression](../src/Sat/CSSExpression.agda),
  [CSS to CNF](../src/Sat/CSSCNF.agda),
  [certificates](../src/Sat/RankedCSS.agda).
- [Examples](../src/Sat/Examples/).
