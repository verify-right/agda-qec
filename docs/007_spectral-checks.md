# Group-algebra checks in the Fourier basis

## Diagonalizing convolution

A bicycle code over a finite abelian group $G$ has X-checks
$(p,q)\mapsto a*p+b*q$, where $*$ is convolution in the group
algebra $R[G]$. A Fourier transform $F$ built from a character table
turns convolution into pointwise multiplication:

$$
F(a*p+b*q)(i)=\hat a(i)\hat p(i)+\hat b(i)\hat q(i).
$$

This is `at-frequency`; it reuses the convolution theorem and the
character tables of
[agda-finite-fourier](https://github.com/verify-right/agda-finite-fourier).
A kernel word therefore satisfies one scalar equation per frequency
(`kernel⇒frequency`). If $|G|$ is invertible in $R$ the transform is
invertible and the converse `frequency⇒kernel` holds.

## Augmentation and parity

The trivial character exists over every ring. Its transform is the
augmentation $\varepsilon(f)=\sum_g f(g)$, which is multiplicative:
$\varepsilon(a*f)=\varepsilon(a)\varepsilon(f)$ (`Augment.product`).

Over $\mathbb{F}_2$, $\varepsilon(f)$ is the parity of the weight of
$f$. If $a$ and $b$ have odd weight and $a*p+b*q=0$, then

$$
0=\varepsilon(a*p+b*q)=\varepsilon(p)+\varepsilon(q),
$$

so every X-cycle has even total weight (`even-cycle`).

## Characteristic two

Over $\mathbb{F}_2$ the only unit is $1$, so every
$\mathbb{F}_2$-valued character is trivial (`trivial-character`).
The Fourier argument above therefore needs an extension field.

When $|G|$ is even, $\mathbb{F}_2[G]$ is not semisimple
([Maschke's theorem](https://en.wikipedia.org/wiki/Maschke%27s_theorem)).
In $\mathbb{F}_2[C_2]$ the element $\epsilon=1+x$ satisfies
$\epsilon^2=0$ (`nilpotent`). `EvenGrid` uses such a nilpotent
check on the $2\times2$ grid: $a*a=0$ with $a\ne0$.

When $|G|$ is odd, the algebra splits. Since
$x^3-1=(x+1)(x^2+x+1)$ over $\mathbb{F}_2$, the
[Chinese remainder theorem](https://en.wikipedia.org/wiki/Chinese_remainder_theorem)
gives

$$
\mathbb{F}_2[C_3]\cong\mathbb{F}_2\times\mathbb{F}_4,
$$

evaluating at $1$ and at a root $\omega$ of $x^2+x+1$.
`CyclicSpectrum` checks that `encode` is a bijective ring
homomorphism by exhausting all inputs.

## Agda sources

- [Spectral checks](../src/Coding/SpectralCheck.agda).
- [Parity of cycles](../src/Coding/Parity.agda).
- [The 2 × 2 grid](../src/Coding/EvenGrid.agda).
- [Group algebras of C₂ and C₃](../src/Coding/CyclicSpectrum.agda).
