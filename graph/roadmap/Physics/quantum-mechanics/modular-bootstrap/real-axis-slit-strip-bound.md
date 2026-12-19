# Real-axis slit-strip bound with explicit tip dependence

**Lemma (Claude, Proposition 6.4, real-axis estimate (C.16)).** Let $c\ge40$, $c'=c-1$, and let $g\in\overline{\mathcal A}$ be a nonzero admissible functional. Write $G(x)=g(c'x^2/3)$ and $M[g]=\int_0^\infty |g(t)|V(t)\,dt$ for its absolute mass against the Cardy weight $V$. Set $x_*=\operatorname{arsinh}(1)/\pi$. Let $U$ be the harmonic potential in the strip $|\operatorname{Im}b|<1/2$ cut along the real rays $|x|\ge x_*$. It has at most linear growth in $|\operatorname{Re}b|$, vanishes on the horizontal edges, and takes the boundary value $-2\pi|x|/3$ on both lips of each slit, continuously up to the tips.

There is an absolute constant $C$ such that for every real $x$ with $|x|<x_*$,

$$
|G(x)|\le C(c')^3(x_*-|x|)^{-5}\exp\bigl(c'U(x)\bigr)M[g].
$$

To see the dependence on $x$, put $d=x_*-|x|$, the distance to the nearer tip. By (C.14)–(C.15), the upper bound on $\log|G(x)|$ consists of $c'U(x)+\log M[g]+2\log c'$, the entropy term of harmonic measure on the slits as seen from $x$, and an error bounded above by an absolute constant times $1+|x|$. Lemma C.2(ii) bounds the entropy term by an absolute constant plus $5\log(1/d)$. Since $|x|<x_*$, the remaining error is uniformly bounded. Using $2\log c'\le3\log c'$ and exponentiating gives the stated form of (C.16); at a zero of $G$, the multiplicative inequality holds directly.

## Depends on

- [Odd radial functionals, vacuum feasibility, and last sign threshold](functional-class.md)
- [Cardy weight](cardy-weight-2.md)
- [Cardy-weighted mass](cardy-mass.md)
- [The slit-strip extremal potential and zero law](strip-potential-and-zero-law.md)

## Proof depends on

- [Weighted mass bound on the strip edges](cardy-strip-edge-bound.md)

## Sources

- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [proof of Proposition 6.4, (C.14)–(C.16), p. 89](https://hexagonmath.org/pdf/2611.00174v1#page=89).
- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [§6.8, entropy bound from Lemma C.2(ii), p. 36](https://hexagonmath.org/pdf/2611.00174v1#page=36).
