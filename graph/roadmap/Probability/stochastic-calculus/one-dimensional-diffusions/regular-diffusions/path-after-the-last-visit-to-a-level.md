# The path of a regular diffusion after its last visit to a level

Let $(P_x)$ be a [regular diffusion](regular-diffusion-on-an-interval.md) on $(A,B)$ with a scale function $s$ such that $s(A)=-\infty$ and $s(B)<\infty$, and let $c\in(A,B)$.

1. $P_c$-almost surely $\sigma_c=\sup\{t<\zeta:X_t=c\}<\zeta$. Let $Q_c$ be the law of $(X_{\sigma_c+t})_{t\ge0}$ under $P_c$. Then $Q_c$-almost surely $X_0=c$ and $c<X_t<B$ for $0<t<\zeta$, and for every $z\in(c,B)$

    $$
    T_z<\zeta\quad Q_c\text{-almost surely, and}\quad(X_{T_z+t})_{t\ge0}\text{ has under }Q_c\text{ the law }P_z(\,\cdot\mid T_c=\infty).
    $$

2. Let $Q$ be a probability measure on $\Omega$ with $X_0=c$ and $c<X_t<B$ for $0<t<\zeta$ almost surely, such that for some sequence $z_n\downarrow c$ in $(c,B)$ and all $n$, $T_{z_n}<\zeta$ almost surely and $(X_{T_{z_n}+t})_{t\ge0}$ has the law $P_{z_n}(\,\cdot\mid T_c=\infty)$. Then $Q=Q_c$.
3. Under $Q_c$ the process $(X_t)_{t>0}$ is a Markov process on $(c,B)$ with the transition operators $Q_u^{(c)}$ of the [diffusion conditioned not to visit $c$](conditioning-on-hitting-or-avoiding-a-lower-level.md).

So $Q_c$ extends to the entrance point $c$ the Doob transform $Q^{(c)}$ of the semigroup killed at $T_c$: it is a path law that starts at $c$, leaves $c$ at once and then moves by the transition operators $Q^{(c)}_u$. This path law is what *the diffusion in $[c,B)$ with the generator $[s-s(c)]^{-1}\,\mathcal G\,[s-s(c)]$ started at $c$* means, with the generator formula holding at the points of $(c,B)$ as on the page on conditioning.

## Depends on

- [Regular diffusions on an interval and their scale functions](regular-diffusion-on-an-interval.md)
- [Conditioning a regular diffusion on hitting or avoiding a lower level](conditioning-on-hitting-or-avoiding-a-lower-level.md)

## Proof depends on

- [Hitting probabilities and overall minimum of a regular diffusion that drifts upwards](hitting-probabilities-and-overall-minimum.md)
- [Conditioning a regular diffusion on hitting or avoiding a lower level](conditioning-on-hitting-or-avoiding-a-lower-level.md), item 3

## Related results

- [The three-dimensional Bessel diffusion with entrance at zero](../brownian-local-time-and-excursions/three-dimensional-bessel-diffusion-with-entrance-at-zero.md), the case of a Brownian motion

## Expansion

The proof decomposes the path at its successive passages from $c$ to $z$ and back. A source check compares item 1 with the last part of the theorem cited below.

## Sources

- L. C. G. Rogers, *Williams' characterisation of the Brownian excursion law: proof and applications*, Séminaire de Probabilités XV, Lecture Notes in Mathematics 850, Springer (1981), 227–250, [Numdam](http://www.numdam.org/item/SPS_1981__15__227_0/), Section 3, Theorem 3.4 and equations (18)–(22) (pp. 237–238), for the process after the last visit, as background.

The statement in this form and its proof are derived here.
