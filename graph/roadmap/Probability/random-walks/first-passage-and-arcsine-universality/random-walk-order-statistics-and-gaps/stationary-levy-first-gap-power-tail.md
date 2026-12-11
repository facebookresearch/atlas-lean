# Power-law tail of the stationary first gap of a Lévy flight

In the symmetric Lévy-flight regime, the survival tail of the stationary topmost gap has exponent $\mu$, whereas the single ladder-height tail has exponent $\mu/2$.

Let the walk have i.i.d. increments with a continuous symmetric density $f$. For $0<\mu<2$ and $a>0$, take the small-frequency expansion $1-\widehat f(k)\sim(a|k|)^\mu$ and the algebraic density tail

$$
f(x)\sim\frac{a^\mu\Gamma(1+\mu)\sin(\pi\mu/2)}{\pi|x|^{1+\mu}}\qquad(|x|\to\infty).
$$

Use the [ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md) $U$ and let $D$ be the [stationary first gap](stationary-first-gap-via-ladder-heights.md). For $\delta\to\infty$,

$$
\int_0^\infty f(\delta+y)U(y)\,dy\sim
\frac{a^{\mu/2}}{\Gamma(1-\mu/2)}\,\delta^{-\mu/2},
\qquad
\mathbb P(D>\delta)\sim\frac{a^\mu}{\Gamma(1-\mu/2)^2}\,\delta^{-\mu}.
$$

The density of $D$, written $p_{\rm gap}$, has the tail

$$
p_{\rm gap}(\delta)\sim\frac{\mu a^\mu}{\Gamma(1-\mu/2)^2}\,\delta^{-1-\mu}.
$$

These are large-gap limits after the trajectory length tends to infinity at fixed gap rank one, not a scaling limit as the rank increases. The endpoint $\mu=2$ is not included.

## Expansion

State the uniform integrable bounds for rescaling the renewal integrals and identify the limiting beta integral and its constant. The density statement needs the first ladder-height density asymptotics, not differentiation of an unspecified $o(1)$ survival error.

## Depends on

- [Stationary first gap of a continuous symmetric walk via ladder heights](stationary-first-gap-via-ladder-heights.md)
- [Ladder renewal growth in the symmetric Lévy-flight regime](levy-ladder-renewal-asymptotics.md)

## Proof depends on

- [Stationary first gap of a continuous symmetric walk via ladder heights](stationary-first-gap-via-ladder-heights.md)
- [Ladder renewal growth in the symmetric Lévy-flight regime](levy-ladder-renewal-asymptotics.md)

## Sources

- S. N. Majumdar, P. Mounaix, and G. Schehr, *On the gap and time interval between the first two maxima of long random walks*, J. Stat. Mech. (2014), no. 9, [arXiv:1405.1222v2](https://arxiv.org/abs/1405.1222v2), §III.B, Eqs. (46)–(50), pp. 16–17, including the $I_2$ integral in Eq. (48), and Eq. (28) for its definition.
- C. Godrèche and J.-M. Luck, *New insights into the distribution of the topmost gap in random walks and Lévy flights*, J. Stat. Mech. (2025), 073207, [arXiv:2502.18391v2](https://arxiv.org/abs/2502.18391v2), §2, Eqs. (4) and (18), pp. 4–5, for the survival probability and its ladder-height tail, and §3, Eqs. (30)–(34), p. 7, for the large-gap density.
