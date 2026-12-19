# Power-law tail of the stationary first gap of a Lévy flight

In the symmetric Lévy-flight regime, the survival tail of the stationary topmost gap has exponent $\mu$, whereas the single ladder-height tail has exponent $\mu/2$.

Let the walk have i.i.d. increments with a continuous symmetric density $f$. For $0<\mu<2$ and $a>0$, take the small-frequency expansion $1-\widehat f(k)\sim(a|k|)^\mu$ as $k\to0$ and the algebraic density tail

$$
f(x)\sim\frac{a^\mu\Gamma(1+\mu)\sin(\pi\mu/2)}{\pi|x|^{1+\mu}}\qquad(|x|\to\infty).
$$

Here $\Gamma$ denotes Euler's gamma function. Use the [ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md) $U$ and let $D$ be the [stationary first gap](stationary-first-gap-via-ladder-heights.md). The integral uses the ordinary Lebesgue integral. For $\delta\to\infty$,

$$
\int_0^\infty f(\delta+y)U(y)\,dy\sim
\frac{a^{\mu/2}}{\Gamma(1-\mu/2)}\,\delta^{-\mu/2},
\qquad
\mathbb P(D>\delta)\sim\frac{a^\mu}{\Gamma(1-\mu/2)^2}\,\delta^{-\mu}.
$$

Let

$$
p_{\rm gap}(\delta)=2\left(\int_{[0,\infty)}f(\delta+y)\,dU(y)\right)\left(\int_0^\infty f(\delta+y)U(y)\,dy\right),\qquad\delta\ge0,
$$

where the first integral is the Lebesgue–Stieltjes integral, which includes the unit atom of $dU$ at zero. This $p_{\rm gap}$ is a density of $D$, and it has the tail

$$
p_{\rm gap}(\delta)\sim\frac{\mu a^\mu}{\Gamma(1-\mu/2)^2}\,\delta^{-1-\mu}.
$$

These are large-gap limits after the trajectory length tends to infinity at fixed gap rank one, not a scaling limit as the rank increases. The endpoint $\mu=2$ is not included.

## Expansion

- Prove that the functions $x\mapsto\delta^{1+\mu/2}f(\delta(1+x))\,U(\delta x)$ on $(0,\infty)$, for $\delta\ge1$, have a common integrable majorant (not covered in Majumdar, Mounaix and Schehr, 2014, §III.B).
- Prove that $\int_0^\infty x^{\mu/2}(1+x)^{-1-\mu}\,dx=\Gamma(1+\mu/2)\,\Gamma(\mu/2)/\Gamma(1+\mu)$ (stated without proof in Majumdar, Mounaix and Schehr, 2014, §III.B, after Eqs. (47) and (48)).
- Prove that $\dfrac{\Gamma(1+\mu)\sin(\pi\mu/2)}{\pi\,\Gamma(1+\mu/2)}\cdot\dfrac{\Gamma(1+\mu/2)\,\Gamma(\mu/2)}{\Gamma(1+\mu)}=\dfrac1{\Gamma(1-\mu/2)}$ (Majumdar, Mounaix and Schehr, 2014, §III.B, Eq. (48), with the reflection formula after Eq. (47)).
- Prove that the first [strict ascending ladder height](../fluctuation-theory-and-sparre-andersen/ladder-epochs-and-ladder-heights.md) $H$ has density $\delta\mapsto\int_{[0,\infty)}f(\delta+y)\,dU(y)$ on $(0,\infty)$ (used without proof in Godrèche and Luck, 2025, §2, Eq. (17), citing C. Godrèche, S. N. Majumdar and G. Schehr, *Exact statistics of record increments of random walks and Lévy flights*, 2016).
- Prove that $\int_{[0,\infty)}f(\delta+y)\,dU(y)\sim\dfrac{\mu\,a^{\mu/2}}{2\,\Gamma(1-\mu/2)}\,\delta^{-1-\mu/2}$ as $\delta\to\infty$ (stated without proof in Majumdar, Mounaix and Schehr, 2014, §III.B, Eq. (47)).

The density statement needs the first ladder-height density asymptotics, not differentiation of an unspecified $o(1)$ survival error.

## Depends on

- [Stationary first gap of a continuous symmetric walk via ladder heights](stationary-first-gap-via-ladder-heights.md)
- [Pollaczek–Spitzer transform of the ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md)
- [Characteristic function of a measure](../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Stationary first gap of a continuous symmetric walk via ladder heights](stationary-first-gap-via-ladder-heights.md)
- [Ladder renewal growth in the symmetric Lévy-flight regime](levy-ladder-renewal-asymptotics.md)
- [The beta integral in terms of the gamma function](../../../../Analysis/special-functions/gamma-function/gamma-beta-relation.md)

## Sources

- S. N. Majumdar, P. Mounaix, and G. Schehr, *On the gap and time interval between the first two maxima of long random walks*, J. Stat. Mech. (2014), no. 9, [arXiv:1405.1222v2](https://arxiv.org/abs/1405.1222v2), §III.B, Eqs. (46)–(50), pp. 16–17, including the $I_2$ integral in Eq. (48), and Eq. (28) for its definition.
- C. Godrèche and J.-M. Luck, *New insights into the distribution of the topmost gap in random walks and Lévy flights*, J. Stat. Mech. (2025), 073207, [arXiv:2502.18391v2](https://arxiv.org/abs/2502.18391v2), §2, Eqs. (4) and (18), pp. 4–5, for the survival probability and its ladder-height tail, and §3, Eqs. (30)–(34), p. 7, for the large-gap density.
- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, version 1.2.8, [§5.2(i), Eq. (5.2.1)](https://dlmf.nist.gov/5.2.E1), for Euler's gamma function on positive arguments.
