# Ladder renewal growth in the symmetric Lévy-flight regime

The strict ascending ladder renewal function grows with exponent half the Lévy index in the symmetric heavy-tailed regime.

Let the increments of the walk be i.i.d. with a bounded continuous symmetric density $f$ on $\mathbb R$ and characteristic function $\widehat f$. Assume that for some $0<\mu<2$ and $a>0$,

$$
1-\widehat f(k)\sim(a|k|)^\mu\qquad(k\to0).
$$

Write $U$ for the [strict ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md), with its unit atom at zero. Then

$$
\int_{[0,\infty)}e^{-\lambda y}\,dU(y)\sim(a\lambda)^{-\mu/2}\qquad(\lambda\downarrow0)
$$

and

$$
U(y)\sim\frac{y^{\mu/2}}{a^{\mu/2}\Gamma(1+\mu/2)}\qquad(y\to\infty).
$$

The hypothesis specifies the stable index and scale through the small-frequency expansion; the increment law need not itself be strictly stable.

## Expansion

State the scaled log-integral limit at small positive Laplace parameter and the Laplace–Stieltjes Tauberian step for a nondecreasing renewal function. The direct Karamata integral theorem does not replace the Laplace–Stieltjes step.

## Depends on

- [Pollaczek–Spitzer transform of the ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md)

## Proof depends on

- [Pollaczek–Spitzer transform of the ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md)

## Sources

- S. N. Majumdar, P. Mounaix, and G. Schehr, *On the gap and time interval between the first two maxima of long random walks*, J. Stat. Mech. (2014), no. 9, [arXiv:1405.1222v2](https://arxiv.org/abs/1405.1222v2), §I, Eqs. (1)–(2), p. 4 of the authors' version, for the model (a symmetric, bounded and piecewise continuous jump density with this small-frequency expansion), and §III.B, Eqs. (41), (44)–(45), p. 16, for the two asymptotics.
