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

Here $\Gamma$ denotes Euler's gamma function. The transform uses the ordinary Lebesgue integral. The hypothesis specifies the stable index and scale through the small-frequency expansion; the increment law need not itself be strictly stable.

## Expansion

State the Laplace–Stieltjes Tauberian implication for the nondecreasing renewal function $U$, with the unit atom at zero included in $dU$: from $\int_{[0,\infty)}e^{-\lambda y}\,dU(y)\sim(a\lambda)^{-\mu/2}$ as $\lambda\downarrow0$, deduce $U(y)\sim y^{\mu/2}/[a^{\mu/2}\Gamma(1+\mu/2)]$ as $y\to\infty$. The direct Karamata integral theorem does not replace this implication.

## Depends on

- [Pollaczek–Spitzer transform of the ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md)
- [Characteristic function of a measure](../../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Independence of σ-fields, random variables and events](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on


- [Pollaczek–Spitzer transform of the ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md)
- [Scaled log-integral limit for a symmetric Lévy-flight increment law](levy-scaled-log-integral-limit.md)

## Sources

- S. N. Majumdar, P. Mounaix, and G. Schehr, *On the gap and time interval between the first two maxima of long random walks*, J. Stat. Mech. (2014), no. 9, [arXiv:1405.1222v2](https://arxiv.org/abs/1405.1222v2), §I, Eqs. (1)–(2), p. 4 of the authors' version, for the model (a symmetric, bounded and piecewise continuous jump density with this small-frequency expansion), and §III.B, Eqs. (41), (44)–(45), p. 16, for the two asymptotics.
- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, version 1.2.8, [§5.2(i), Eq. (5.2.1)](https://dlmf.nist.gov/5.2.E1), for Euler's gamma function on positive arguments.
