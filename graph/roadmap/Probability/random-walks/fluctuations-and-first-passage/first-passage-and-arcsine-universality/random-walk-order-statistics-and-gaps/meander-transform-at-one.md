# Pollaczek–Spitzer transform of positive-meander occupation at one

Let $S_0=0$ and $S_n=S_{n-1}+X_n$ for integers $n\ge1$, with independent, identically distributed real increments of continuous symmetric probability density. Let $M_1$ be the positive-meander occupation measure of this walk at generating parameter one, and set $\widehat f(k)=\mathbb E[e^{ikX_1}]$ for real $k$. For every $\lambda>0$,

$$
\int_{[0,\infty)} e^{-\lambda y}\,M_1(dy)=\exp\!\left(-\frac{\lambda}{\pi}\int_0^\infty\frac{\log(1-\widehat f(k))}{\lambda^2+k^2}\,dk\right).
$$

Both integrals are finite Lebesgue integrals, the first with respect to $M_1$ and the second with respect to Lebesgue measure. The real logarithm is evaluated for $k>0$, where its argument is positive. The time-zero atom is included in the left-hand integral and contributes $1$.

## Depends on

- [Positive-meander occupation measure](positive-meander-occupation-measure.md)
- [Independence of σ-fields, random variables and events](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Characteristic function of a measure](../../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Pollaczek–Spitzer formula for continuous symmetric random walks](../fluctuation-theory-and-sparre-andersen/pollaczek-spitzer-formula.md)

## Sources

- C. Godrèche and J.-M. Luck, “New insights into the distribution of the topmost gap in random walks and Lévy flights,” J. Stat. Mech. (2025), 073207, arXiv:2502.18391v2, §2, Eqs. (7)–(10), p. 4.
- S. N. Majumdar, P. Mounaix, and G. Schehr, “On the gap and time interval between the first two maxima of long random walks,” J. Stat. Mech. (2014), 09013, arXiv:1405.1222v2, §II, Eqs. (18)–(19); Appendix A, Eqs. (A19)–(A20).
