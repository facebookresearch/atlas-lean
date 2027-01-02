# Ordinary Laplace transform of cumulative meander occupation

Let $S_0=0$ and $S_n=S_{n-1}+X_n$ for integers $n\ge1$, with independent, identically distributed real increments of continuous symmetric probability density. Let $M_1$ be the positive-meander occupation measure of this walk at generating parameter one. For $x\ge0$ set $C(x)=M_1([0,x])$. For every $\lambda>0$, the two finite transforms satisfy

$$
\int_0^\infty e^{-\lambda x}C(x)\,dx=\frac1\lambda\int_{[0,\infty)} e^{-\lambda y}\,M_1(dy).
$$

The atom at zero contributes $1$ to the measure transform on the right before division by $\lambda$. In $C$ it contributes the constant $1$ on $[0,\infty)$, hence it contributes $1/\lambda$ to the ordinary transform on the left.

## Depends on

- [Positive-meander occupation measure](positive-meander-occupation-measure.md)
- [Independence of σ-fields, random variables and events](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The one-sided Laplace transform](../../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace.md)

## Proof depends on

- [Pollaczek–Spitzer transform of positive-meander occupation at one](meander-transform-at-one.md)

## Sources

- S. N. Majumdar, P. Mounaix, and G. Schehr, “On the gap and time interval between the first two maxima of long random walks,” J. Stat. Mech. (2014), 09013, arXiv:1405.1222v2, §II, paired transforms in Eq. (22), p. 12, and the use of the cumulative function at one in Eq. (26), p. 13; Appendix A, Eq. (A8), for the full atom at the lower endpoint.
- C. Godrèche and J.-M. Luck, “New insights into the distribution of the topmost gap in random walks and Lévy flights,” J. Stat. Mech. (2025), 073207, arXiv:2502.18391v2, §2, Eqs. (9) and (11) and the normalization following Eq. (12), pp. 4–5.
