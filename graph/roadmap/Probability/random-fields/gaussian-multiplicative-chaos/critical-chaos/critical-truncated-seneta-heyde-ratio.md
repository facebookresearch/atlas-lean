# Seneta–Heyde ratio for barrier-truncated critical chaos

For the star-scale cutoff and barrier notation below, fix $\beta>0$ and a nonempty bounded open set $A$. Let

$$R_t^\beta(A)=\int_A \mathbf 1_{\{\tau_x^\beta>t\}}e^{\sqrt{2d}\,X_t(x)-dt}\,dx,$$

Let $Z^\beta(A)$ be the limit of the uniformly integrable truncation. Use the field-marginal rooted law on $\mathcal F$ defined by

$$
Q^\beta(E)=\frac{1}{\beta|A|}\int_E Z^\beta(A)\,d\mathbb P\qquad(E\in\mathcal F).
$$

On $\mathcal F_t$ the same formula uses $Z_t^\beta(A)$ in place of $Z^\beta(A)$. The ratio is defined $Q^\beta$-almost surely and satisfies

$$\sqrt{t}\,\frac{R_t^\beta(A)}{Z_t^\beta(A)}\longrightarrow \sqrt{\frac{2}{\pi}} \qquad\text{in }L^2(Q^\beta)\text{ as }t\to\infty.$$

## Depends on

- [Star-scale-invariant Gaussian cutoffs](star-scale-invariant-gaussian-cutoffs.md)
- [Barrier-truncated critical derivative martingale](critical-barrier-truncated-derivative-martingale.md)
- [Bessel law at the root of truncated critical chaos](bessel-law-under-critical-rooting.md)
- [Uniform integrability of the critical barrier truncation](uniform-integrability-of-the-critical-truncation.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Girsanov's theorem for bounded progressive drift](../../../stochastic-calculus/it-s-formula/girsanov-change-of-measure-for-bounded-drift.md)
- [The running maximum has the law of $|B_t|$](../../../stochastic-calculus/strong-markov-property-and-reflection-principle/map-i-sup-eq-map-abs.md)

## Expansion

Record the two-root conditional second-moment comparison in Proposition 18 and the spatial decorrelation bounds for its near and far regions.

## Sources

- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Renormalization of critical Gaussian multiplicative chaos and KPZ relation*, Comm. Math. Phys. 330 (2014), 283–330, <https://doi.org/10.1007/s00220-014-2000-6>; locators in [arXiv:1212.0529v3](https://arxiv.org/abs/1212.0529v3), Appendix B, p. 15, the definition of $R_t^\beta(A)$; §B.1, pp. 15–16, for both the finite-time restriction and the full field-marginal law; §B.2, p. 17, Proposition 18, (30)–(32), and its first proof paragraph.
