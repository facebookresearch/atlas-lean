# Positive part and cost linearity of averaged variations

Let $(\Omega, \mathcal F, \rho)$ be a probability space with [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) $\rho$, let $c : \mathbb R^2 \to \mathbb R$ be a continuous cost satisfying the sufficient integrability condition, and let $\omega \mapsto \sigma_\omega$ be a [measurable](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) family of finite signed Borel measures on $\mathbb R^2$ with [Jordan decompositions](../../../signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md) $\sigma_\omega = \sigma_\omega^+ - \sigma_\omega^-$ such that $\int_\Omega |\sigma_\omega|(\mathbb R^2)\, d\rho(\omega) < \infty$ and $\int_\Omega \int_{\mathbb R^2} |y|\, d|\sigma_\omega|(x, y)\, d\rho(\omega) < \infty$. Set $\tilde\sigma(E) = \int_\Omega \sigma_\omega(E)\, d\rho(\omega)$ for every Borel set $E \subseteq \mathbb R^2$.

1. The positive part $\tilde\sigma^+$ of $\tilde\sigma$ satisfies $\tilde\sigma^+ \le \int_\Omega \sigma_\omega^+\, d\rho(\omega)$.
2. If $\sigma_\omega$ is a positive [variation](variations-of-martingale-transport-plans.md) in the cone of [nearby positive variations](positive-variations-near-a-finitely-supported-variation.md) for every $\omega \in \Omega$ and $\int_\Omega \int_{\mathbb R^2} |c|\, d|\sigma_\omega|\, d\rho(\omega) < \infty$, then $\tilde\sigma$ is a positive variation with $\int_{\mathbb R^2} c\, d\tilde\sigma = \int_\Omega \bigl(\int_{\mathbb R^2} c\, d\sigma_\omega\bigr)\, d\rho(\omega) > 0$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Jordan decomposition of a finite signed measure](../../../signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md)
- [Variations of martingale transport plans](variations-of-martingale-transport-plans.md)
- [Positive variations near a finitely supported positive variation](positive-variations-near-a-finitely-supported-variation.md)

## Proof depends on

None.

## Expansion

- Define the finite nonnegative Borel measure $\nu^+(E) = \int_\Omega \sigma_\omega^+(E)\, d\rho(\omega)$ on $\mathbb R^2$ (used without proof in Beiglböck and Juillet, 2016, Appendix B.2, proof of Lemma B.7, p. 63).
- Define the finite nonnegative Borel measure $\nu^-(E) = \int_\Omega \sigma_\omega^-(E)\, d\rho(\omega)$ on $\mathbb R^2$ (used without proof in Beiglböck and Juillet, 2016, Appendix B.2, proof of Lemma B.7, p. 63).
- Prove that $\tilde\sigma = \nu^+ - \nu^-$ as finite signed Borel measures on $\mathbb R^2$ (used without proof in Beiglböck and Juillet, 2016, Appendix B.2, proof of Lemma B.7, p. 63).
- Prove that whenever a finite signed Borel measure $\tilde\sigma$ equals $\nu^+ - \nu^-$ for finite nonnegative Borel measures $\nu^+$ and $\nu^-$, its Jordan positive part satisfies $\tilde\sigma^+ \le \nu^+$ (used without proof in Beiglböck and Juillet, 2016, Appendix B.2, proof of Lemma B.7, p. 63).
- Prove that both marginals of $\tilde\sigma$ vanish whenever both marginals of every $\sigma_\omega$ vanish (Beiglböck and Juillet, 2016, Appendix B.2, proof of Lemma B.7, p. 63).
- Prove that the second marginal of $|\tilde\sigma|$ has finite first moment under $\int_\Omega \int_{\mathbb R^2} |y|\, d|\sigma_\omega|(x, y)\, d\rho(\omega) < \infty$ (Beiglböck and Juillet, 2016, Appendix B.2, proof of Lemma B.7, p. 63).
- Prove that a disintegration of $\tilde\sigma$ with respect to the first marginal of $|\tilde\sigma|$ has equal positive and negative conditional means almost everywhere whenever every $\sigma_\omega$ has this property (stated without proof in Beiglböck and Juillet, 2016, Appendix B.2, proof of Lemma B.7, p. 63).

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.2, proof of Lemma B.7 (p. 63).
