# Averaging spread variations below the plan

In the setting of the lemma on [spreading a positive variation](spreading-a-positive-variation-over-nearby-fibers.md), the average

$$\tilde\sigma = \frac{1}{\mu(A_1) \cdots \mu(A_n)} \int_{A_1 \times \dots \times A_n} \sigma_{t_1, \dots, t_n}\,d\mu(t_1) \cdots d\mu(t_n)$$

is a positive [variation](variations-of-martingale-transport-plans.md) with $\tilde\sigma^+ \le \pi$; hence $\pi - \tilde\sigma$ is a martingale transport plan with the marginals of $\pi$ and strictly smaller cost.

## Depends on

- [Spreading a positive variation over nearby fibers](spreading-a-positive-variation-over-nearby-fibers.md)

## Proof depends on

- [Spreading a positive variation over nearby fibers](spreading-a-positive-variation-over-nearby-fibers.md)
- [Variations of martingale transport plans](variations-of-martingale-transport-plans.md)
- [Measurable selection of spread variations](measurable-selection-of-spread-variations.md)
- [Positive part and cost linearity of averaged variations](positive-part-of-averaged-signed-measures.md)

## Expansion

- Prove that $\frac{1}{\mu(A_1) \cdots \mu(A_n)} \int_{A_1 \times \dots \times A_n} \sum_{i=1}^n \mu(A_i)\, (\delta_{t_i} \otimes \pi_{t_i})\, d\mu(t_1) \cdots d\mu(t_n) = \sum_{i=1}^n \int_{A_i} (\delta_{t_i} \otimes \pi_{t_i})\, d\mu(t_i)$ (Beiglböck and Juillet, 2016, Appendix B.2, proof of Lemma B.7, pp. 63–64).
- Prove that for pairwise disjoint $A_1, \dots, A_n$, $\sum_{i=1}^n \int_{A_i} (\delta_{t_i} \otimes \pi_{t_i})\, d\mu(t_i) = \pi|_{\bigcup_{i=1}^n A_i \times \mathbb R}$ (Beiglböck and Juillet, 2016, Appendix B.2, proof of Lemma B.7, p. 64).

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.2, Lemma B.7 and its proof.
