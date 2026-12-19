# Regular points of a disintegration

Let $\pi$ be a probability measure on $\mathbb R^2$ with first marginal $\mu$ and a disintegration $(\pi_x)_{x \in \mathbb R}$. There is a set $S \subseteq \mathbb R$ with $\mu(S) = 1$ such that for every $x \in S$, every rational semiopen interval $B$ and every sequence $N_n = [x - \varepsilon_n, x + \varepsilon_n]$ with $\varepsilon_n \downarrow 0$,

$$\lim_{n \to \infty} \frac{1}{\mu(N_n)} \int_{N_n} |\pi_t(B) - \pi_x(B)|\,d\mu(t) = 0 .$$

## Depends on

- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)

## Proof depends on

- [Continuity of the quantile function off its exceptional parameters](quantile-representation-and-exceptional-parameters.md)
- [Quantile lift of a transport plan](quantile-lift-of-a-transport-plan.md)
- [Regular set from a quantile lift](regular-set-from-a-quantile-lift.md)
- [Full measure of the regular set](full-measure-of-the-regular-set.md)
- [Quantile formula for conditional laws](quantile-formula-for-conditional-laws.md)
- [Regularity at atoms of the first marginal](regularity-at-atoms-of-the-first-marginal.md)
- [Regularity at non-atoms of the first marginal](regularity-at-non-atoms-of-the-first-marginal.md)
- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)

## Expansion

- Prove that the conclusion for the family given by the [quantile formula for conditional laws](quantile-formula-for-conditional-laws.md) holds for every disintegration of $\pi$ (stated without proof in Beiglböck and Juillet, 2016, Appendix B.1, start of the proof of Lemma B.2).
- Prove that the family given by the [quantile formula for conditional laws](quantile-formula-for-conditional-laws.md) is a disintegration of $\pi$ (used without proof in Beiglböck and Juillet, 2016, Appendix B.1, proof of Lemma B.2).

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, the construction before Lemma B.2, Lemma B.2 and its proof.
