# Regular points of a disintegration

Let $\pi$ be a probability measure on $\mathbb R^2$ with first marginal $\mu$ and a disintegration $(\pi_x)_{x \in \mathbb R}$. There is a set $S \subseteq \mathbb R$ with $\mu(S) = 1$ such that for every $x \in S$, every rational semiopen interval $B$ and every sequence $N_n = [x - \varepsilon_n, x + \varepsilon_n]$ with $\varepsilon_n \downarrow 0$,

$$\lim_{n \to \infty} \frac{1}{\mu(N_n)} \int_{N_n} |\pi_t(B) - \pi_x(B)|\,d\mu(t) = 0 .$$

## Depends on

- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)

## Proof depends on

- [Quantile representation and exceptional parameters](quantile-representation-and-exceptional-parameters.md)
- [Quantile lift of a transport plan](quantile-lift-of-a-transport-plan.md)
- [Regular set from a quantile lift](regular-set-from-a-quantile-lift.md)
- [Full measure of the regular set](full-measure-of-the-regular-set.md)
- [Quantile formula for conditional laws](quantile-formula-for-conditional-laws.md)
- [Regularity at atoms of the first marginal](regularity-at-atoms-of-the-first-marginal.md)
- [Regularity at non-atoms of the first marginal](regularity-at-non-atoms-of-the-first-marginal.md)
- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)
- The assertion at the start of the proof of Lemma B.2 that validity for one disintegration carries over to every disintegration; its proof is required.
- The almost-sure non-atomic-fiber identification in property (ii) of that proof; its proof is required.
- That the family given by equation (B.4) is a disintegration of $\pi$, which the source sets without proof; its proof is required.

## Expansion

The quantile representation, exceptional parameters, lifted measure, regular set, full-measure assertion, formula (B.4), and the two cases of the source argument are separated into the linked pages above.

Three source claims still require proofs. First, the conclusion for the family (B.4) must transfer to every disintegration: agreement almost everywhere must account both for the integrated conditional laws and for the value at each retained regular point $x$. Second, property (ii) must justify the identification $F_\mu(t)=s$ almost surely on non-atomic fibers with $G_\mu(s)=t$, as used in equation (B.5), including the identification at the chosen regular parameter. Third, the family (B.4) must be shown to be a disintegration of $\pi$, that is, $\int\pi_x\,d\mu(x)=\pi$; at non-atoms this uses the same identification as property (ii). The non-atomic argument depends on the second claim. This page remains not ready until all three have proofs.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, the construction before Lemma B.2, Lemma B.2 and its proof.
