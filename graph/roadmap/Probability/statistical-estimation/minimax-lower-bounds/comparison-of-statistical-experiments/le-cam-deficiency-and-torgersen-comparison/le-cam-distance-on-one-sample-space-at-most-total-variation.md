# Le Cam distance between experiments on one sample space is at most the supremum of their total variation norms

For two statistical experiments on the same measurable space, each one-sided Le Cam deficiency, and hence the Le Cam distance, is at most the supremum over the parameter set of the total-variation norms $\|P_\theta - Q_\theta\|_1$; so sequences of such experiments whose supremum tends to zero are asymptotically equivalent.

Let $\Theta$ be a nonempty set, let $(\mathcal{X}, \mathcal{A})$ be a measurable space, and let $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ and $\mathcal{F} = (\mathcal{X}, \mathcal{A}, \{Q_\theta : \theta \in \Theta\})$ be statistical experiments on it. Write $\|P_\theta - Q_\theta\|_1 = |P_\theta - Q_\theta|(\mathcal{X}) \in [0, 2]$ for the total-variation norm. Then

$$
\delta(\mathcal{E}, \mathcal{F}) \le \sup_{\theta \in \Theta} \|P_\theta - Q_\theta\|_1, \qquad \delta(\mathcal{F}, \mathcal{E}) \le \sup_{\theta \in \Theta} \|P_\theta - Q_\theta\|_1,
$$

and therefore

$$
\Delta(\mathcal{E}, \mathcal{F}) \le \sup_{\theta \in \Theta} \|P_\theta - Q_\theta\|_1.
$$

Consequently, if for each $n \ge 1$ the experiments $\mathcal{E}_n = (\mathcal{X}_n, \mathcal{A}_n, \{P_{n,\theta} : \theta \in \Theta\})$ and $\mathcal{F}_n = (\mathcal{X}_n, \mathcal{A}_n, \{Q_{n,\theta} : \theta \in \Theta\})$ share a sample space and $\sup_{\theta \in \Theta} \|P_{n,\theta} - Q_{n,\theta}\|_1 \to 0$ as $n \to \infty$, then $(\mathcal{E}_n)$ and $(\mathcal{F}_n)$ are asymptotically equivalent.

## Depends on

- [Statistical experiment and dominated experiment](../statistical-experiments-and-decision-risk/statistical-experiment.md)
- [One-sided Le Cam deficiency](le-cam-deficiency.md)
- [Le Cam pseudometric and experiment types](le-cam-pseudometric.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/total-variation-distance/total-variation-dist.md)
- [Total variation norm is twice the supremum over events](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/tv-dist-eq-two-mul-total-variation-dist.md)
- [Asymptotic equivalence of sequences of experiments](../../../asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/asymptotic-equivalence-of-experiments.md)

## Proof depends on

- [Randomized decision rule, Bayes risk, and minimax risk](../statistical-experiments-and-decision-risk/randomized-decision-rule-and-risk.md)
- [Expectations of bounded test functions differ by at most twice the total variation](../../../../convergence-of-measures/integral-sub-integral-le-two-mul-total-v.md)
- [Le Cam's randomization criterion for epsilon-deficiency](le-cam-randomization-criterion.md)

## Sources

- M. Nussbaum, "Asymptotic equivalence of density estimation and Gaussian white noise", *Annals of Statistics* 24(6) (1996), 2399–2430, proof of Proposition 2.2, p. 2404, [DOI:10.1214/aos/1032181160](https://doi.org/10.1214/aos/1032181160).
- L. D. Brown and M. G. Low, "Asymptotic equivalence of nonparametric regression and white noise", *Annals of Statistics* 24(6) (1996), 2384–2398, Section 3, (3.2) and Theorem 3.1, p. 2388, [DOI:10.1214/aos/1032181159](https://doi.org/10.1214/aos/1032181159).
