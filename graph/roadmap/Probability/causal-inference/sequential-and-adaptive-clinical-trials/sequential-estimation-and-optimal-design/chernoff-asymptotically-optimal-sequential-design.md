# Chernoff's asymptotically optimal sequential design of experiments

When an experimenter can choose among several experiments at each stage, selecting the one that best separates the currently most likely hypothesis from its rivals yields asymptotically Bayes-optimal sequential tests as the sampling cost vanishes.

**Theorem (Chernoff).** Let $\Theta = \{\theta_1, \dots, \theta_k\}$, $k \ge 2$, carry a prior $\pi$ with $\pi(\theta) > 0$ for all $\theta$, and let $\mathcal{E} = \{e_1, \dots, e_r\}$ be a finite set of experiments. At stage $n$ the experimenter chooses $e_n \in \mathcal{E}$ based on past choices and observations, and given the past and $e_n = e$ the observation $Y_n$ has density $p_e(\cdot \mid \theta)$ under $\theta$. After stopping at a stopping time $N$ a terminal decision $d \in \Theta$ is made with loss $L(\theta, d)$, where $L(\theta, \theta) = 0$ and $0 < \underline{L} \le L(\theta, d) \le \bar L < \infty$ for $d \ne \theta$; sampling costs $c > 0$ per observation. Write $I(\theta, \vartheta; e) = \int p_e(y \mid \theta)\log\frac{p_e(y \mid \theta)}{p_e(y \mid \vartheta)}\, dy$, assume $\mathbb{E}_\theta[(\log(p_e(Y \mid \theta)/p_e(Y \mid \vartheta)))^2] < \infty$ for all $e$, $\theta$, $\vartheta$, and that $\max_e I(\theta, \vartheta; e) > 0$ for all $\theta \ne \vartheta$. Let

$$
I(\theta) = \max_{\lambda \in \Delta(\mathcal{E})}\ \min_{\vartheta \ne \theta} \sum_{e} \lambda_e I(\theta, \vartheta; e) > 0 .
$$

Chernoff's procedure, which at each stage computes the maximum likelihood estimate $\hat\theta$, performs an experiment drawn from a maximizing randomization $\lambda(\hat\theta)$, stops when the log-likelihood ratio of $\hat\theta$ against every rival exceeds $-\log c$, and then decides $\hat\theta$, satisfies as $c \to 0$

$$
\mathbb{E}_\theta N = \frac{-\log c}{I(\theta)}(1 + o(1)), \qquad \text{Bayes risk} = \bigl(1 + o(1)\bigr)\, c\,(-\log c) \sum_\theta \frac{\pi(\theta)}{I(\theta)},
$$

and no sequential procedure has Bayes risk smaller by more than a factor $1 + o(1)$.

## Depends on

- [Wald–Wolfowitz theorem: optimality of the SPRT](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-wald-wolfowitz.md)
- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Max–min information and experiment selection](max-min-experiment-selection.md)

## Proof depends on

- [Wald–Wolfowitz theorem: optimality of the SPRT](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-wald-wolfowitz.md)
- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Max–min information and experiment selection](max-min-experiment-selection.md)
- [Stopped likelihood ratios and Wald's identity for adaptive experiments](stopped-adaptive-likelihood-ratios.md)
- [Sample size and loss bounds for adaptive tests](adaptive-test-sample-size-lower-bound.md)
- [Stabilization of maximum likelihood under max–min sampling](max-min-likelihood-stabilization.md)
- [Crossing a strict likelihood boundary under max–min sampling](max-min-boundary-crossing.md)

## Sources

- S. Nitinawarat, G. Atia and V. V. Veeravalli, *Controlled Sensing for Multihypothesis Testing* (2013), §§II–III, pp. 2–3, (1)–(3), §IV.A–B, pp. 5–6, (13)–(14) and Theorem 3, and Appendix B.2, p. 12, (62). The [arXiv:1205.0858v6 listing](https://arxiv.org/abs/1205.0858v6) records acceptance for *Transactions on Automatic Control* (listing read 2026-12-22). This supplies the model and max–min rule; Theorem 3 analyzes a modified test with occasional uniform sampling, and (14) uses a non-strict boundary.

- H. Chernoff, "Sequential design of experiments", *The Annals of Mathematical Statistics*, 1959, Theorems 1 and 2, <https://doi.org/10.1214/aoms/1177706205>.
