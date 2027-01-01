# Sample size and loss bounds for adaptive tests

Consider [adaptive experiments](adaptive-experiments-and-sequential-tests.md) with pairwise separation: $\max_e D_{ij}(e)>0$ for each $i\ne j$. For every $i$ the [max–min information rate](max-min-experiment-selection.md) $I_i$ is positive and the maximum is attained.

Let a sequential test stop at $N$, finite almost surely under every hypothesis, and decide $d\in\Theta$. Put $\alpha_i=\mathbb P_i(d\ne i)$. For $0<\delta<1/2$, if $\max_i\alpha_i\le\delta$, then for every $i$,

$$
I_i\,\mathbb E_i N\ \ge\ \operatorname{kl}(1-\delta,\delta)
=(1-2\delta)\log\frac{1-\delta}{\delta},
$$

where $\operatorname{kl}$ is binary relative entropy in nats. Infinite expected sample sizes are allowed. More precisely, if $\mathbb E_i N<\infty$, the counts $T_e(N)$ of uses of experiment $e$ through time $N$ satisfy

$$
\operatorname{kl}(1-\delta,\delta)
\le \min_{j\ne i}\sum_{e\in\mathcal E}\mathbb E_i[T_e(N)]D_{ij}(e)
\le I_i\,\mathbb E_i N.
$$

Fix a probability vector $\pi$ on $\Theta$ with $\pi_i>0$ for every $i$, a cost $c>0$ per sample and losses $W(i,i)=0$, $0<m\le W(i,j)\le M<\infty$ for $i\ne j$. The prior-averaged cost of the test satisfies

$$
B_c=\sum_i\pi_i\big(c\,\mathbb E_i N+\mathbb E_i W(i,d)\big)
\ \ge\ \sum_i\pi_i\big(c\,\mathbb E_i N+m\alpha_i\big).
$$

For a family of tests indexed by $c\downarrow0$, write $b_c=\log(1/c)$. If $B_c=O(cb_c)$, then $\max_i\alpha_i=O(cb_c)$. Whenever $\max_i\alpha_i=O(cb_c)$, each $i$ satisfies

$$
\liminf_{c\downarrow0}\frac{\mathbb E_i N}{b_c}\ge\frac1{I_i}.
$$

Without any error restriction on the family,

$$
\liminf_{c\downarrow0}\frac{B_c}{cb_c}\ge\sum_i\frac{\pi_i}{I_i}.
$$

## Depends on

- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Max–min information and experiment selection](max-min-experiment-selection.md)
- [Binary relative entropy](../../../../InformationTheory/information-inequalities/binary-relative-entropy/binary-relative-entropy.md)
- [Decision rules and risk](../../../statistical-estimation/minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/randomized-decision-rule-and-risk.md)

## Proof depends on

- [The max–min rate bounds the information of experiment counts](max-min-rate-bounds-the-information-of-experiment-counts.md): $I_i$ is positive and attained, and bounds the information of the expected counts.
- [Information bound for an event at the stopping time of an adaptive experiment](information-bound-for-a-decision-event-in-adaptive-experiments.md): applied to the decision event $\{d=i\}$.
- [Binary divergence across an error threshold](../../../../InformationTheory/information-inequalities/binary-relative-entropy/binary-relative-entropy-le-of-separated.md): $\operatorname{kl}(\delta,1-\delta)\le\operatorname{kl}(p,q)$ for $p\le\delta$ and $q\ge1-\delta$.
- [Formula for finite binary relative entropy](../../../../InformationTheory/information-inequalities/binary-relative-entropy/binary-relative-entropy-eq-of-real.md): $\operatorname{kl}(1-\delta,\delta)=(1-2\delta)\log\frac{1-\delta}{\delta}$.
- [Prior-averaged cost from error-dependent sample size bounds](prior-averaged-cost-from-error-dependent-sample-size-bounds.md): the asymptotic statements.
- $\operatorname{kl}(p,q)=\operatorname{kl}(1-p,1-q)$ (plain text).

## Expansion

- Formalize the sample size and loss bounds for adaptive tests.

## Sources

- S. Nitinawarat, G. Atia and V. V. Veeravalli, *Controlled Sensing for Multihypothesis Testing* (2013), §IV, pp. 5–6, definition of a sequential test and (15)–(16); Appendix B.1–2, pp. 11–12, definition of $d_i^*$ and (62), for the testing, prior and information conventions. The [arXiv:1205.0858v6 listing](https://arxiv.org/abs/1205.0858v6) records acceptance for *Transactions on Automatic Control* (listing read 2026-12-22).
- E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in Multi-Armed Bandit Models* (2016), §2, p. 7, Lemma 1 (binary relative entropy convention). The [arXiv:1407.4443v2 listing](https://arxiv.org/abs/1407.4443v2) records publication in *Journal of Machine Learning Research* (listing read 2026-12-22). The sample size and loss bounds above are derived here.
