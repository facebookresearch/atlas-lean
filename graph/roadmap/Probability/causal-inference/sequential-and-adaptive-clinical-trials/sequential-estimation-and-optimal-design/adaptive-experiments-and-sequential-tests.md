# Adaptive experiments and sequential tests

Let $\Theta$ be a finite set of $k\ge 2$ hypotheses and $\mathcal E$ a nonempty finite set of experiments. For each $e\in\mathcal E$, the observation laws $P_i^e$ on a common measurable space have densities $p_i^e$ with respect to a probability measure $\mu_e$, for $i\in\Theta$. For fixed $e$ the laws are mutually absolutely continuous. For distinct $i,j$, write

$$
\ell_{ij}^e(y)=\log\frac{p_i^e(y)}{p_j^e(y)},\qquad
D_{ij}(e)=\int \ell_{ij}^e\,dP_i^e.
$$

Use natural logarithms, disregard null sets of the two laws and assume $\int (\ell_{ij}^e)^2\,dP_i^e<\infty$ for every such triple. Thus $D_{ij}(e)$ denotes the Kullback–Leibler divergence in the direction from $i$ to $j$.

The history $H_n=((U_t,Y_t))_{t=1}^n$ records experiments and observations, with $H_0$ empty and $\mathcal F_n=\sigma(H_n)$. A policy specifies distributions $q_t(\cdot\mid H_{t-1})$ on $\mathcal E$, measurable in the history and the same under every hypothesis. Under $i$, the conditional law of the next pair is

$$
\mathbb P_i(U_t=e,\ Y_t\in A\mid\mathcal F_{t-1})
=q_t(e\mid H_{t-1})P_i^e(A)
$$

for every measurable $A$ and $t\ge1$. In particular it is the **current** experiment, not the entire sequence of choices, that is given when specifying the observation law independently of the past. Write $\mathbb E_i$ for expectation under $\mathbb P_i$. The likelihood of the history under $i$ is

$$
L_i(n)=\prod_{t=1}^n q_t(U_t\mid H_{t-1})p_i^{U_t}(Y_t),\qquad L_i(0)=1,
$$

using counting measure for each choice and $\mu_{U_t}$ for its observation. A sequential test consists of the policy, a stopping time $N$ for $(\mathcal F_n)$ and a decision $d\in\Theta$ measurable at stopping: $\{N=n,d=i\}\in\mathcal F_n$ for each finite $n$ and each $i$.

## Depends on

- [Statistical experiment and dominated experiment](../../../statistical-estimation/minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/statistical-experiment.md)
- [Markov kernels](../../../kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Filtration of the first $n$ observations](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/observation-filtration.md)
- [Observable stopping decisions](../../../stochastic-processes/stopping-times/observable-stopping-decisions.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

None.

## Sources

- S. Nitinawarat, G. Atia and V. V. Veeravalli, *Controlled Sensing for Multihypothesis Testing* (2013), §II, pp. 2–3, (1)–(2); §III, p. 3, (3), and §III.A, p. 4, definition of KL distance; §IV, p. 5, definition of a sequential test. The [arXiv:1205.0858v6 listing](https://arxiv.org/abs/1205.0858v6) records acceptance for *Transactions on Automatic Control* (listing read 2026-12-22).
