# Freedman's inequality on a filtered probability space

Let $\mathcal F_0 \subseteq \mathcal F_1 \subseteq \dots \subseteq \mathcal F_n$ be a filtration on a probability space, and let $D_1, \dots, D_n$ be square integrable real random variables such that $D_i$ is $\mathcal F_i$-measurable. Suppose that $\mathbb E[D_i \mid \mathcal F_{i-1}] = 0$ and that $D_i \le b$ almost surely, with a constant $b > 0$. For $0 \le k \le n$ let

$$
X_k = \sum_{i=1}^k D_i , \qquad W_k = \sum_{i=1}^k \mathbb E[D_i^2 \mid \mathcal F_{i-1}] .
$$

1. For all $\varepsilon \ge 0$ and $v \ge 0$ that are not both $0$,

    $$
    \Pr\bigl[ \exists\, k \le n \colon X_k \ge \varepsilon \text{ and } W_k \le v \bigr] \le \exp\Bigl( - \frac{\varepsilon^2}{2 (v + b \varepsilon / 3)} \Bigr) .
    $$

2. If $W_n \le v$ almost surely and $0 < \delta < 1$, then with probability at least $1 - \delta$

    $$
    X_k \le \sqrt{2 v \log(1/\delta)} + \frac{2b}{3} \log(1/\delta) \qquad \text{for all } k \le n .
    $$

The random variables may have arbitrary laws; the [maximal inequality for discrete adaptive processes](freedman-maximal-inequality.md) is the case of discrete steps, for supermartingales.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Bennett's one-step moment generating function bound](bennett-one-step-mgf-bound.md)
- [Ville's maximal inequality](../../hypothesis-testing/sequential-tests-and-quickest-change-detection/anytime-valid-confidence-sequences/ville/ville-maximal-ineq.md)
- [Bennett's inequality and its Bernstein relaxation](bennett-inequality.md), for the passage from item 1 to item 2

## Expansion

A good expansion proves that $\exp(s X_k - b^{-2} (e^{sb} - 1 - sb)\, W_k)$ is a supermartingale for $s \ge 0$, and applies Ville's inequality with a good choice of $s$.

## Related topics

- [Freedman's maximal inequality for adaptive supermartingales](freedman-maximal-inequality.md)

## Sources

- D. A. Freedman, "On tail probabilities for martingales", *The Annals of Probability* 3(1) (1975), 100–118, Result (1.6) (not read; unverified), for the inequality.
- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", arXiv:2012.08507v2, <https://arxiv.org/abs/2012.08507v2>, Appendix B.1, Lemma B.1 (not read; unverified), for the form of item 2.

The proof is derived here.
