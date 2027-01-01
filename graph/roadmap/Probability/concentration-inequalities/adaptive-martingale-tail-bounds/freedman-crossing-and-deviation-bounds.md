# Freedman's inequality on a filtered probability space

Let $n\ge 0$ be an integer and let $\mathcal F_0\subseteq\cdots\subseteq
\mathcal F_n$ be a filtration on a probability space. Fix a constant
$b>0$. For $1\le i\le n$, let $D_i$ be a square-integrable real random
variable measurable for $\mathcal F_i$, with
$\mathbb E[D_i\mid\mathcal F_{i-1}]=0$ and $D_i\le b$ almost surely.
The laws may be arbitrary. As in the
[exponential supermartingale](freedman-exponential-supermartingale.md),
write

$$
X_k=\sum_{i=1}^k D_i,\qquad
W_k=\sum_{i=1}^k\mathbb E[D_i^2\mid\mathcal F_{i-1}]
\qquad (0\le k\le n).
$$

In particular $X_0=W_0=0$. Let $v\ge 0$ be deterministic.

1. For every $\varepsilon\ge 0$ with $\varepsilon+v>0$,

    $$
    \Pr\!\left(\exists\,0\le k\le n:\ X_k\ge\varepsilon
      \text{ and } W_k\le v\right)
    \le \exp\!\left(-\frac{\varepsilon^2}{2(v+b\varepsilon/3)}\right).
    $$

2. If $W_n\le v$ almost surely, then for each $0<\delta<1$ with probability
   at least $1-\delta$ we have, simultaneously for all $0\le k\le n$,

    $$
    X_k\le\sqrt{2v\log(1/\delta)}+\frac{2b}{3}\log(1/\delta).
    $$

Here $\log$ denotes the natural logarithm. The first event includes
time zero, so it has probability one when $\varepsilon=0$ and $v>0$.
For $n=0$ both conclusions use only the empty sums.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Square integrability and the squared norm](../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/square-integrability-and-the-squared-norm.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Predictable quadratic variation](../../martingales/doob-s-maximal-inequalities/predictable-quadratic-variation.md)
- [Partial sums and variance process in Freedman's exponential supermartingale](freedman-exponential-supermartingale.md)

## Proof depends on

- [The exponential supermartingale for Freedman's inequality](freedman-exponential-supermartingale.md)
- [Ville's maximal inequality on a finite horizon](../../hypothesis-testing/sequential-tests-and-quickest-change-detection/anytime-valid-confidence-sequences/ville-maximal-ineq-finite.md)
- [Bennett's inequality and its Bernstein relaxation](bennett-inequality.md) for the scalar bound on the exponent and its inversion

## Expansion

The crossing estimate needs a choice of exponential parameter for
positive $v$ and a separate choice at $v=0$. The simultaneous bound
uses the terminal variance assumption to control every earlier time.

## Related topics

- [Freedman's maximal inequality for adaptive supermartingales](freedman-maximal-inequality.md) treats discrete step kernels and predictable upper bounds on the conditional second moments.

## Sources

- D. A. Freedman, "On tail probabilities for martingales", *The Annals of Probability* 3(1) (1975), 100–118, Result (1.6) (not read; unverified), for the inequality.
- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", arXiv:2012.08507v2, <https://arxiv.org/abs/2012.08507v2>, Appendix B.1, Lemma B.1 (not read; unverified), for the form of item 2.

The proof is derived here.
