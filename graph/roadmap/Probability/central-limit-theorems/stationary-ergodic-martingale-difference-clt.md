# Central limit theorem for stationary ergodic martingale differences

Let $(D_i)_{i\ge 1}$ be a real-valued sequence on a probability space whose law is invariant and ergodic under the left shift. Ergodicity means that events invariant under the shift, up to null sets, have probability zero or one. Assume $\mathbb E[D_1^2]<\infty$ and that for every integer $i\ge 1$,

$$
\mathbb E[D_i\mid\sigma(D_1,\ldots,D_{i-1})]=0,
$$

where the conditioning $\sigma$-algebra is trivial if $i=1$.

**Theorem.** As $n\to\infty$, $n^{-1/2}\sum_{i=1}^n D_i$ converges in distribution to $N(0,v)$, where $v=\mathbb E[D_1^2]$. If $v=0$, every summand is zero almost surely and the limiting law is the point mass at zero.

## Proof sketch

For $v>0$, use the stationary two-sided extension indexed by the integers. With $\mathcal F_i=\sigma(D_j:j\le i)$, the differences remain conditionally centered: condition first on finite past blocks and then use convergence of conditional expectations to the full past. The conditional variances $\mathbb E[D_i^2\mid\mathcal F_{i-1}]$ form a stationary ergodic sequence of mean $v$, so their average converges almost surely to $v$ by the ergodic theorem. For each $\eta>0$, the conditional Lindeberg sum for the scaled differences $D_i/\sqrt n$ is nonnegative and has expectation $\mathbb E[D_1^2\mathbf 1_{\{|D_1|>\eta\sqrt n\}}]$, which tends to zero. Thus that sum converges to zero in probability, giving the martingale CLT with limiting variance $v$.

## Depends on

- [Convergence in distribution through bounded continuous functions](../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md).

## Proof depends on

- [Martingale CLT under the conditional-variance normalization](martingale-clt-under-the-conditional-variance-no/README.md), with the normalized sum of conditional variances tending to a positive constant.
- The stationary two-sided extension and the ergodic theorem for integrable functions of a stationary ergodic sequence.
- Convergence of conditional expectations along increasing $\sigma$-algebras.

## Sources

- G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and MCMC algorithms*, Probability Surveys 1 (2004), 20–71, <https://arxiv.org/pdf/math/0404033v4>: §5.3, Theorem 31, p. 56 (stationary ergodic martingale CLT attributed to Billingsley and Ibragimov).
