# Total variation transfer of a stationary Markov chain CLT

Let $P$ be a Markov transition kernel on a measurable space $(\mathcal X,\mathcal A)$ with stationary probability measure $\pi$. Let $h:\mathcal X\to\mathbb R$ be measurable with $\int |h|\,d\pi<\infty$, and put $f=h-\int h\,d\pi$. Suppose that when the chain $(X_i)_{i\ge 0}$ starts with $X_0$ of law $\pi$, the normalized sums $n^{-1/2}\sum_{i=1}^n f(X_i)$ converge in distribution to $N(0,v)$ for some finite $v\ge 0$, with $N(0,0)$ the point mass at zero.

**Lemma.** For every $x\in\mathcal X$ such that $\|P^m(x,\cdot)-\pi\|_{\mathrm{TV}}\to 0$ as the positive integer $m$ tends to infinity, the same normalized sums for the chain with $X_0=x$ converge to the same law $N(0,v)$. In particular this conclusion holds for $\pi$-almost every starting point if the transition laws converge in total variation for $\pi$-almost every starting point. Here total variation is the supremum of the absolute difference of the two measures over measurable events.

## Proof sketch

Fix such an $x$ and a number $\epsilon>0$. Choose an integer $m\ge 1$ with $\|P^m(x,\cdot)-\pi\|_{\mathrm{TV}}\le\epsilon$. For integers $n\ge m$, compare the laws of $n^{-1/2}\sum_{i=m}^n f(X_i)$ under the two starts. Both are obtained by applying the same kernel from the time-$m$ state to the normalized tail sum, so their total variation distance is at most $\epsilon$. This is the law comparison also obtained by coupling at time $m$ and using a common continuation on agreement. Under either start, the omitted finite sum divided by $\sqrt n$ tends to zero almost surely. Consequently for any bounded Lipschitz function $b:\mathbb R\to\mathbb R$, the upper limit of the absolute difference between its expectations on the two full normalized sums is at most $2\epsilon\sup_{t\in\mathbb R}|b(t)|$. Let $\epsilon$ decrease to zero and use the stationary limit and the bounded Lipschitz characterization of weak convergence on $\mathbb R$.

## Depends on

- [Total variation distance between finite measures](../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md).
- [Convergence in distribution through bounded continuous functions](../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md).

## Proof depends on

- [Total variation distance between finite measures](../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md), through contraction under a Markov kernel and the bound on bounded tests.
- [Convergence in distribution through bounded continuous functions](../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md), using the equivalent bounded Lipschitz test criterion on the real line.

## Sources

- G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and MCMC algorithms*, Probability Surveys 1 (2004), 20–71, <https://arxiv.org/pdf/math/0404033v4>: §5.2, Proposition 29 and proof, pp. 54–55 (coupling from a start with total variation convergence); §3.1, Proposition 3(a)–(b), proof on p. 29 (bounded-test bounds).
