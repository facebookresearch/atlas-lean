# Vanishing of derived limits for ML-zero systems

Let $\mathcal{A}$ and $\mathcal{A}_0$ be abelian categories with enough injectives, with inverse limits indexed by $\mathbb{N}$ existing in $\mathcal{A}_0$, and let $F: \mathcal{A} \to \mathcal{A}_0$ be an additive left exact [functor](../../../../CategoryTheory/categories-and-functors/functor.md). Write $\varprojlim_n F$ for the functor sending an inverse system $(A_n, d_n)$ in $\mathcal{A}$ to $\varprojlim_n F(A_n)$. In the category of inverse systems in $\mathcal{A}$ indexed by the natural numbers, let $(A_n, d_n)_{n \in \mathbb{N}}$ be ML-zero, meaning that for each $n$ there is $m \ge 1$ such that the transition map $A_{n+m} \to A_n$ is zero. Then the right derived functors $R^p(\varprojlim_n F)$ of $\varprojlim_n F$ vanish on it:

$$
R^p(\varprojlim_n F)(A_n, d_n) = 0
$$

for every $p \ge 0$.

## Depends on

- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)

## Proof depends on

None.

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, Cohomology of Number Fields, 2nd ed., electronic edition, version 2.3 (May 2020), [https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/): Chapter II, §7, Proposition (2.7.3).
- Version read for the located steps: NSW2.3.pdf, electronic edition version 2.3 (May 2020) from the authors' page, 840 pages, SHA-256 abbb7cdefc9ecb3350286c3cba36fe36a90c103257ff8f64173e09a50afdcb91.
