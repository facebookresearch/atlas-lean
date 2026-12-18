# Vanishing of derived limits for ML-zero systems

Let $\mathcal{A}$ and $\mathcal{A}_0$ be abelian categories with enough injectives, with inverse limits indexed by $\mathbb{N}$ existing in $\mathcal{A}_0$, and let $F: \mathcal{A} \to \mathcal{A}_0$ be an additive left exact [functor](../../../../CategoryTheory/categories-and-functors/functor.md). Write $\varprojlim_n F$ for the functor sending an inverse system $(A_n, d_n)$ in $\mathcal{A}$ to $\varprojlim_n F(A_n)$. In the category of inverse systems in $\mathcal{A}$ indexed by the natural numbers, let $(A_n, d_n)_{n \in \mathbb{N}}$ be ML-zero, meaning that for each $n$ there is $m \ge 1$ such that the transition map $A_{n+m} \to A_n$ is zero. Then the right derived functors $R^p(\varprojlim_n F)$ of $\varprojlim_n F$ vanish on it:

$$
R^p(\varprojlim_n F)(A_n, d_n) = 0
$$

for every $p \ge 0$.

## Expansion

- Prove that for left exact additive functors $F: \mathcal{A} \to \mathcal{A}_0$ and $F_0: \mathcal{A}_0 \to \mathcal{A}_{00}$ between abelian categories with $\mathcal{A}$ and $\mathcal{A}_0$ having sufficiently many injectives, if $F$ sends injective objects to $F_0$-acyclic objects, then for every object $A$ of $\mathcal{A}$ there is a cohomological spectral sequence $E_2^{pq} = R^pF_0(R^qF(A)) \Rightarrow R^{p+q}(F_0 \circ F)(A)$ (used without proof in Neukirch, Schmidt and Wingberg, 2020, Chapter II, §6, Theorem (2.6.6), p. 132, citing A. Grothendieck, *Sur quelques points d'algèbre homologique*, Tôhoku Math. J. 9 (1957), 119–221, and H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton, 1956).

## Depends on

- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)

## Proof depends on

None.

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, Cohomology of Number Fields, 2nd ed., electronic edition, version 2.3 (May 2020), [https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/): Chapter II, §7, Proposition (2.7.3).
- Version read for the located steps: NSW2.3.pdf, electronic edition version 2.3 (May 2020) from the authors' page, 840 pages, SHA-256 abbb7cdefc9ecb3350286c3cba36fe36a90c103257ff8f64173e09a50afdcb91.
