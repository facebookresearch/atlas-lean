# Stability of approximate projection-valued measurements

There is a universal constant $C>0$ with the following property. Let $(M,\tau)$ be a [tracial von Neumann algebra](tracial-von-neumann-algebras.md), and use the trace-norm $\|x\|_2=\sqrt{\tau(x^*x)}$. A projection in $M$ is an element $p$ satisfying $p=p^*=p^2$.

Let $m$ be a positive integer and let $0\leq\varepsilon\leq1$. Suppose $p_1,\ldots,p_m$ are projections in $M$ satisfying

$$
\left\|1-\sum_{j=1}^{m}p_j\right\|_2\leq\varepsilon.
$$

Then there exist projections $q_1,\ldots,q_m$ in $M$ such that

$$
\sum_{j=1}^{m}q_j=1
\qquad\text{and}\qquad
\sum_{j=1}^{m}\|p_j-q_j\|_2^2\leq C\varepsilon.
$$

The error range includes both $\varepsilon=0$ and $\varepsilon=1$; the projection family is required to have positive length.

## Depends on

- [Tracial von Neumann algebras](tracial-von-neumann-algebras.md)

## Expansion

- Define a normal [state](../../states-and-measurements-on-operator-algebras/algebraic-states-and-state-dependent-norm.md) on a von Neumann algebra (de la Salle 2022, Section 1).
- Prove that if $M$ is a von Neumann algebra with a normal state $\phi$ and $a_1,\ldots,a_m\in M$ are positive operators with $\sum_{j=1}^m a_j=1$ and $\phi(\sum_{j=1}^m a_j^2)>1-\varepsilon'$, then there are projections $q_1,\ldots,q_m\in M$ with $\sum_{j=1}^m q_j=1$ and $\phi(\sum_{j=1}^m|a_j-q_j|^2)<9\varepsilon'$ (de la Salle 2022, Theorem 1.2).

## Sources

- L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, "Gap-preserving reductions and RE-completeness of independent set games", in *2025 IEEE 66th Annual Symposium on Foundations of Computer Science (FOCS 2025)*, IEEE, 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056; full version arXiv:2505.05253v2, <https://arxiv.org/abs/2505.05253v2>: Section 1, Theorem C; Section 4 (Theorem 4.1 and the proof of Theorem C from it).
- M. de la Salle, *Orthogonalization of positive operator valued measures*, Comptes Rendus. Mathématique 360 (2022), 549–560.
