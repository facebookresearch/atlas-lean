# Stability of approximate projection-valued measurements

There is a universal constant $C>0$ with the following property. Let $(M,\tau)$ be a tracial von Neumann algebra, and use the trace-norm $\|x\|_2=\sqrt{\tau(x^*x)}$. A projection in $M$ is an element $p$ satisfying $p=p^*=p^2$.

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

The error range includes both $\varepsilon=0$ and $\varepsilon=1$; the projection family is required to have positive length. The constant $C$ does not depend on $(M,\tau)$, $m$, $\varepsilon$ or the projections.

## Depends on

- [Tracial von Neumann algebras](tracial-von-neumann-algebras.md)
- [Projection-valued measures on a Hilbert space](../../../../Analysis/operator-theory/spectral-theory/projection-valued-measures.md)

## Proof depends on

- The source's general stability theorem (Theorem 4.1) and its proof, from which the source derives Theorem C.

## Expansion

1. Give the source's general stability theorem (Theorem 4.1) its own page, together with the orthogonalization theorem of de la Salle (Comptes Rendus Mathématique 360 (2022), Theorem 1.2) to which the source reduces its proof, and link them here.

## Sources

- L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, "Gap-preserving reductions and RE-completeness of independent set games", in *2025 IEEE 66th Annual Symposium on Foundations of Computer Science (FOCS 2025)*, IEEE, 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056; full version arXiv:2505.05253v2, <https://arxiv.org/abs/2505.05253v2>: Section 1, Theorem C; Section 4 (Theorem 4.1 and the proof of Theorem C from it); Section 5, proof of Lemma 5.1, where Theorem C is applied with a universal constant.
