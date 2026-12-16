# Finite reduced root systems

Let $V$ be a finite-dimensional real [vector space](../../../Algebra/modules/module.md) with a positive definite inner product $(\cdot,\cdot)$. For a nonzero vector $\alpha\in V$, use the coroot and [reflection](../../../LinearAlgebra/linear-maps-and-duality/linear-reflections/reflections/reflection.md) formulas

$$
\alpha^\vee=\frac{2\alpha}{(\alpha,\alpha)},\qquad
s_\alpha(v)=v-(v,\alpha^\vee)\alpha\quad(v\in V).
$$

A **finite reduced root system** in $V$ is a finite set $\Phi\subseteq V\setminus\{0\}$ satisfying:

- $\Phi$ spans $V$.
- $s_\alpha(\Phi)=\Phi$ for every $\alpha\in\Phi$.
- $\Phi\cap\mathbb R\alpha=\{\alpha,-\alpha\}$ for every $\alpha\in\Phi$.

It is **crystallographic** when $(\beta,\alpha^\vee)\in\mathbb Z$ for all $\alpha,\beta\in\Phi$. It is **irreducible** when there is no partition $\Phi=\Phi_1\sqcup\Phi_2$ into two nonempty subsets such that $(\alpha,\beta)=0$ for every $\alpha\in\Phi_1$ and $\beta\in\Phi_2$.

## Depends on

- [Module over a semiring](../../../Algebra/modules/module.md)
- [Reflection attached to a vector and a linear form](../../../LinearAlgebra/linear-maps-and-duality/linear-reflections/reflections/reflection.md)

## Proof depends on

None.

## Sources

- G. Benkart, C. Klivans and V. Reiner, *Chip firing on Dynkin diagrams and McKay quivers*, Math. Z. 290 (2018), [doi:10.1007/s00209-017-2034-5](https://doi.org/10.1007/s00209-017-2034-5); [arXiv:1601.06849v2](https://arxiv.org/pdf/1601.06849v2), §3.1, Definition 3.1, pp. 8–9 (root systems and crystallographic condition), and §3.1, p. 9 (irreducibility).
