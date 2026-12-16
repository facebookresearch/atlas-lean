# Fundamental weights

**Definition (Geck, §2, first paragraph after Remark 2.1, p. 3).** Let $\Phi$ be a finite, reduced, irreducible crystallographic root system with inner product $(\cdot,\cdot)$ and simple coroots $\{\alpha_i^\vee : i\in I\}$. Its fundamental weights $\{\omega_i : i\in I\}$ form the basis of the root span dual to the simple-coroot basis: $(\omega_i,\alpha_j^\vee)$ is $1$ if $i=j$ and $0$ otherwise. Thus, for an integer combination $\lambda=\sum_{i\in I}m_i\omega_i$, the coordinate $m_i$ is $(\lambda,\alpha_i^\vee)$.

Irreducibility is not needed. Let $\Phi$ be a [finite reduced](root-system.md) crystallographic root system in a real [vector space](../../../Algebra/modules/module.md) $V$ with positive definite inner product $(\cdot,\cdot)$, and choose ordered [simple roots](simple-roots.md) $(\alpha_1,\ldots,\alpha_\ell)$. The **fundamental weights** $(\omega_1,\ldots,\omega_\ell)$ are the basis of $V$ dual to the basis of simple [coroots](dual-root-system.md) $(\alpha_1^\vee,\ldots,\alpha_\ell^\vee)$:

$$
(\omega_i,\alpha_j^\vee)=\delta_{ij}
\qquad(1\leq i,j\leq\ell),
$$

where $\delta_{ij}=1$ if $i=j$ and $\delta_{ij}=0$ otherwise. The simple coroots are a basis because each is a positive multiple of its simple root.

## Depends on

- [The simple coroots form a basis](simple-coroot-basis.md)
- [Finite reduced root systems](root-system.md)
- [Dual root systems](dual-root-system.md)
- [Simple roots and positive roots](simple-roots.md)
- [Module over a semiring](../../../Algebra/modules/module.md)

## Proof depends on

None.

## Sources

- M. Geck, [*Minuscule Weights and Chevalley Groups*](https://arxiv.org/pdf/1603.07179v4), §2, first paragraph after Remark 2.1, p. 3 (dual basis).
- G. Benkart, C. Klivans and V. Reiner, [*Chip Firing on Dynkin Diagrams and McKay Quivers*](https://arxiv.org/pdf/1601.06849v2), §4, bullet on firing, p. 12 (coordinate formula).
- G. Benkart, C. Klivans and V. Reiner, *Chip firing on Dynkin diagrams and McKay quivers*, Math. Z. 290 (2018), [doi:10.1007/s00209-017-2034-5](https://doi.org/10.1007/s00209-017-2034-5); [arXiv:1601.06849v2](https://arxiv.org/pdf/1601.06849v2), §3.2, p. 9, (3.2) and the preceding paragraph (simple coroots and their dual basis).
