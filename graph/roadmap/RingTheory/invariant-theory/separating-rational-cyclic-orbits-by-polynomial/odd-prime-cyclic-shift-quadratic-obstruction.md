# An odd prime cyclic shift pair indistinguishable in degree two

**Lemma (Domokos, §4, proof of Corollary 4.2, arXiv v1, pp. 6–7).** Let $p$ be an odd prime and let $G=C_p$ be the cyclic group of order $p$, with identity $1$ and generator $g$. Let $V$ be the space of functions $G\to\mathbb Q$ with shift action $(a\cdot z)(h)=z(a^{-1}h)$. For $h\in G$, write $\delta_h$ for the function that is $1$ at $h$ and $0$ elsewhere. The vectors $v=\delta_1-\delta_g$ and $-v$ belong to distinct $G$-orbits, but every $G$-invariant polynomial on $V$ with rational coefficients and total degree at most two takes the same value at both.

## Depends on

- [Cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Cyclic Permutation](../../../RepresentationTheory/representations-of-groups/permutation-and-regular-representations/cyclic-permutation.md), for the shift on function coordinates.
- [Invariant polynomial of a matrix group](../finiteness-of-rings-of-invariants/is-invariant.md), for the invariance condition, here over $\mathbb Q$.

## Proof depends on

- [Orbit sums form a basis of the invariant subspace](../../../GroupTheory/characters-of-finite-groups/permutation-characters/orbits-and-double-transitivity/orbit-sums-basis-of-the-invariants.md), applied to the permutation action on monomials of each degree.

Write $x_h(z)=z(h)$. The linear orbit sum $\sum_{h\in G}x_h$ vanishes at both points. The quadratic orbit sums of $x_1^2$ and $x_1x_g$ take values $2$ and $-1$, respectively, at both points. All other quadratic orbit sums vanish there. Along with the constants, these orbit sums span the invariants of total degree at most two. In contrast, the cubic orbit sum $\sum_{h\in G}x_h^2x_{hg}$ takes value $-1$ at $v$ and $1$ at $-v$, so the two vectors are in different orbits.

## Sources

- Mátyás Domokos, [*Separating polynomial invariants over non-closed fields of finite abelian groups*](https://doi.org/10.1016/j.acha.2026.101877), *Applied and Computational Harmonic Analysis* **84** (2026), article 101877. Exact locator in [arXiv:2506.22889v1](https://arxiv.org/pdf/2506.22889v1): §4, proof of Corollary 4.2, pp. 6–7, the odd-prime lower bound.
