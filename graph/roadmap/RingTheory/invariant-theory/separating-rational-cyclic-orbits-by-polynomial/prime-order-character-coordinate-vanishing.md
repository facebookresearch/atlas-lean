# Nontrivial character coordinates vanish exactly on constant rational vectors

**Lemma (Domokos, §4, proof of Theorem 4.1, arXiv v1, p. 6).** Let $p$ be prime, $G=C_p$ the cyclic group of order $p$, and $K=\mathbb Q(\zeta_p)$ for a primitive $p$th root of unity $\zeta_p$. For any nontrivial character $\chi:G\to K^\times$ and any rational vector $v:G\to\mathbb Q$, the character coordinate

$$c_\chi(v)=\sum_{h\in G}\chi(h)v(h)$$

is zero if and only if $v$ is constant on $G$.

## Depends on

- [Cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md), here for the one-dimensional representation given by $\chi$.

## Proof depends on

- [Field theory reading route](../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), §5 for the minimal polynomial of a primitive $p$th root of unity over $\mathbb Q$.

The values of $\chi$ are the $p$ distinct powers of $\zeta_p$. Write $h_j$ for the element with $\chi(h_j)=\zeta_p^j$, where $0\le j<p$. The coordinate is the value at $\zeta_p$ of the rational polynomial $\sum_{j=0}^{p-1}v(h_j)X^j$. This polynomial vanishes at $\zeta_p$ exactly when it is a rational scalar multiple of the minimal polynomial $1+X+\cdots+X^{p-1}$, including the zero multiple. That is exactly the condition that its coefficients $v(h_j)$ are all equal.

## Sources

- Mátyás Domokos, [*Separating polynomial invariants over non-closed fields of finite abelian groups*](https://doi.org/10.1016/j.acha.2026.101877), *Applied and Computational Harmonic Analysis* **84** (2026), article 101877. Exact locator in [arXiv:2506.22889v1](https://arxiv.org/pdf/2506.22889v1): §4, proof of Theorem 4.1, p. 6, the minimal-polynomial argument following (8).
