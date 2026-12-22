# Conjugacy classes of GL₂ over a finite field of odd order

Let $F=\mathbb{F}_q$ be a finite field of odd order and $G=\mathrm{GL}_2(F)$. Fix a nonsquare $\varepsilon\in F^\times$. The conjugacy classes of $G$ are as follows. The size column counts matrices in a single class.

| Type | Representative and parameters | Size | Number of classes |
| --- | --- | ---: | ---: |
| Scalar | $xI$, with $x\in F^\times$ | $1$ | $q-1$ |
| Parabolic | A single Jordan block of size two with eigenvalue $x\in F^\times$ | $q^2-1$ | $q-1$ |
| Hyperbolic | $\operatorname{diag}(x,y)$, with $x,y\in F^\times$ distinct, taken up to interchange | $q^2+q$ | $(q-1)(q-2)/2$ |
| Elliptic | $\left(\begin{smallmatrix}u&\varepsilon v\\v&u\end{smallmatrix}\right)$, with $u\in F$ and $v\in F^\times$ taken up to sign | $q^2-q$ | $q(q-1)/2$ |

## Depends on

- [Conjugacy class](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class.md).
- [Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block.md).
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md).

## Proof depends on

- [Jordan normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md), for matrices whose characteristic polynomial splits over the ground field.

- [Class size times centralizer order](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class-card-mul-centralizer-card.md).
- [Order of the general linear group over a finite field](../../../GroupTheory/linear-groups/card-general-linear-group-finite-field.md).

## Sources

- P. Etingof et al., *Introduction to representation theory*, §5.25.1, pp. 136–137.
- A. Prasad, [*Representations of $\mathrm{GL}_2(\mathbb F_q)$ and $\mathrm{SL}_2(\mathbb F_q)$, and some remarks about $\mathrm{GL}_n(\mathbb F_q)$*](https://arxiv.org/pdf/0712.4051v1), §2.1, pp. 7–8, Table 1 (the four types, sizes and counts; the elliptic representative there is a companion matrix).
- E. Kowalski, [*Representation theory*](https://people.math.ethz.ch/~kowalski/representation-theory.pdf), version of 17 February 2017, §4.6.4, (4.44) and Remark 4.6.8(1), p. 174; Remark 4.6.12(2), p. 181, applies here to fields of odd order. Formula (4.44) uses the opposite basis order and the same sign identification.
