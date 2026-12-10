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
- [Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/jordan-normal-form/jordan-block.md).
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md).

## Proof depends on

- [Jordan normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md), for matrices whose characteristic polynomial splits over the ground field.

- [Class size times centralizer order](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class-card-mul-centralizer-card.md).
- [Order of the general linear group over a finite field](../../../GroupTheory/linear-groups/card-general-linear-group-finite-field.md).

## Sources

- P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/reprbook.pdf), §5.25.1, conjugacy-class table and discussion of elliptic matrices, pp. 136–137.
