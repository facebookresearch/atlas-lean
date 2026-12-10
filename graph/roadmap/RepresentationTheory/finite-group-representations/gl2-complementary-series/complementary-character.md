# Values of the complementary-series virtual character

Let $G=\mathrm{GL}_2(F)$ for $F=\mathbb F_q$ of odd order. Take a complex multiplicative character $\nu$ of $E^\times$, where $E=\mathbb F_{q^2}$, and put $\alpha=\nu|_{F^\times}$. Let $\chi_\nu$ be the character of the complementary-series virtual class $X_\nu$. The four values below describe it on all conjugacy classes; $x,y$ denote elements of $F^\times$.

| Type of $g$ | $\chi_\nu(g)$ |
| --- | --- |
| Scalar $xI$ | $(q-1)\alpha(x)$ |
| One Jordan block of size two with eigenvalue $x$ | $-\alpha(x)$ |
| Distinct eigenvalues $x,y$ in $F$ | $0$ |
| Irreducible characteristic polynomial, with roots $z,z^q\in E$ | $-\nu(z)-\nu(z^q)$ |

## Depends on

- [The virtual representation for the complementary series](complementary-virtual-class.md)
- [The quadratic torus in finite GL₂ of odd characteristic](quadratic-torus.md)
- [Character of a representation](../characters-of-representations/representation-character.md)
- [Conjugacy class](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class.md)
- [Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/jordan-normal-form/jordan-block.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [Character induced from the quadratic torus](torus-induced-character.md)
- [The tensor-product character in the complementary-series construction](tensor-character.md)

## Expansion

Attach [Character of the representation induced from two diagonal characters](https://github.com/facebookresearch/atlas-lean/blob/b32e91070bcf913133e8202f087ce2a414dd9e9f/graph/roadmap/RepresentationTheory/finite-group-representations/principal-series-of-gl2-over-finite-fields/character.md) and [Conjugacy classes of GL₂ over a finite field of odd order](https://github.com/facebookresearch/atlas-lean/blob/b32e91070bcf913133e8202f087ce2a414dd9e9f/graph/roadmap/RepresentationTheory/finite-group-representations/principal-series-of-gl2-over-finite-fields/conjugacy-classes.md).

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), authors’ copy, §5.25.4, pp. 142–143, four character values on p. 143 before the restriction on $\nu$; §5.25.1, pp. 136–137, for the conjugacy types.
