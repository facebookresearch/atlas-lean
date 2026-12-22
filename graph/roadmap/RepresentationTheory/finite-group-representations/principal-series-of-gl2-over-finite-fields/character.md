# Character of the representation induced from two diagonal characters

Let $F=\mathbb{F}_q$ be a finite field of odd order and $G=\mathrm{GL}_2(F)$. For multiplicative characters $\alpha,\beta\colon F^\times\to\mathbb{C}^\times$, let $V_{\alpha,\beta}$ be the representation induced from the character of the upper triangular subgroup that sends a matrix with diagonal entries $a,d$ (in that order) to $\alpha(a)\beta(d)$. The character of $V_{\alpha,\beta}$ takes the following values, with $x,y\in F^\times$:

| Conjugacy type of $g$ | Character value at $g$ |
| --- | --- |
| Scalar $xI$ | $(q+1)\alpha(x)\beta(x)$ |
| A single Jordan block with eigenvalue $x$ | $\alpha(x)\beta(x)$ |
| Two distinct eigenvalues $x,y$ in $F$ | $\alpha(x)\beta(y)+\alpha(y)\beta(x)$ |
| Irreducible characteristic polynomial over $F$ | $0$ |

## Depends on

- [The representation of finite GL₂ induced from two diagonal characters](borel-induced-representation.md).
- [Conjugacy classes of GL₂ over a finite field of odd order](conjugacy-classes.md).
- [Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block.md).
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md).
- [Character of a representation](../characters-of-representations/representation-character.md).

## Proof depends on

- [Character of an induced representation](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/character-of-an-induced-representation.md).

## Sources

- P. Etingof et al., *Introduction to representation theory*, §5.25.3, proof of Theorem 5.25.2, pp. 139–140; §5.25.1, pp. 136–137.
- E. Kowalski, [*Representation theory*](https://people.math.ethz.ch/~kowalski/representation-theory.pdf), version of 17 February 2017, §4.6.4, (4.47) and Table 4.4, pp. 175–176 (the induced character, without assuming the two characters are distinct); Remark 4.6.12(2), p. 181, extends the calculation to arbitrary finite fields.
