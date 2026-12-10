# The tensor-product character in the complementary-series construction

Let $F=\mathbb F_q$ have odd order and let $G=\mathrm{GL}_2(F)$. Fix a character $\alpha:F^\times\to\mathbb C^\times$. Write $V_{\alpha,1}$ for the representation induced from the character of the upper triangular subgroup given by $\alpha$ on the first diagonal entry. Let $W_1$ be the nontrivial irreducible constituent of $V_{1,1}$. The character of $W_1\otimes V_{\alpha,1}$ has the following values:

| Type of $g$ | Trace of $g$ on the tensor product |
| --- | --- |
| Scalar $xI$, $x\in F^\times$ | $q(q+1)\alpha(x)$ |
| One Jordan block of size two over $F$ | $0$ |
| Distinct eigenvalues $x,y\in F$ | $\alpha(x)+\alpha(y)$ |
| Irreducible characteristic polynomial over $F$ | $0$ |

## Depends on

- [Borel subgroup of `GL(2)`](../../../NumberTheory/not-yet-classified/induced-section/borel-subgroup.md)
- [First diagonal character of the Borel subgroup](../../../NumberTheory/not-yet-classified/induced-section/borel-diag-fst.md)
- [Coinduced (induced) representation](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-representation.md)
- [The one-dimensional representation of a character](../../../GroupTheory/group-rings/torsion-endotrivial-modules/character-rep.md)
- [Character of a representation](../characters-of-representations/representation-character.md)
- [Conjugacy class](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class.md)
- [Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/jordan-normal-form/jordan-block.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Expansion

Attach [The representation of finite GL₂ induced from two diagonal characters](https://github.com/facebookresearch/atlas-lean/blob/b32e91070bcf913133e8202f087ce2a414dd9e9f/graph/roadmap/RepresentationTheory/finite-group-representations/principal-series-of-gl2-over-finite-fields/borel-induced-representation.md), [Decomposition for two equal diagonal characters](https://github.com/facebookresearch/atlas-lean/blob/b32e91070bcf913133e8202f087ce2a414dd9e9f/graph/roadmap/RepresentationTheory/finite-group-representations/principal-series-of-gl2-over-finite-fields/equal-parameters.md) and [Character of the representation induced from two diagonal characters](https://github.com/facebookresearch/atlas-lean/blob/b32e91070bcf913133e8202f087ce2a414dd9e9f/graph/roadmap/RepresentationTheory/finite-group-representations/principal-series-of-gl2-over-finite-fields/character.md).

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), §5.25.4, p. 142, the tensor-product character immediately before the virtual difference; §5.25.3, Theorem 5.25.2(2), p. 139, for the constituent.
