# The virtual representation for the complementary series

Let $G=\mathrm{GL}_2(F)$ for $F=\mathbb F_q$ of odd order. Let $\nu$ be a complex multiplicative character of the quadratic torus $K=\mathbb F_{q^2}^\times$ and put $\alpha=\nu|_{F^\times}$. Let $V_{\alpha,1}$ be induced from the character of the upper triangular subgroup sending a matrix with diagonal entries $a,d$ to $\alpha(a)$. Let $W_1$ denote the nontrivial irreducible summand of $V_{1,1}$, where both inducing characters are trivial. The virtual representation used for the complementary series is

$$
X_\nu=[W_1\otimes V_{\alpha,1}]-[V_{\alpha,1}]-[\operatorname{Ind}_K^G\mathbb C_\nu].
$$

The brackets denote representation classes, with subtraction in the group of virtual representations.

## Depends on

- [The quadratic torus in finite GL₂ of odd characteristic](quadratic-torus.md)
- [The one-dimensional representation of a character](../../../GroupTheory/group-rings/torsion-endotrivial-modules/character-rep.md)
- [Coinduced (induced) representation](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-representation.md)
- [Borel subgroup of `GL(2)`](../../../NumberTheory/not-yet-classified/induced-section/borel-subgroup.md)
- [First diagonal character of the Borel subgroup](../../../NumberTheory/not-yet-classified/induced-section/borel-diag-fst.md)
- [Second diagonal character of the Borel subgroup](../../../NumberTheory/not-yet-classified/induced-section/borel-diag-snd.md)

## Expansion

Attach [The representation of finite GL₂ induced from two diagonal characters](https://github.com/facebookresearch/atlas-lean/blob/b32e91070bcf913133e8202f087ce2a414dd9e9f/graph/roadmap/RepresentationTheory/finite-group-representations/principal-series-of-gl2-over-finite-fields/borel-induced-representation.md) and [Decomposition for two equal diagonal characters](https://github.com/facebookresearch/atlas-lean/blob/b32e91070bcf913133e8202f087ce2a414dd9e9f/graph/roadmap/RepresentationTheory/finite-group-representations/principal-series-of-gl2-over-finite-fields/equal-parameters.md).

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), authors’ copy, §5.25.4, pp. 142–143, the virtual difference and choice of scalar character; §5.25.3, pp. 138–139, including Theorem 5.25.2(2), for the constituent and induction notation; §5.7, Definition 5.7.1, p. 107.
