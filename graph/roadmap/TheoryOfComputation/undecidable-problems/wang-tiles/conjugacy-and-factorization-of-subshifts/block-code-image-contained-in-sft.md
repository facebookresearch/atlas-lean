# Containment of a block-code image in an SFT is Σ⁰₁

Fix $d\ge 2$. The inputs are finite forbidden-pattern presentations of subshifts of finite type $X$ and $Y$ on $\mathbb Z^d$, and a local rule from the alphabet of $X$ to that of $Y$. Write $F$ for the map on configurations that applies the rule at every translate of its finite window. Deciding whether $F(X)\subseteq Y$ is in $\Sigma^0_1$.

## Depends on

- [Subshifts of finite type on the lattice](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [Block codes and their local rules](../../../equivalence-of-models/cellular-automata/group-foundations/cellular-automata-on-groups.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Extensibility of a pattern from admissible blocks](extensibility-by-admissible-blocks.md)

## Proof idea

The finite witness is a radius: on every admissible block of that radius in the presentation of $X$, the image contains no forbidden pattern of $Y$ at its center.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type](https://doi.org/10.4230/LIPIcs.STACS.2013.490), *STACS 2013*, LIPIcs 20, §2, Lemma 4 and its proof, pp. 493–494.
