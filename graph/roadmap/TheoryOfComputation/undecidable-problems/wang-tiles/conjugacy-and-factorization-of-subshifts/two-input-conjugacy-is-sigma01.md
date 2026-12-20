# Conjugacy of two input SFTs is in Σ⁰₁

Fix $d\ge 2$. Given finite forbidden-pattern presentations of two subshifts of finite type $X$ and $Y$ on $\mathbb Z^d$, deciding whether $X$ and $Y$ are conjugate is in $\Sigma^0_1$. A conjugacy is a bijective block code from $X$ to $Y$ whose inverse is also a block code.

## Depends on

- [Subshifts of finite type on the lattice](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [SFT presentations, conjugacies and factor maps](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)
- [Block codes and their local rules](../../../equivalence-of-models/cellular-automata/group-foundations/cellular-automata-on-groups.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Containment of a block-code image in an SFT is Σ⁰₁](block-code-image-contained-in-sft.md)
- [Extensibility of a pattern from admissible blocks](extensibility-by-admissible-blocks.md)

## Proof idea

Guess two local rules $F$ and $G$ and a common radius large enough to evaluate both compositions at the center. Require $F(X)\subseteq Y$ and $G(Y)\subseteq X$. On each admissible block of the chosen radius in $X$, $G\circ F$ must return its center symbol; on each such block in $Y$, $F\circ G$ must return its center symbol.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type](https://doi.org/10.4230/LIPIcs.STACS.2013.490), *STACS 2013*, LIPIcs 20, §1.2, pp. 492–493, and §2, Theorem 6 and its proof, p. 494.
