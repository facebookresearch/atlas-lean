# Factorization of two input SFTs is in Σ⁰₃

Fix $d\ge 2$. Given finite forbidden-pattern presentations of two subshifts of finite type $X$ and $Y$ on $\mathbb Z^d$, deciding whether $X$ factors onto $Y$ is in $\Sigma^0_3$. The factor map sought is a surjective block code from $X$ to $Y$.

## Depends on

- [Subshifts of finite type on the lattice](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [SFT presentations, conjugacies and factor maps](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)
- [Block codes and their local rules](../../../equivalence-of-models/cellular-automata/group-foundations/cellular-automata-on-groups.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Containment of a block-code image in an SFT is Σ⁰₁](block-code-image-contained-in-sft.md)
- [Containment of an SFT in a block-code image is Π⁰₂](sft-contained-in-block-code-image.md)

## Proof idea

The outer existential quantifier chooses a finite-window local rule $F$. Its image must satisfy both inclusions, $F(X)\subseteq Y$ and $Y\subseteq F(X)$.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type](https://doi.org/10.4230/LIPIcs.STACS.2013.490), *STACS 2013*, LIPIcs 20, §3.1, Theorem 11 and its proof, p. 495.
