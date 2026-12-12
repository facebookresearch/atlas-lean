# Factoring onto the empty SFT is Σ⁰₁-complete

Fix $d\ge 2$, and let $Y$ be the empty SFT on $\mathbb Z^d$. Given a finite forbidden-pattern presentation of an SFT $X$ on the same lattice, deciding whether $X$ factors onto $Y$ is $\Sigma^0_1$-complete under computable many-one reductions. Here a factor map is a surjective block code.

## Depends on

- [Subshifts of finite type on the lattice](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [SFT presentations, conjugacies and factor maps](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)
- [Block codes and their local rules](../../../equivalence-of-models/cellular-automata/group-foundations/cellular-automata-on-groups.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Computable many-one reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Emptiness of a multidimensional SFT is Σ⁰₁-complete](sft-emptiness-is-sigma01-complete.md)

## Proof idea

A block code can have empty image on $X$ exactly when $X$ is empty.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type](https://doi.org/10.4230/LIPIcs.STACS.2013.490), *STACS 2013*, LIPIcs 20, §3, Theorem 10 and its proof, p. 495.
