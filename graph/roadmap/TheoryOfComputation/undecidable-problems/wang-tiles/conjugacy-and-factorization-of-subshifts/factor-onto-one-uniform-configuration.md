# Factoring onto one uniform configuration is Π⁰₁-complete

Fix $d\ge 2$. Let $Y$ be an SFT on $\mathbb Z^d$ consisting of exactly one configuration, constant at every lattice site. Given a finite forbidden-pattern presentation of an SFT $X$ on $\mathbb Z^d$, deciding whether $X$ factors onto $Y$ is $\Pi^0_1$-complete under computable many-one reductions. Here a factor map is a surjective block code.

## Depends on

- [Subshifts of finite type on the lattice](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [SFT presentations, conjugacies and factor maps](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)
- [Block codes and their local rules](../../../equivalence-of-models/cellular-automata/group-foundations/cellular-automata-on-groups.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Computable many-one reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Emptiness of a multidimensional SFT is Σ⁰₁-complete](sft-emptiness-is-sigma01-complete.md)

## Proof idea

The block code with constant output has image $Y$ exactly when $X$ is nonempty.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type](https://doi.org/10.4230/LIPIcs.STACS.2013.490), *STACS 2013*, LIPIcs 20, §3, Theorem 9 and its proof, p. 495.
