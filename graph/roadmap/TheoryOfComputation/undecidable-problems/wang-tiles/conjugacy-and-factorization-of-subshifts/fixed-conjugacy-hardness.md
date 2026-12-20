# Conjugacy to a fixed SFT is Σ⁰₁-hard

Fix $d\ge 2$ and a subshift of finite type $X$ on $\mathbb Z^d$. Given a finite forbidden-pattern presentation of an SFT $Y$ on the same lattice, deciding whether $Y$ is conjugate to $X$ is $\Sigma^0_1$-hard under computable many-one reductions. Here conjugacy requires a block code with a block-code inverse.

## Depends on

- [Subshifts of finite type on the lattice](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [SFT presentations, conjugacies and factor maps](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)
- [Block codes and their local rules](../../../equivalence-of-models/cellular-automata/group-foundations/cellular-automata-on-groups.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Computable many-one reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Many-one hardness of the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [Robinson’s machine simulation for SFT emptiness](robinson-simulation-for-emptiness.md)
- [Cellular automata do not increase pattern entropy](../../../equivalence-of-models/cellular-automata/amenable-garden-of-eden/entropy-does-not-increase.md)
- [A nonempty subshift’s pattern entropy is at most the logarithm of its alphabet size](../../../equivalence-of-models/cellular-automata/amenable-garden-of-eden/folner-pattern-entropy-le-log-card.md)
- [Entropy of the full shift](../../../equivalence-of-models/cellular-automata/amenable-garden-of-eden/entropy-of-full-shift.md)
- [Emptiness of a multidimensional SFT is Σ⁰₁-complete](sft-emptiness-is-sigma01-complete.md)

## Proof idea

If the fixed $X$ is empty, conjugacy to $X$ asks whether the input $Y$ is empty. No entropy convention for the empty subshift is needed.

For nonempty $X$, the reduction sends a machine $M$ to the disjoint union of $X$ and $R_M\times F$, where $R_M$ is Robinson’s SFT for $M$ and $F$ is the full shift on one more symbol than the alphabet of $X$. If $M$ halts, $R_M$ is empty and the union is $X$. If $M$ does not halt, the product has entropy strictly greater than that of $X$, ruling out conjugacy.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type](https://doi.org/10.4230/LIPIcs.STACS.2013.490), *STACS 2013*, LIPIcs 20, introduction, p. 490 (emptiness); §1.2, pp. 492–493 (conjugacy and entropy); and §2, Theorem 7, conjugacy assertion and proof, p. 494.
