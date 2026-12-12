# The negated-containment decision procedure is sound and complete

The soundness and completeness claims concern the whole decision procedure. A satisfiable input may be accepted by an early normalization or easy-case return; only a run that reaches the final flat-language solver needs reconstruction of its intermediate assignment to the variables of the original constraint.

**Theorem.** For a [negated string containment constraint](negated-containment-constraints.md) $\varphi$, the procedure may accept immediately when normalization returns true or when an easy-case solver succeeds. Otherwise, reconstruct a model from a successful final branch by reversing the reductions:

1. restore the fixed values of short flat variables;
2. keep the values chosen from the flat sublanguages for one-sided non-flat variables, since those sublanguages lie inside their original languages;
3. for every two-sided non-flat variable replaced by a fresh marker, use the backward construction of Theorem 11 to choose a sufficiently long word in its original language and replace that marker;
4. undo normalization by concatenating, in the recorded order, the fixed words and the values of the fresh decomposed variables that replaced each original variable.

Every accepting outcome is sound: an early return comes from an equisatisfiable normalization or a correct easy-case solver, while a final-branch assignment satisfies the original $\varphi$ after these lifting steps. Conversely, if $\varphi$ is satisfiable, some nondeterministic execution either succeeds through an early return or reaches a successful final branch whose model reconstructs as above. If $\varphi$ is unsatisfiable, exhaustive execution terminates with `UNSAT`.

## Depends on

- [Negated string containment constraints](negated-containment-constraints.md)

## Proof depends on

- [Negated containment constraints normalize to decomposed languages](negated-containment-normalization.md)
- [Negated containment over flat variable languages is in $\mathsf{\Sigma}^{\mathsf{EXP}}_2$](negated-containment-over-flat-languages-is-in-sigma-2-exp.md)
- [Two-sided non-flat variables can be replaced by a fresh letter](negated-containment-eliminates-two-sided-non-flat-variables.md)
- [One-sided non-flat variables reduce to flat sublanguages](negated-containment-flattens-one-sided-non-flat-variables.md)

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 2.1, Lemma 3 (normalization and reconstruction); Section 4, Theorem 11 (backward reconstruction for a removed two-sided variable); Section 6 and Section 7, Algorithm 1 and Theorems 26–27 (flat restrictions and soundness/completeness).
