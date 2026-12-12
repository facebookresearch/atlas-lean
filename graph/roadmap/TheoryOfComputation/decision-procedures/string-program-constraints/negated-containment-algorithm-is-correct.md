# The negated-containment decision procedure is sound and complete

The source's nondeterministic procedure returns only genuine models and finds a model exactly when a single negated containment constraint with regular memberships is satisfiable.

**Theorem.** For a [negated string containment constraint](negated-containment-constraints.md) $\varphi$:

1. every assignment returned by Algorithm 1 satisfies $\varphi$;
2. if $\varphi$ is satisfiable, some branch terminates with a satisfying assignment;
3. if $\varphi$ is unsatisfiable, exhaustive execution terminates with `UNSAT`.

## Depends on

- [Negated string containment constraints](negated-containment-constraints.md)

## Proof depends on

- [Negated containment constraints normalize to decomposed languages](negated-containment-normalization.md)
- [Negated containment over flat variable languages is in NEXPTIME](negated-containment-over-flat-languages-is-in-nexptime.md)
- [Two-sided non-flat variables can be replaced by a fresh letter](negated-containment-eliminates-two-sided-non-flat-variables.md)
- [One-sided non-flat variables reduce to flat sublanguages](negated-containment-flattens-one-sided-non-flat-variables.md)

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 7, Algorithm 1 and Theorems 26–27.
