# Chain-free word equations with one negated containment are decidable

A conjunction of chain-free word equations, regular memberships and one negated containment predicate has decidable satisfiability.

**Theorem.** Let $W$ be a conjunction of [chain-free word equations](chain-free-string-constraints.md), let $N$ and $H$ be string terms, and let $\Phi_L=\bigwedge_{x\in X}x\in L_x$ give one regular membership for each variable. Satisfiability of

$$
W\wedge\neg\operatorname{Contains}(N,H)\wedge\Phi_L
$$

is decidable.

By the [solution-preserving chain-free reduction](chain-free-equation-solutions-reduce-to-regular-memberships.md), one effectively obtains finitely many branches $(X_i,R_i,\theta_i)$. On branch $i$, apply the substitution to both terms and decide

$$
R_i\wedge\neg\operatorname{Contains}(\theta_i(N),\theta_i(H)).
$$

The [decision procedure for one negated containment](negated-containment-satisfiability-is-in-expspace.md) decides every such branch. The substitutions preserve the correlations imposed by $W$: a branch model lifts to a model of the original formula, and every original model is represented by a branch. Merely replacing $W$ by a finite union of products of regular languages over the original variables would not establish this claim.

The theorem has exactly one negated containment predicate. Its $W$ component contains chain-free word equations, not arbitrary transducer, length or disequality constraints.

## Depends on

- [Chain-free string constraints](chain-free-string-constraints.md)
- [Negated string containment constraints](negated-containment-constraints.md)

## Proof depends on

- [Chain-free equation solutions reduce to regular memberships](chain-free-equation-solutions-reduce-to-regular-memberships.md)
- [Negated containment satisfiability is in EXPSPACE](negated-containment-satisfiability-is-in-expspace.md)

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 7.1, Theorem 29 and its monadic-decomposition argument.
