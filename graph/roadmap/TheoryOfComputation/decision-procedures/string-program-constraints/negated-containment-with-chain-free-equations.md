# Chain-free word equations with one negated containment are decidable

A conjunction of chain-free word equations, regular memberships and one negated containment predicate has decidable satisfiability.

**Theorem.** Let $W$ be a conjunction of [chain-free word equations](chain-free-string-constraints.md), let $N$ and $H$ be string terms, and let $\Phi_L=\bigwedge_{x\in X}x\in L_x$ give one regular membership for each variable. Satisfiability of

$$
W\wedge\neg\operatorname{Contains}(N,H)\wedge\Phi_L
$$

is decidable.

The theorem has exactly one negated containment predicate. Its $W$ component contains chain-free word equations, not arbitrary transducer, length or disequality constraints.

## Depends on

- [Chain-free string constraints](chain-free-string-constraints.md)
- [Negated string containment constraints](negated-containment-constraints.md)

## Proof depends on

- [Chain-free string constraints are decidable](chain-free-string-constraints-are-decidable.md)
- [Negated containment satisfiability is in EXPSPACE](negated-containment-satisfiability-is-in-expspace.md)

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 7.1, Theorem 29 and its monadic-decomposition argument.
