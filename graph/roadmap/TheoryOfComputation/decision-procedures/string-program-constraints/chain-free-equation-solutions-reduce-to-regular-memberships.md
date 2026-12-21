# Chain-free equation solutions reduce to regular memberships

Solutions of chain-free word equations with regular memberships admit an effective finite decomposition into regular-membership branches together with substitutions that reconstruct the original variables.

**Lemma.** Let $W$ be a conjunction of [chain-free word equations](chain-free-string-constraints.md) over variables $X$, and let $\Phi_L$ give regular memberships for those variables. One can effectively compute finitely many branches indexed by $i$, each consisting of:

- a finite set $X_i$ of fresh variables;
- a conjunction $R_i$ of regular memberships for the variables in $X_i$; and
- a substitution $\theta_i:X\to X_i^*$, extended homomorphically to string terms,

such that every assignment satisfying $R_i$ lifts through $x\mapsto\theta_i(x)$ to a solution of $W\wedge\Phi_L$, and every solution of $W\wedge\Phi_L$ is represented by some branch in this way.

Consequently, an additional predicate on original terms must be carried to branch $i$ by applying $\theta_i$ to those terms. In particular, a predicate on a needle $N$ and haystack $H$ becomes the predicate on $\theta_i(N)$ and $\theta_i(H)$. The substitutions are essential: this is not a claim that the solutions form a finite union of independent products of regular languages over the original variables.

## Depends on

- [Chain-free string constraints](chain-free-string-constraints.md)

## Proof depends on

None.

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 7.1, the paragraph before Theorem 29 (finite-disjunction monadic decomposition) and Theorem 29.
- Yu-Fang Chen, Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "A uniform framework for handling position constraints in string solving", *Proceedings of the ACM on Programming Languages* 9 (PLDI), 2025, doi:[10.1145/3729273](https://doi.org/10.1145/3729273); read in technical report arXiv:2504.07033v1 ([arXiv](https://arxiv.org/abs/2504.07033v1)): Section 7, proof of Theorem 7.6 (fresh variables, monadic decomposition and the substitution map) and Section 8 (the finite family produced by case splits).
