# A tensor witness for formal unramifiedness in essentially finite type

Let $R$ be a commutative ring and let $S$ be a commutative $R$-algebra essentially of finite type, meaning a localization of a finitely generated $R$-algebra. It is formally unramified (its module of Kähler differentials over $R$ is zero) if and only if there exists $t\in S\otimes_R S$ whose image under multiplication $S\otimes_R S\to S$ is one and such that $(1\otimes s-s\otimes1)t=0$ for every $s\in S$.

## Sources

- Mathlib, [`Algebra.FormallyUnramified.iff_exists_tensorProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Unramified/Finite.lean#L64 "Algebra.FormallyUnramified.iff_exists_tensorProduct").
