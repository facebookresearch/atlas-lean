# The colon is the whole semiring exactly when the tested set is contained in the submodule

Let $R$ be a unital semiring, not necessarily commutative, and $M$ a left $R$-semimodule, with a commutative monoid as its additive structure. Let $N$ be a subsemimodule and $S$ any subset of $M$. The scalars carrying $S$ into $N$ form the whole semiring if and only if $S\subseteq N$; in symbols, $(N:S)=R\iff S\subseteq N$.

## Sources

- Andreas Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), TU Kaiserslautern course notes, 2013/14, Definition 3.12(b) and Example 3.13(a), p. 29, for the colon of submodules over a commutative ring; the assertion for a subset of a semimodule is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.colon_eq_top_iff_subset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Colon.lean#L80 "Submodule.colon_eq_top_iff_subset").
