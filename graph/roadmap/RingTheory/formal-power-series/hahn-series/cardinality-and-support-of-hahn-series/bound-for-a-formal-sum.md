# Support cardinality of a formally summable family

Let $\Gamma$ be partially ordered, let $R$ be a commutative additive monoid, and let $(f_i)_{i\in I}$ be a family of Hahn series over these data. Assume it is formally summable: the union of the supports is partially well-ordered, and each exponent occurs in only finitely many of the supports. For its formal sum $F$ one has

$$s(F)\le\sum_{i\in I}s(f_i),$$

where $s(f)$ is the cardinality of the support of $f$. The cardinal sum on the right counts pairs $(i,\gamma)$ with $\gamma$ in the support of $f_i$. The index set may be empty or infinite; the cardinals are compared in a common universe.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.cardSupp_hsum_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Cardinal.lean#L114 "HahnSeries.cardSupp_hsum_le").
