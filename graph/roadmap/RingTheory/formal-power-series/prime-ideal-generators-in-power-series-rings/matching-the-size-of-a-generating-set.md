# Matching a finite generating set of constant terms in a prime avoiding the variable

Let $R$ be a commutative ring with identity, let $P\subset R[[X]]$ be a prime ideal not containing $X$, and let $c:R[[X]]\to R$ take constant coefficients. Suppose $S\subseteq R$ is a finite set generating $c(P)$. There is a finite set $T\subseteq R[[X]]$ with $(T)=P$ and $|T|=|S|$. The generating set $S$ need not have the smallest possible size.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.96.12, Tag 031D](https://stacks.math.columbia.edu/tag/031D), proof, for lifting generators of a module modulo the ideal of completion. The equality of the two finite set cardinalities in this power-series setting is the pinned conclusion.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.exist_eq_span_eq_ncard_of_X_notMem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Ideal.lean#L130 "PowerSeries.exist_eq_span_eq_ncard_of_X_notMem").
