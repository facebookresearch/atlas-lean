# A prime needs at most one more generator than its constant terms when finitely generated

Let $R$ be a commutative ring with identity, $P$ a prime ideal of $R[[X]]$, and $c(P)$ its image under the constant-coefficient map. For an ideal $J$ write $g(J)$ for its minimum number of generators if it is finitely generated, and set $g(J)=0$ otherwise. Then

$$g(P)\leq g(c(P))+1.$$

For finitely generated ideals the numbers in this inequality are ordinary generator counts. The zero convention for an ideal without a finite generating set does not say that the empty set generates that ideal.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Example (3.10), p. 12, for the ideal obtained by adding the variable to an extended coefficient ideal.
- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.96.12, Tag 031D](https://stacks.math.columbia.edu/tag/031D), proof, for lifting a finite set of generators in the other case. The numerical bound with zero assigned to an infinite generator number is the pinned formulation.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_isPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Ideal.lean#L170 "PowerSeries.spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_isPrime").
