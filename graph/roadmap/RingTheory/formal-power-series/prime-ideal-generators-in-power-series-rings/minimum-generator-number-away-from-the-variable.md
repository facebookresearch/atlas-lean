# A finitely generated prime avoiding the variable has the same generator number as its constant terms

Let $P$ be a finitely generated prime ideal of $R[[X]]$ over a commutative ring $R$ with identity. Suppose $X\notin P$, and denote the constant-coefficient image of $P$ by $c(P)\subseteq R$. The minimum number of series generating $P$ as an ideal of $R[[X]]$ equals the minimum number of elements generating $c(P)$ as an ideal of $R$. The two minima are taken over their respective rings, not over the same scalar ring.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.96.12, Tag 031D](https://stacks.math.columbia.edu/tag/031D), proof, for generation by lifts of residue generators; the pinned theorem gives the equality of minima for the prime and its image.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.spanFinrank_eq_spanFinrank_map_constantCoeff_of_X_notMem_of_fg_of_isPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Ideal.lean#L153 "PowerSeries.spanFinrank_eq_spanFinrank_map_constantCoeff_of_X_notMem_of_fg_of_isPrime").
