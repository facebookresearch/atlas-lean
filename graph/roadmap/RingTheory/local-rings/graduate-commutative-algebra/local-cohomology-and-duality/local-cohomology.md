# Local cohomology of a module

Let $R$ be a commutative ring, $J \subseteq R$ an ideal and $i$ a natural number. The $i$-th
*local cohomology* functor with support in $J$ sends an $R$-module $M$, in the universe of $R$, to

$$
H^i_J(M) = \varinjlim_{t} \operatorname{Ext}^i_R\big(R/J^t, M\big),
$$

the colimit over the powers $J^t$, $t \ge 0$ (the term $t = 0$ is zero), along the maps induced by the surjections
$R/J^{t+1} \to R/J^t$.

## Remarks

- Over a Noetherian ring local cohomology depends only on the radical of $J$: ideals with the same radical give
  isomorphic local cohomology functors ([`localCohomology.isoOfSameRadical`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/LocalCohomology.lean#L262 "localCohomology.isoOfSameRadical")).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.8 (Deriving torsion), Lemma 47.8.2, <https://stacks.math.columbia.edu/tag/0BJA>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.10 (Local cohomology for Noetherian rings), Lemma 47.10.1,
  <https://stacks.math.columbia.edu/tag/0BJD>.
