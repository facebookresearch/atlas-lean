# Flat modules over a Bézout domain are exactly the torsion-free modules

Let $R$ be a commutative Bézout domain and $M$ an $R$-module. Then $M$ is flat over $R$ if and only if its torsion submodule is zero: whenever $0\ne r\in R$ and $rm=0$, one has $m=0$. There is no finiteness assumption on $M$.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0539](https://stacks.math.columbia.edu/tag/0539), Lemma 15.22.10, for modules over valuation rings. The pinned theorem is stated for Bézout domains without a locality assumption.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/TorsionFree.lean#L93 "Module.Flat.flat_iff_torsion_eq_bot_of_isBezout").
