# Extending the exponent set is injective on Hahn series

Let $i:G\hookrightarrow D$ be an order embedding of partially ordered sets, and let the coefficient set $R$ have a distinguished zero. The map $x\mapsto i_*x$ that places each coefficient at its image exponent and is zero elsewhere is injective on Hahn series: for any two series $x,y$ on $G$,

$$i_*x=i_*y\quad\Longrightarrow\quad x=y.$$

The map $i$ need not be onto, and $R$ need not have ring operations.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.embDomain_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Basic.lean#L494 "HahnSeries.embDomain_injective").
