# The weak bijective pebble game

For $k\ge2$ the weak bijective $k$-pebble game on finite graphs $G,H$ starts with the empty set $p$ of pairs of vertices. If the orders differ, Duplicator loses. Each round starts with $|p|\le k-1$.

1. If $|p|=k-1$, Spoiler designates an old pair $e\in p$ for removal, **without removing it yet**. Otherwise no pair is designated.
2. Duplicator chooses a bijection $f:V(G)\to V(H)$. Spoiler chooses a pair $d=(a,f(a))$ on it.
3. Test $p\cup\{d\}$ for local isomorphism. If the test fails, Duplicator loses. Otherwise the next position is $(p\setminus\{e\})\cup\{d\}$ when a pair was designated, and $p\cup\{d\}$ otherwise.

Write $G\equiv_C^{<k}H$ if Duplicator has a strategy to play indefinitely. The superscript denotes this particular game, not agreement in every smaller counting logic.

## Depends on

- [Local isomorphisms of pebbled positions](local-isomorphism.md)
- [Finite simple graphs](../../complexity-classes/weisfeiler-leman-complexity/graph.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §5.1.2, pp. 31–32, Definition 5.12.
