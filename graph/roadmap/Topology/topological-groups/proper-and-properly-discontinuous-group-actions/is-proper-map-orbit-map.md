# Is Proper Map orbit Map

Let a group $G$ with a topology act on a topological space $X$, with no separate continuity hypothesis (a proper map is continuous). The action is *proper* ([`ProperSMul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ProperAction/Basic.lean#L55 "ProperSMul")) when the map $G \times X \to X \times X$, $(g, x) \mapsto (g \cdot x, x)$, is a proper map. If the action is proper, then for every $x \in X$ the orbit map $G \to X$, $g \mapsto g \cdot x$, is a proper map.

## Sources

- [`ProperSMul.isProperMap_orbitMap`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Algebra/ProperAction/CompactAndSequential.lean#L63).
