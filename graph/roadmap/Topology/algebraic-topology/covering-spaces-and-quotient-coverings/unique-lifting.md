# Unique lifting property of covering maps

Let $p\colon E \to X$ be a [covering map](covering-map.md), let $A$ be a preconnected topological space (one that is not the union of two disjoint nonempty open sets), and let $g_1, g_2\colon A \to E$ be continuous maps with $p \circ g_1 = p \circ g_2$. If $g_1(a) = g_2(a)$ for some $a \in A$, then $g_1 = g_2$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsCoveringMap.eq_of_comp_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Covering/Basic.lean#L367 "IsCoveringMap.eq_of_comp_eq"), in `Mathlib.Topology.Covering.Basic`.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=71), Cambridge University Press, 2002, §1.3, Proposition 1.34, p. 62 (stated there for a connected space).
