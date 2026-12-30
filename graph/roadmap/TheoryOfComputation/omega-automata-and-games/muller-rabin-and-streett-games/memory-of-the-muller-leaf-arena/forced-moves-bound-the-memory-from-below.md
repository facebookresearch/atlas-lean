# Forced moves at one vertex bound the memory from below

Consider a [qualitative game](../arenas-strategies-and-memory-structures.md) on any arena, finite or infinite. Let $v_0$ be a vertex, let $s$ be a vertex of Eve, and let $X$ be a set of edges that leave $s$. Suppose that for each edge $e\in X$ Adam has a strategy $\tau_e$ with the following property: every infinite play from $v_0$ that is consistent with $\tau_e$ and won by Eve takes the edge $e$ at least once.

Then every memory structure $\mathcal M=(M,m_0,\delta)$ that Eve uses for a winning strategy from $v_0$ satisfies $|M|\ge|X|$, as cardinalities. The update function $\delta:M\times E\to M$ may depend on the whole edge.

## Depends on

- [Arenas, strategies and memory structures](../arenas-strategies-and-memory-structures.md)

## Proof depends on

- The range of a map has at most the cardinality of its domain (`Cardinal.mk_range_le` in Mathlib, and `Cardinal.mk_range_le_lift` across universes), and a subset has at most the cardinality of the whole set (`Cardinal.mk_le_mk_of_subset` in Mathlib).

## Expansion

- Source check: compare the notion of a strategy that uses a memory structure with Section 1.8 of *Games on Graphs*.

## Sources

- N. Fijalkow, *Introduction*, Section 1.8, in N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026 (numbering of arXiv:2305.10546v2), for memory structures. The statement is derived here.
