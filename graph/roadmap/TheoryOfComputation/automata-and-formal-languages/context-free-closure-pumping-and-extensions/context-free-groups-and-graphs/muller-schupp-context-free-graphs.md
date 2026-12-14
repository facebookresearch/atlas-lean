# Muller–Schupp theorem on context-free graphs

The connected components of transition graphs of pushdown automata are exactly the context-free graphs, those with finitely many isomorphism types of ends, and every such graph has a decidable monadic second-order theory.

**Theorem (Muller and Schupp, 1985).** Let $A$ be a finite alphabet of edge labels. A *graph* $\Gamma$ here is a set of vertices with a set of directed edges, each labelled by a letter of $A$, such that the underlying undirected graph is connected and every vertex is incident to only finitely many edges, with a distinguished vertex $v_0$. Distances are measured in the underlying undirected graph. For $n \ge 0$ let $\Gamma_n$ be the subgraph induced by the vertices at distance at least $n$ from $v_0$. An *end* is a connected component (in the undirected sense) of some $\Gamma_n$, its *frontier* being its vertices at distance exactly $n$. Two ends are *isomorphic* if some bijection between their vertex sets preserves directed labelled edges and maps frontier onto frontier. $\Gamma$ is *context-free* if its ends fall into finitely many isomorphism classes. For a pushdown automaton $\mathcal{P}$ with input alphabet $A$, let its *configuration graph* have the configurations (control state, stack word) as vertices and a directed $a$-labelled edge for each move reading $a$ (a move reading no input can be given a label of its own, so every move may be assumed to read a letter of $A$), with $v_0$ the initial configuration; restrict it to the configurations in the same undirected connected component as $v_0$ (not only those reachable from $v_0$ along directed edges). Then a graph is context-free if and only if it is isomorphic, by an isomorphism preserving labelled edges and the distinguished vertex, to such a restricted configuration graph of some pushdown automaton. Moreover, for every context-free graph the monadic second-order theory of the structure $(V, (E_a)_{a \in A}, v_0)$ is decidable, where $V$ is the vertex set and $E_a$ is the binary relation of $a$-labelled edges.

## Expansion

From a pushdown automaton: every move changes the stack only at its top, by a bounded amount, and Muller and Schupp show that an end of the configuration graph is determined up to isomorphism by finite data about the configurations on its frontier (their control states and the bounded parts of their stacks above a common prefix), giving finitely many end types. Conversely, from finitely many end types one builds a pushdown automaton whose stack records the sequence of end types along a path from $v_0$, with frontier vertices numbered consistently. For decidability, a context-free graph is MSO-interpretable in the infinite tree obtained by unfolding its end decomposition (a regular tree), so Rabin's tree theorem applies.

Key unstated prerequisites needed before this node is ready for formalization:

- Ends of graphs and their isomorphism types
- Configuration graphs of pushdown automata, restricted to the undirected connected component of the initial configuration
- The MSO signature: one binary relation per edge label and a constant for the distinguished vertex
- MSO interpretations and Rabin's tree theorem

## Depends on

- [Language accepted by a pushdown automaton](../../context-free-grammars-and-parsing/pushdown-automata/accepts.md)
- [Decidability of S1S](../../../omega-automata-and-games/monadic-logic-on-infinite-words/decidability-of-s1s.md)
- [Rabin's tree theorem](../../../omega-automata-and-games/automata-on-infinite-trees/rabin-s-tree-theorem.md)

## Proof depends on

- [Language accepted by a pushdown automaton](../../context-free-grammars-and-parsing/pushdown-automata/accepts.md)
- [Decidability of S1S](../../../omega-automata-and-games/monadic-logic-on-infinite-words/decidability-of-s1s.md)
- [Rabin's tree theorem](../../../omega-automata-and-games/automata-on-infinite-trees/rabin-s-tree-theorem.md)

## Sources

- D. E. Muller and P. E. Schupp, "The theory of ends, pushdown automata, and second-order logic", *Theoretical Computer Science* 37 (1985), 51–75, [https://doi.org/10.1016/0304-3975(85)90087-8](https://doi.org/10.1016/0304-3975(85)90087-8) (main theorems).
