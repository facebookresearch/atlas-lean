# Marking shortest paths on a pushdown graph can make its monadic theory undecidable

There is a [deterministic real-time pushdown automaton](pushdown-configuration-graphs.md)
$\mathcal P$ such that **every** [well-formed marking](well-formed-shortest-path-markings.md) $H$ of
its configuration graph $G_{\mathcal P}$ has an undecidable
[monadic second-order (MSO) theory](mso-theory-of-edge-labelled-graphs.md).

The automaton is fixed before any choices among shortest paths. At every configuration of positive
finite [rank](rank-of-a-pushdown-configuration.md), one may mark any nonempty selection of the
outgoing edges decreasing rank by one, and no other edges may be marked. This includes the full
marking $\widetilde G_{\mathcal P}$. If $A$ is the input alphabet, the decision problem for each
fixed $H$ takes sentences with a separate edge relation for every label in $A\sqcup\underline A$,
where $\underline A$ is the marked copy of $A$.

## Depends on

- [Configuration graphs of deterministic real-time pushdown automata](pushdown-configuration-graphs.md)
- [Rank of a pushdown configuration](rank-of-a-pushdown-configuration.md)
- [Well-formed shortest-path markings](well-formed-shortest-path-markings.md)
- [Monadic second-order theory of an edge-labelled graph](mso-theory-of-edge-labelled-graphs.md)

## Proof depends on

- [MSO zero tests under arbitrary shortest-path markings](zero-tests-in-marked-pushdown-graphs.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Remarks

The source's claims beyond the statement above.

By contrast, every unmarked pushdown graph has decidable MSO theory (§2.2, Theorem 1, attributed
to Muller and Schupp). The authors conclude that none of the well-formed markings of their witness
is a pushdown graph (§4, Corollary 1).

They also give a pushdown reachability [game](../../../omega-automata-and-games/muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)
in which marking the moves of any attractor strategy or any sub-strategy of one gives an undecidable
MSO theory. The winning strategies from the constructions they discuss, whose markings remain
pushdown graphs, therefore do not give attractor strategies on this game (§4, Corollary 2 and the
following paragraph).

## Sources

- A. Carayol and O. Serre, [*Marking Shortest Paths On Pushdown Graphs Does Not Preserve MSO Decidability*](https://arxiv.org/pdf/1510.04000v2), *Information Processing Letters* 116(10), 638–643 (2016), doi:10.1016/j.ipl.2016.04.015. Numbering in arXiv:1510.04000v2: §§2.1–2.2, pp. 3–6 (definitions and Theorem 1), §3, pp. 6–9 (Theorems 2 and 3 and their proofs), and §4, pp. 9–10 (Corollaries 1 and 2 and discussion).
