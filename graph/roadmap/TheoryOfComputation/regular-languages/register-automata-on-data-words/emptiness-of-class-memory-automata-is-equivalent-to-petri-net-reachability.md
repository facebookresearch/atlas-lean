# Emptiness of class memory automata is equivalent to Petri-net reachability

The emptiness problem for [class memory automata](class-memory-automata.md)—whether $L(A)=\varnothing$—and the
reachability problem for Petri nets are mutually effectively reducible. In particular, class-memory-automaton
emptiness is decidable.

## Depends on

- [Class memory automata](class-memory-automata.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Reachability set and reachability graph](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/reachability-set-and-reachability-graph.md)

## Proof depends on

- [Reachability in Petri nets is decidable](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/reachability-is-decidable.md)

## Sources

- Henrik Björklund and Thomas Schwentick, "On notions of regularity for data languages", *Theoretical Computer Science* 411(4–5):702–715, 2010, doi:[10.1016/j.tcs.2009.10.009](https://doi.org/10.1016/j.tcs.2009.10.009), Propositions 3.6 and 3.7 (effective polynomial-time translations between data automata and class memory automata).
- Mikołaj Bojańczyk, Anca Muscholl, Thomas Schwentick, Luc Segoufin and Claire David, "Two-Variable Logic on Words with Data", in *Proceedings of the 21st Annual IEEE Symposium on Logic in Computer Science (LICS 2006)*, pp. 7–16, doi:[10.1109/LICS.2006.51](https://doi.org/10.1109/LICS.2006.51), Proposition 3 and Section V, especially Propositions 12 and 13 (data-automaton nonemptiness reduces to multicounter-automaton nonemptiness), together with Proposition 2 and Section VI, Theorem 14 (the converse effective reduction through two-variable-logic satisfiability). The source identifies multicounter automata with Petri nets.
