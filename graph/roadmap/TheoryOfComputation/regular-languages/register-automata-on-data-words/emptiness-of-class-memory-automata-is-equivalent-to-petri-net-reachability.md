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

## Expansion

A ready dependency chain needs planned pages defining data automata and multicounter automata, and a page stating and
justifying the effective correspondence between multicounter automata and Petri nets. The checked sources support the
reductions, but the graph currently has none of these three intermediate prerequisites.

For the forward reduction, Proposition 13 of Bojańczyk et al. says that its marked-shuffle construction adapts Lemma
(IV.6) of Gischer's paper, where the result concerns ordinary shuffle. The LICS paper states this adaptation rather
than reproducing its proof, and cites the same Gischer paper for the multicounter-automaton/Petri-net equivalence. A
formalization must represent and verify those intermediate results instead of collapsing both cross-references into an
unqualified equivalence. Until these prerequisites exist, this page is not a ready formalization task.

## Sources

- Henrik Björklund and Thomas Schwentick, "On notions of regularity for data languages", *Theoretical Computer Science* 411(4–5):702–715, 2010, doi:[10.1016/j.tcs.2009.10.009](https://doi.org/10.1016/j.tcs.2009.10.009), Propositions 3.6 and 3.7 (effective polynomial-time translations between data automata and class memory automata).
- Mikołaj Bojańczyk, Anca Muscholl, Thomas Schwentick, Luc Segoufin and Claire David, "Two-Variable Logic on Words with Data", in *Proceedings of the 21st Annual IEEE Symposium on Logic in Computer Science (LICS 2006)*, pp. 7–16, doi:[10.1109/LICS.2006.51](https://doi.org/10.1109/LICS.2006.51), Proposition 3 and Section V, especially Propositions 12 and 13 (data-automaton nonemptiness reduces to multicounter-automaton nonemptiness), together with Proposition 2 and Section VI, Theorem 14 (the converse effective reduction through two-variable-logic satisfiability). Proposition 13 identifies its ordinary-shuffle precursor as Gischer's Lemma (IV.6); the introduction cites Gischer for the multicounter-automaton/Petri-net correspondence.
- Jay L. Gischer, "Shuffle Languages, Petri Nets, and Context-Sensitive Grammars", *Communications of the ACM* 24(9):597–605, 1981, doi:[10.1145/358746.358767](https://doi.org/10.1145/358746.358767), Lemma (IV.6), as located and qualified by Bojańczyk et al.: it treats ordinary shuffle, not their marked-shuffle adaptation.
