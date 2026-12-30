# Acyclic transducer constraints

The steps of the proof that [acyclic transducer constraints are PSPACE-complete](../acyclic-transducer-constraints-are-pspace-complete.md): the hardness of intersecting finite automata, the translation into one alternating transducer, and the synchronization of the transducers along the forest of variables.

Lin and Barceló state the three clauses of that theorem together for their class AC (their Proposition 2), whose edge condition is phrased on a simple graph; the multigraph condition on the theorem page is the one under which the cited proofs apply. Barceló, Figueira and Libkin prove the upper and lower complexity bounds for one fixed binary rational relation applied along an acyclic pattern of pairs (their Theorem 6.7). Holík, Janků, Lin, Rümmer and Vojnar prove the upper bound uniformly, with the transducers in the input and k-ary rational constraints: in a positive formula, every conjunction joins subformulas sharing at most one variable, and a forest conjunction can be bracketed that way.

- [Intersection nonemptiness of finite automata is PSPACE-complete](intersection-nonemptiness-of-finite-automata-is-pspace-complete.md)
- [Acyclic transducer conjunctions as one alternating transducer](acyclic-conjunctions-as-one-alternating-transducer.md)
- [String constraint atoms as finite automata on interleavings](atoms-as-automata-on-interleavings.md)
- [A common interleaving along a forest](common-interleaving-along-a-forest.md)
- [Synchronizing the transducers of an acyclic conjunction](synchronizing-the-transducers-of-an-acyclic-conjunction.md)
