# Emptiness of quasi-acyclic distributed automata is undecidable

No algorithm decides whether a given quasi-acyclic distributed automaton, one whose state
diagram has no directed cycles other than self-loops, accepts some pointed graph.

**Theorem (Kuusisto and Reiter).** The emptiness problem for quasi-acyclic [distributed
automata](distributed-automata.md) is undecidable: given a quasi-acyclic automaton $\mathcal{A} = (Q, \iota,
\delta, F)$ over $1$-relational graphs, the form in which quasi-acyclicity is defined, it is
undecidable whether some pointed graph is accepted by $\mathcal{A}$ (Theorem 9).

The reduction is from Post's correspondence problem as the source states it: an instance is a
finite indexed collection $(x_i, y_i)_{i \in I}$ of pairs of nonempty words over $\{0,1\}$,
and it asks for a nonempty sequence $S = (i_1, \dots, i_n)$ of indices with $x_{i_1} \cdots
x_{i_n} = y_{i_1} \cdots y_{i_n}$. From such an instance the source builds a quasi-acyclic
automaton whose language is nonempty exactly when the instance has a solution.

In the construction the input graph is a pointed directed tree encoding a putative solution.
Its root, the distinguished node, has one incoming neighbour for each index of the sequence,
and it witnesses the two concatenations as simultaneous left-to-right bit streams, one bit per
round, checking that they agree. Each neighbour must emit the bits of its own pair at the right
rounds; the timing comes from a tree-shaped gadget attached to it, along which two signals
travel at different speeds from round $0$ and trigger the emission of the upper and the lower
word. Verifying the solution and checking that the input graph really has that shape are done
by two automata whose [intersection](quasi-acyclic-distributed-automata-are-closed-under-union-and-intersection.md) is again quasi-acyclic.

This also gives a second proof that [emptiness is undecidable for distributed automata in
general](emptiness-of-distributed-automata-is-undecidable.md), whose own proof does not survive the restriction to quasi-acyclic
automata.

## Depends on

- [Distributed automata](distributed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [The Post correspondence problem is undecidable over the binary alphabet](../../post-correspondence-problem/not-tm2-decidable-pcp-bool.md)
- [Quasi-acyclic distributed automata are closed under union and intersection](quasi-acyclic-distributed-automata-are-closed-under-union-and-intersection.md)

## Sources

- A. Kuusisto and F. Reiter, "Emptiness problems for distributed automata", *Information and Computation* 272, article 104503, 2020, doi:10.1016/j.ic.2019.104503; conference version in *GandALF 2017*, Electronic Proceedings in Theoretical Computer Science 256, pp. 210–222, 2017, doi:10.4204/EPTCS.256.15. Section 6 of the version arXiv:1705.02609v2: Theorem 9 with its proof sketch and Figure 2, Lemma 8 for the closure used in it, and
  Lemma 6 for the reduction to pointed directed trees.
