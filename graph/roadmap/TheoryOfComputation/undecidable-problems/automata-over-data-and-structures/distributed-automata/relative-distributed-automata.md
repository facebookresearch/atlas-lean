# Distributed automata relative to a class of graphs

An automaton need only be consistent on the graphs of a given class; outside it, its runs may disagree.

**Definition.** Let $\mathcal{C}$ be a class of $\Lambda$-labelled graphs. A [distributed automaton with a scheduler](dist-auto.md) $A$, built from a distributed machine $M$ and a scheduler, is a *$\mathcal{C}$-distributed automaton* when for every $G \in \mathcal{C}$ all the fair runs of $M$ on $G$ are accepting or all are rejecting, so that whether $A$ accepts $G$ does not depend on the run; $A$ *accepts* or *rejects* $G$ accordingly, and its language $L(A) \subseteq \mathcal{C}$ is the set of graphs of $\mathcal{C}$ it accepts. Membership in a [class of distributed automata](in-class.md) is given by the same four parameters as for ordinary ones.

A [distributed automaton](dist-auto.md) in the unrelative sense is a $\mathcal{G}$-distributed automaton, where $\mathcal{G}$ is the class of all graphs; so every distributed automaton is a $\mathcal{C}$-distributed automaton for every class $\mathcal{C}$. The converse fails: the source's footnote 4 notes that its head-simulating automaton is only a relative one.

## Depends on

- [Distributed automaton with a scheduler](dist-auto.md)
- [Membership in a class of distributed automata](in-class.md)
- [Labeled Graph](labeled-graph.md)

## Proof depends on

None.

## Sources

- Flavio T. Principato, Javier Esparza and Philipp Czerner, "Undecidability of the emptiness problem for weak models of distributed computing", *Theoretical Computer Science* 1067, 2026, article 115757, doi:[10.1016/j.tcs.2026.115757](https://doi.org/10.1016/j.tcs.2026.115757); read in arXiv:2504.07339v1 ([arXiv](https://arxiv.org/abs/2504.07339v1)), whose numbering is used and whose published numbering and text were not checked: Section 2.2, where consistency on a class and the relative automaton are defined, and footnote 4 of Section 3.2, which notes that the head-simulating automaton is only a relative one.
