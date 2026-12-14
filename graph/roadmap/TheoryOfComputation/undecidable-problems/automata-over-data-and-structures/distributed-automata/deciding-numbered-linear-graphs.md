# Numbered linear graphs are decided by a distributed automaton

The family of numbered linear graphs is itself recognized by a distributed automaton in the class $\mathtt{DA\$f}$.

**Lemma.** One can effectively construct a $\mathtt{DA\$f}$-[distributed automaton](dist-auto.md) that decides [$\mathrm{NLG}$](numbered-linear-graphs.md), the family of numbered linear graphs: it accepts the graphs of that family and rejects every other $\mathbb{Z}_3$-labeled graph.

The automaton's agents hold their numbering together with a guess whether the graph has an origin node; an error state propagates through the graph when the numbering is faulty or a node has degree greater than two, and the guess is what tells a numbered path from a correctly numbered cycle, since only an origin node can be the first to guess that an origin exists.

## Depends on

- [Numbered linear graphs](numbered-linear-graphs.md)
- [Distributed automaton with a scheduler](dist-auto.md)
- [Membership in a class of distributed automata](in-class.md)
- [Accepted Language](accepted-language.md)

## Proof depends on

None.

## Sources

- Flavio T. Principato, Javier Esparza and Philipp Czerner, "Undecidability of the emptiness problem for weak models of distributed computing", *Theoretical Computer Science* 1067, 2026, article 115757, doi:[10.1016/j.tcs.2026.115757](https://doi.org/10.1016/j.tcs.2026.115757); read in arXiv:2504.07339v1 ([arXiv](https://arxiv.org/abs/2504.07339v1)), whose numbering and printed page numbers are used and whose published numbering and text were not checked: Lemma 4, p. 7, with its proof sketch in Section 3.1, p. 7, and its full proof in Appendix A.2.1.
