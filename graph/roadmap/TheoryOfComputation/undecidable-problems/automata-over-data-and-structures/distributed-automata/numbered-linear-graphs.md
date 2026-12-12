# Numbered linear graphs

A path whose nodes are numbered modulo three, so that every agent can tell its left neighbour from its right one.

**Definition.** A *numbered linear graph* is a [labeled graph](labeled-graph.md) that is a finite path whose nodes are labelled by $\mathbb{Z}_3$, starting with $0$ and increasing by one modulo three along the path: a node numbered $i$ has as its left and its right neighbour the unique neighbour numbered $(i-1) \bmod 3$ and $(i+1) \bmod 3$ respectively. Its *length* is its number of nodes, $n \ge 1$. The family of these graphs is written $\mathrm{NLG}$, and the *origin* of such a graph is its unique node numbered $0$ with no left neighbour, that is, with no neighbour numbered $2$.

A numbered linear graph of $n$ nodes is the source's representation of a section of $n$ tape cells: the numbering gives each agent a direction, which a bare path does not.

## Depends on

- [Labeled Graph](labeled-graph.md)

## Proof depends on

None.

## Sources

- Flavio T. Principato, Javier Esparza and Philipp Czerner, "Undecidability of the emptiness problem for weak models of distributed computing", *Theoretical Computer Science* 1067, 2026, article 115757, doi:[10.1016/j.tcs.2026.115757](https://doi.org/10.1016/j.tcs.2026.115757); read in arXiv:2504.07339v1 ([arXiv](https://arxiv.org/abs/2504.07339v1)), whose numbering is used and whose published numbering and text were not checked: Section 3.1, where the family is defined before Lemma 4, and Definition 12 of Appendix A.2.1.
