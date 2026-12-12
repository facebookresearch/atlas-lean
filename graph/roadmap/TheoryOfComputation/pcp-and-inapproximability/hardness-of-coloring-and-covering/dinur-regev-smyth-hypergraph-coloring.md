# Dinur–Regev–Smyth: hardness of 3-uniform hypergraph coloring

Dinur, Regev and Smyth proved that coloring a two-colorable three-uniform hypergraph with any constant number of colors is NP-hard.

**Theorem (Dinur–Regev–Smyth, 2005).** For every constant $c \ge 2$ it is $\mathrm{NP}$-hard, given a $3$-uniform hypergraph $H$, to distinguish between the cases that $H$ is $2$-colorable and that $H$ has no proper coloring with $c$ colors (a coloring is proper if no hyperedge is monochromatic).

## Expansion

The reduction is from label cover with large alphabet and small soundness obtained from the PCP theorem and parallel repetition. Each label-cover variable becomes a copy of a structured hypergraph on the long code (the Kneser-type hypergraph of subsets), whose $2$-colorings encode dictators. Soundness uses an extremal combinatorial bound: any $c$-coloring of the gadget has a color class that is large and structured, from which a Kneser-type topological argument (Lovász's bound on chromatic numbers of Kneser graphs, extended to hypergraphs) extracts few candidate labels per variable.

Key unstated prerequisites needed before this node is ready for formalization:

- Label cover with projection constraints and small soundness.
- Chromatic number bounds for Kneser hypergraphs.

## Depends on

- [The PCP theorem: NP = PCP(O(log n), O(1))](../pcp-theorem.md)

## Proof depends on

- [The PCP theorem: NP = PCP(O(log n), O(1))](../pcp-theorem.md)

## Sources

- I. Dinur, O. Regev and C. Smyth, "The hardness of 3-uniform hypergraph coloring", Combinatorica 25(5) (2005), 519–535, [doi:10.1007/s00493-005-0032-4](https://doi.org/10.1007/s00493-005-0032-4) (main theorem, stated in the abstract and Section 1).
