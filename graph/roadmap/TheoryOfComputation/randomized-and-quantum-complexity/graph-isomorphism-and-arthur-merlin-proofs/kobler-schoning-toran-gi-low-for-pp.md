# Köbler–Schöning–Torán: graph isomorphism is low for PP

Köbler, Schöning and Torán placed graph isomorphism in a gap-definable counting class, which makes it low for PP: a PP machine gains nothing from a graph isomorphism oracle.

**Theorem (Köbler–Schöning–Torán, 1992).** Let $\mathrm{GI}$ be the graph isomorphism problem. Then $\mathrm{GI} \in \mathrm{LWPP}$, and consequently $\mathrm{PP}^{\mathrm{GI}} = \mathrm{PP}$ and $\mathrm{C}_{=}\mathrm{P}^{\mathrm{GI}} = \mathrm{C}_{=}\mathrm{P}$.

## Expansion

The number of isomorphisms between two graphs on $n$ vertices equals $|\mathrm{Aut}(G)|$ when they are isomorphic and $0$ otherwise. Using a nondeterministic computation that builds a strong generating set of the automorphism group along a stabilizer chain, the authors construct a GapP function whose value is a fixed polynomial-time computable multiple of the indicator of isomorphism. Languages with such gap functions (LWPP) are low for PP and $\mathrm{C}_{=}\mathrm{P}$ by closure properties of GapP.

Key unstated prerequisites needed before this node is ready for formalization:

- GapP functions and the class LWPP.
- Stabilizer chains of permutation groups and the orbit–stabilizer formula.

## Depends on

- [Graph isomorphism is in NP and coAM](graph-iso-in-np-coam.md)
- [Probabilistic polynomial time with unbounded error](../../complexity-classes/time-and-space-complexity-classes/pp.md)

## Proof depends on

- [Graph isomorphism is in NP and coAM](graph-iso-in-np-coam.md)
- [Probabilistic polynomial time with unbounded error](../../complexity-classes/time-and-space-complexity-classes/pp.md)

## Sources

- J. Köbler, U. Schöning and J. Torán, "Graph isomorphism is low for PP", Computational Complexity 2(4) (1992), 301–330, [doi:10.1007/BF01200427](https://doi.org/10.1007/BF01200427) (main theorem, stated in the abstract and Section 1).
