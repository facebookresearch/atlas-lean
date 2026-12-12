# Wang tiles computably emulate Turing machines

Every Turing machine has a computably constructed finite set of Wang squares whose valid rows evolve exactly as the machine's configurations, so valid tilings from an initial row are precisely its space-time computation diagrams.

Let a machine $M$ have tape alphabet $\Sigma$, blank symbol $0$ and state set $Q$. A valid configuration is encoded by a bi-infinite sequence over $\Sigma\sqcup(\Sigma\times Q)$: all but finitely many entries are $0$, and exactly one entry $(x,q)$ records the head position, scanned symbol and current state. A row of [Wang squares](../wang-tiles-and-valid-tilings.md) is valid when the colors on its lower edges encode such a configuration.

**Lemma (Yang, Lemma B.1).** From $M$ one can compute a finite Wang tileset $\mathcal M_M$ such that, whenever a valid row is followed below by another matching row, the lower row encodes a one-step successor configuration. Every permitted successor is realizable; for a nondeterministic machine this includes every possible next configuration. Consequently the valid tilings extending an initial row are exactly the space-time diagrams of computations of $M$, and every such diagram is realizable.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Expansion

The edge colors carry tape symbols and symbol-state pairs. For each transition $\delta(a,q)=(a',q',L)$ or $(a',q',R)$, a machine tile writes $a'$ below the old head position and places a compound horizontal color that forces the neighboring tile to carry $(c,q')$ below, moving the head one cell left or right; away from the head, transmission tiles copy tape symbols unchanged. The local matching rules prevent any other compound state color. For a nondeterministic machine, the construction includes the corresponding tiles for every permitted transition, so every successor configuration and only a successor configuration can occur in the next row.

## Sources

- Jed Yang, “Rectangular tileability and complementary tileability are undecidable”, *European Journal of Combinatorics* 41 (2014), pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008). Numbering of the version read, arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)): Appendix B, pp. 15–16, the configuration and emulation definitions immediately before Lemma B.1 and Lemma B.1 itself.
- Jed Chang-Chun Yang, “Computational Complexity and Decidability of Tileability”, PhD dissertation, University of California, Los Angeles, 2013 ([UCLA eScholarship](https://escholarship.org/uc/item/2dw315h3)): Chapter 6, Section 6.1, Lemma 6.1.1 and its proof, pp. 95–97, including Figure 6.1 (the local machine tiles) and the final paragraph of the proof (one tile family for each nondeterministic transition).
