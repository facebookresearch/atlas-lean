# Wang tiles computably emulate Turing machines

Every Turing machine has a computably constructed finite set of Wang squares whose valid rows evolve exactly as the machine's configurations, so valid tilings from an initial row are precisely its space-time computation diagrams.

Let a machine $M$ have tape alphabet $\Sigma$, blank symbol $0$ and state set $Q$. A valid configuration is encoded by a bi-infinite sequence over $\Sigma\sqcup(\Sigma\times Q)$: all but finitely many entries are $0$, and exactly one entry $(x,q)$ records the head position, scanned symbol and current state. A row of [Wang squares](../wang-tiles-and-valid-tilings.md) is valid when the colors on its lower edges encode such a configuration.

**Lemma (Yang, Lemma B.1).** From $M$ one can compute a finite Wang tileset $\mathcal M_M$ such that, whenever a valid row is followed below by another matching row, the lower row encodes a one-step successor configuration. Every permitted successor is realizable; for a nondeterministic machine this includes every possible next configuration. Consequently the valid tilings extending an initial row are exactly the space-time diagrams of computations of $M$, and every such diagram is realizable.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)

## Expansion

The edge colors carry tape symbols and symbol-state pairs, while local matching rules enforce one transition of the machine between adjacent rows. Iterating the local rule makes the vertical direction computation time.

The source states the lemma and the exact emulation property but gives no construction or proof, referring only to a textbook for an explicit construction without a section locator. A complete local tile construction and its two correspondence directions are still needed, so this page remains not ready.

## Sources

- Jed Yang, “Rectangular tileability and complementary tileability are undecidable”, *European Journal of Combinatorics* 41 (2014), pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008). Numbering of the version read, arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)): Appendix B, pp. 15–16, the configuration and emulation definitions immediately before Lemma B.1 and Lemma B.1 itself.
