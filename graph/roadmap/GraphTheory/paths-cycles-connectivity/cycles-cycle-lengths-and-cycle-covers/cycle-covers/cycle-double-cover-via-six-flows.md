# Cycle double cover from the universal nowhere-zero six-flow statement

Assume that every finite bridgeless loopless multigraph admits an orientation and an integer flow $f$ with $0<|f(e)|<6$ on each edge $e$. Then every finite bridgeless loopless multigraph admits a cycle double cover.

The hypothesis supplies flows on every graph in the class, including cubic expansions that belong to the class. A cycle double cover is a finite list of circuits, with repetition allowed, in which each edge object belongs to exactly two list entries.

## Expansion

Formalize the implication by choosing a rotation system, applying the six-flow premise to the bridgeless expansion, reducing modulo eight, transferring to the elementary abelian group of order eight, and applying the cover prerequisite.

## Depends on

- [Circuits and double covers of finite loopless multigraphs](loopless-multigraph-circuit-cover.md)
- [Nowhere-zero group flows on loopless multigraphs](nowhere-zero-group-flows-on-multigraphs.md)

## Proof depends on

- [A bridgeless loopless multigraph admits a rotation system](rotation-system-of-bridgeless-loopless-multigraph.md)
- [The cubic expansion of a bridgeless loopless multigraph is bridgeless](bridgelessness-of-a-cubic-expansion.md)
- [A bounded nowhere-zero integer flow reduces to a nowhere-zero modular flow](modular-reduction-of-a-bounded-integer-flow.md)
- [The number of nowhere-zero flows depends only on the group order](nowhere-zero-flow-count-by-group-order.md)
- [Cycle double cover from a nowhere-zero flow on a cubic expansion](cycle-double-cover-from-eight-flow-on-expansion.md)

## Sources

- P. D. Seymour, *Nowhere-zero 6-flows*, J. Combin. Theory Ser. B 30 (1981), no. 2, 130–135 (not read; unverified), for the premise.
- R. Diestel, *Graph Theory*, 6th ed. (2025), Theorem 6.6.1 (not read; unverified), for the premise as stated there for multigraphs.
- The implication is derived here.
