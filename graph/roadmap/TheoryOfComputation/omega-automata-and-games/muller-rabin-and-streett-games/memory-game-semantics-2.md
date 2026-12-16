# Arenas, strategies and memory structures

Interpret the colored multigraph as a
qualitative game, constructing the unique outcome of every strategy pair. A player's winning
region consists of the starts where some strategy wins on every consistent play. The
regions are disjoint. The trace reads *every* edge, in order, and executes arbitrary
memory policies via `MemoryGameSemantics.strategyOf`. One state is exactly dependence on
the last vertex. Across finite arenas, positionality upgrades a winner at its given start;
(bi-)positional determinacy additionally requires a winner everywhere. A bound of `m` states
in `DeterminedWithMemory` restricts only Eve. Its `onArena` lemma, like those for the positional
properties, returns witnesses on the actual finite arena, independently of its carrier universes.
No determinacy hypothesis is imposed here.
