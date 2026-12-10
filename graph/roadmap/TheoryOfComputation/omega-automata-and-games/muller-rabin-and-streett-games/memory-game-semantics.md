# Memory Game Semantics

The interface of a colored qualitative game. The fields from `playFrom` to `oneState` refer
to the given arena, its legal histories and its actual condition; neither regions nor winners
are inputs. The fields `positional`, `biPositional`, `bounded` and `memoryOne` do not mention
the arena: they characterize the objective `Ω` across all arenas with finitely many vertices
and edges and all their colorings.
