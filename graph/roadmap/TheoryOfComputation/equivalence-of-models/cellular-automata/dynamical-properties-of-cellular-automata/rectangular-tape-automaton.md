# Favereau and Salo's rectangular-tape automaton

For a Turing machine $M_e$ with finite alphabet $A$ and finite control states $Q$, Favereau and Salo's planar rule $G_e$ uses a finite product of tape symbols, machine states, tentacle states, particle states and colors. The machine and tape components have a blank option. The colors are the four red edge markers, white and green, and the local rule uses the von Neumann neighborhood. The blank background has white color and blank computational components. The machine's input is a natural number, encoded in unary; in the construction it is the length of the rectangular red loop divided by two.

The red markers prescribe the straight sections and corners of a rectangular tape. The local rules erase defective red and green regions. In the white and green areas, left- and right-moving particles can split to go around a red obstacle and rejoin on its far side. A collision of initialization particles installs a head at the start of a tape, and processing particles advance that head. The head follows the tape markers; when it needs more tape it can extend into a green tentacle, which grows east or turns north when the eastward extension encounters a red zone. A halt erases the head and red zone; the corresponding signal relays an off-loop halt back to the loop. These are the roles of the components in the rule given in §4.2 and Figure 3, not those of the separate [layer-coupled tiling construction](layer-coupled-tiling-construction.md).

## Depends on

- [Cellular automata on the integer lattice](../cellular-automata-on-z-d.md)

## Expansion

Specify the finite state sets and the complete local table, including each marker case and the priority of any overlapping particle, erasure and computation cases. The prose and Figure 3 give the main rules; a formal definition must account for all remaining neighborhood patterns without changing the intended behavior of the components.

## Sources

- T. Favereau and V. Salo, "Descriptive Complexity of Sensitivity of Cellular Automata", in *Cellular Automata and Discrete Complex Systems*, Springer, 2025, pp. 123–138, [doi:10.1007/978-3-032-01570-9_9](https://doi.org/10.1007/978-3-032-01570-9_9); read in [arXiv:2504.05012v2](https://arxiv.org/abs/2504.05012v2), §§2 and 4.2, Figure 3, and the opening of the proof of Lemma 9.
