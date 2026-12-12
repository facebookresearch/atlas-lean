# Coverability of reset Petri nets is Ackermann-hard

Given a Petri net with reset arcs, an initial marking $M_0$ and a target marking $M$, deciding whether the net has a
reachable marking $M'$ with $M'\ge M$ pointwise is Ackermann-hard. Under the finite counter-machine encoding used by
the source, this means that no decision algorithm has a primitive-recursive worst-case running-time bound.

## Depends on

- [Reachability for Petri nets with two reset, transfer or doubling arcs is undecidable](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/decision-problems-for-nets-and-vass/extended-nets-and-affine-vass/reachability-with-two-reset-or-transfer-arcs.md)

## Proof depends on

None.

## Sources

- Philippe Schnoebelen, "Revisiting Ackermann-Hardness for Lossy Counter Machines and Reset Petri Nets", in *Mathematical Foundations of Computer Science 2010*, Lecture Notes in Computer Science 6281, pp. 616–628, 2010, doi:[10.1007/978-3-642-15155-2_54](https://doi.org/10.1007/978-3-642-15155-2_54): the introduction and Hardness Theorem (meaning and consequence of Ackermann-hardness), and Section 6, especially Theorem 6.2 and the reduction conclusion immediately after it (reset-net coverability).
