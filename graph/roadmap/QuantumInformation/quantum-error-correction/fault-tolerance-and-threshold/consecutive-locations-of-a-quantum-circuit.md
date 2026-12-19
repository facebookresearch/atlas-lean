# Consecutive locations of a quantum circuit

Let $C$ be a [quantum circuit, as a schedule of locations](locations-of-a-quantum-circuit.md), with time steps $\mathrm{time}(i)$ and operations $\mathrm{op}(i)$. Two locations $i$ and $j$ of $C$ are *consecutive* if their time steps differ by exactly one, in either order, so that $\mathrm{time}(i) + 1 = \mathrm{time}(j)$ or $\mathrm{time}(j) + 1 = \mathrm{time}(i)$, and the supports of $\mathrm{op}(i)$ and $\mathrm{op}(j)$ share at least one wire. Two consecutive multiwire gates need not have the same support.

## Related topics

- [The consecutive-location relation is symmetric](symm.md)

## Sources

- D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557, Section 5.1, Definition 6 (consecutive locations).
