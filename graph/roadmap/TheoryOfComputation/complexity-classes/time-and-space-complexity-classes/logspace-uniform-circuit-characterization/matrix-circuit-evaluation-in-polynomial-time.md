# Polynomial-time evaluation of a matrix-described circuit

There is a deterministic textbook multitape machine that takes a bitstring
$x$ and an explicit adjacency-matrix description of a single-output Boolean
circuit $C$ with $|x|$ inputs, and returns $C(x)$ in time polynomial in the
combined input length. The circuit need not be topologically numbered. The
machine can reject malformed descriptions in the same time bound.

## Proof sketch

Check that the size field is consistent with the available description
length before allocating space or scanning any matrix row. Check that the
labels have one vertex for each input position and exactly one output mark,
and that each vertex has the required fan-in. Mark the input and constant
vertices with their values. Repeatedly scan for vertices whose predecessors have values and
compute each such vertex's value from its gate kind. In an acyclic graph,
if any vertex is still unmarked, a vertex with no unmarked predecessor
exists. Thus at most as many productive passes as vertices are needed.
Reject if a pass makes no progress with unmarked vertices remaining;
otherwise return the designated output's value. Scans and the value table
cost only polynomial time, without assuming a logspace topological sort.

## Depends on

- [Boolean circuits in the adjacency-matrix representation](matrix-encoded-boolean-circuit.md)
- [Polynomial time in the textbook multitape model](textbook-multitape-polynomial-time.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009),
  §6.2 (uniformly generated circuits) and §6.7.2 (circuit evaluation);
  [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  Definition 6.1 and the membership direction of Theorem 6.27 for CIRCUIT-EVAL.
