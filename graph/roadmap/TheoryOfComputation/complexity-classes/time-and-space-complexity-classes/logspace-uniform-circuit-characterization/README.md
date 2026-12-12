# Logspace-uniform Boolean circuits

A language of finite bitstrings belongs to polynomial time precisely when
its length-$n$ membership function is computed, for every $n$, by a
polynomial-size Boolean circuit with $n$ inputs and one output, and a
single logarithmic-work-space procedure on $1^n$ can answer queries about
the circuit's size, vertex labels, and wires. The polynomial-time class
here uses the canonical finite multi-stack model and bitstring encodings.

## Idea

A regular tape-head schedule makes it possible to wire one small block per
step of a computation without knowing the input bits. Each block reads the
work-tape symbols from their previous writes. Conversely, uniformity lets
one generate the full circuit in polynomial time and then evaluate it.
The matrix queries do not require sorting a graph into gate order in
logarithmic space; the snapshot construction already gives such an order.

## Statements

- [Logspace-uniform Boolean circuits characterize P](logspace-uniform-circuits-characterize-p.md)
- [Boolean circuits in the adjacency-matrix representation](matrix-encoded-boolean-circuit.md)
- [Adjacency-matrix logspace uniformity](matrix-uniform-circuit-family.md)
- [Logspace conversion between matrix queries and serial gate lists](matrix-and-serial-circuit-uniformity.md)
- [Polynomial time in the textbook multitape model](textbook-multitape-polynomial-time.md)
- [Polynomial-time agreement of the textbook and multi-stack models](textbook-and-multi-stack-polynomial-time.md)
- [A logarithmic-space head schedule for quadratic oblivious simulation](logspace-head-schedule.md)
- [Logspace-uniform circuits from machine snapshots](logspace-uniform-snapshot-circuits.md)
- [Polynomial-time evaluation of a matrix-described circuit](matrix-circuit-evaluation-in-polynomial-time.md)
- [Polynomial-time decision from logspace-uniform circuits](polynomial-time-from-logspace-uniform-circuits.md)
- [Polynomial-size circuit descriptions as polynomial advice](polynomial-size-circuit-descriptions-as-advice.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009),
  §§6.1–6.3; [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  §6.1 and the proof of Theorem 6.11.
