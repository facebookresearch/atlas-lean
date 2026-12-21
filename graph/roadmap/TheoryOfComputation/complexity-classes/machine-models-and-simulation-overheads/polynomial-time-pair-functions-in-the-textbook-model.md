# Polynomial-time functions on pairs run in textbook polynomial time

Let $R$ be a [polynomial-time computable](../the-classes-p-np-and-conp/is-poly-time.md) function from pairs of bitstrings to booleans, computed by a finite multi-stack machine on the [canonical bitstring encoding](../the-classes-p-np-and-conp/bit-encode.md) of the pair, as in the definition of BPP. Then a deterministic machine in Arora and Barak's [textbook multitape model](../time-and-space-complexity-classes/logspace-uniform-circuit-characterization/textbook-multitape-polynomial-time.md) decides, within a number of steps polynomial in the length of its input, the language of the canonical encodings of the pairs $(x, r)$ with $R(x, r)$ true, preserving the decision on every pair of bitstrings.

Moreover, for every polynomial $p$ with natural-number coefficients there is a polynomial $q$ such that, for every bitstring $x$, some single-output [Boolean circuit](../time-and-space-complexity-classes/logspace-uniform-circuit-characterization/matrix-encoded-boolean-circuit.md) with $p(|x|)$ inputs and size at most $q(|x|)$ computes $r \mapsto R(x, r)$ on $\{0,1\}^{p(|x|)}$.

## Depends on

- [Polynomial-time computable functions](../the-classes-p-np-and-conp/is-poly-time.md)
- [Encoding function of a bitstring encoding](../the-classes-p-np-and-conp/bit-encode.md)
- [Polynomial time in the textbook multitape model](../time-and-space-complexity-classes/logspace-uniform-circuit-characterization/textbook-multitape-polynomial-time.md)
- [Boolean circuits in the adjacency-matrix representation](../time-and-space-complexity-classes/logspace-uniform-circuit-characterization/matrix-encoded-boolean-circuit.md)

## Proof depends on

- [Logspace-uniform Boolean circuits characterize textbook polynomial time](../time-and-space-complexity-classes/logspace-uniform-circuit-characterization/logspace-uniform-circuits-characterize-p.md)

## Expansion

This page becomes ready once:

- A polynomial-overhead simulation of a finite multi-stack machine, started with the canonical encoding of its input on its input stack, by a deterministic textbook multitape machine that reads the same word on its read-only input tape and writes the decision as a single output bit (proof prerequisite; not yet stated)
- Fixing some inputs of a Boolean circuit to constants does not increase its size, so the circuit for the encoded pairs restricts to one in the bits of $r$ alone (proof prerequisite; not yet stated)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 2007-01-08, <https://theory.cs.princeton.edu/complexity/book.pdf>, §1.2, Definition 1.4 (computing a function and running time on the multitape model), p. 1.7, and Definition 1.20 (the class P): credited only for the textbook multitape model and its polynomial time. The statement is derived here.
