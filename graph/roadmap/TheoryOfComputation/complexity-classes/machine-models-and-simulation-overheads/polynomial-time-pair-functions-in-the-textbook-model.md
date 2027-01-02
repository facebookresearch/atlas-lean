# Polynomial-time functions on pairs run in textbook polynomial time

Let $R$ be a [polynomial-time computable](../the-classes-p-np-and-conp/is-poly-time.md) function from pairs of bitstrings to booleans, computed by a finite multi-stack machine on the [canonical bitstring encoding](../the-classes-p-np-and-conp/bit-encode.md) of the pair, as in the definition of BPP. Then a deterministic machine in Arora and Barak's [textbook multitape model](../time-and-space-complexity-classes/logspace-uniform-circuit-characterization/textbook-multitape-polynomial-time.md) decides, within a number of steps polynomial in the length of its input, the language of the canonical encodings of the pairs $(x, r)$ with $R(x, r)$ true, preserving the decision on every pair of bitstrings.

Moreover, for every polynomial $p$ with natural-number coefficients there is a polynomial $q$ such that, for every bitstring $x$, some single-output [Boolean circuit](../time-and-space-complexity-classes/logspace-uniform-circuit-characterization/matrix-encoded-boolean-circuit.md) with $p(|x|)$ inputs and size at most $q(|x|)$ computes $r \mapsto R(x, r)$ on $\{0,1\}^{p(|x|)}$.

## Depends on

- [Polynomial-time computable functions](../the-classes-p-np-and-conp/is-poly-time.md)
- [Encoding function of a bitstring encoding](../the-classes-p-np-and-conp/bit-encode.md)
- [Polynomial time in the textbook multitape model](../time-and-space-complexity-classes/logspace-uniform-circuit-characterization/textbook-multitape-polynomial-time.md)
- [Boolean circuits in the adjacency-matrix representation](../time-and-space-complexity-classes/logspace-uniform-circuit-characterization/matrix-encoded-boolean-circuit.md)

## Proof depends on

- [Logspace-uniform Boolean circuits characterize textbook polynomial time](../time-and-space-complexity-classes/logspace-uniform-circuit-characterization/logspace-uniform-circuits-characterize-p.md), for circuits of polynomial size
- [Textbook multitape machines simulate multi-stack machines with linear overhead](multi-stack-machines-run-on-textbook-multitape-machines.md)
- [The canonical encoding of a pair of bitstrings](../the-classes-p-np-and-conp/canonical-encoding-of-a-pair-of-bitstrings.md), for the words that are not encodings of pairs and for the positions of the bits of $r$
- [Fixing inputs of a Boolean circuit to constants](../time-and-space-complexity-classes/logspace-uniform-circuit-characterization/fixing-inputs-of-a-boolean-circuit.md), for the bits of $x$

## Expansion

The steps of the proof have pages, listed above. It remains to look for a published statement for this pair of models, or to state the result in Lean once the textbook model is there.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 2007-01-08, <https://theory.cs.princeton.edu/complexity/book.pdf>, §1.2, Definition 1.4 (computing a function and running time on the multitape model), p. 1.7, and Definition 1.20 (the class P): credited only for the textbook multitape model and its polynomial time. The statement is derived here.
