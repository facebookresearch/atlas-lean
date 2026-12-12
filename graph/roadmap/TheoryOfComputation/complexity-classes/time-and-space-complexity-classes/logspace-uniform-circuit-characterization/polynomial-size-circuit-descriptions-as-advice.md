# Polynomial-size circuit descriptions as polynomial advice

Let $(C_n)_{n\ge 0}$ be a family of single-output Boolean circuits with $n$
inputs to $C_n$ and with the number of vertices bounded by a polynomial in
$n$. Suppose $C_n(x)=1$ exactly when $x\in L$, for every bitstring $x$ of
length $n$. There are advice words $a_n$ of length polynomial in $n$ and a
single deterministic textbook multitape Turing machine that, on the pair
$(x,a_{|x|})$, decides whether $x\in L$ in time polynomial in $|x|$. No
uniformity of $(C_n)$ or computability of the advice sequence is required.

## Proof sketch

For length $n$, use the explicit adjacency-matrix description of $C_n$ as
$a_n$. Its size field, labels, and matrix together have polynomial length.
The machine evaluates that circuit on $x$ in time polynomial in the combined
length of the word and the description, hence in $n$ on the prescribed advice.

## Depends on

- [Boolean circuits in the adjacency-matrix representation](matrix-encoded-boolean-circuit.md)
- [Polynomial time in the textbook multitape model](textbook-multitape-polynomial-time.md)

## Proof depends on

- [Polynomial-time evaluation of a matrix-described circuit](matrix-circuit-evaluation-in-polynomial-time.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009),
  §6.3, p. 113 (the circuit-to-advice direction);
  [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  Definitions 6.3 and 6.9, and the first direction of Theorem 6.11.
