# Polynomial-size circuit descriptions as polynomial advice

Let $(C_n)_{n\ge 0}$ be a family of single-output Boolean circuits, with $n$
inputs to $C_n$ and with their sizes bounded by a polynomial in $n$. Suppose
$C_n(x)=1$ exactly when the decision problem $L$ accepts $x$, for all bitstrings
$x$ of length $n$. Then $L$ is in the polynomial-advice class $\mathsf{P/poly}$
based on the canonical multi-stack polynomial-time model. No uniformity of
$(C_n)$ is required.

## Proof sketch

For length $n$, take the explicit description of $C_n$ as the advice word.
Its size field, labels, and adjacency matrix together have polynomial
length, since the number of vertices is polynomial. On a pair $(x,a)$,
decode its canonical pair framing, check that $a$ describes a circuit on
$|x|$ inputs, and evaluate that circuit on $x$; reject invalid advice.
Parsing the framing takes polynomial time in the encoded pair length, as
does the explicit circuit evaluator. The time-bounded machine comparison
with this pair encoding makes the evaluator a canonical polynomial-time
function on pairs. On the prescribed advice it agrees with $L$.

## Depends on

- [Polynomial time with polynomial advice](../ppoly.md)
- [Boolean circuits in the adjacency-matrix representation](matrix-encoded-boolean-circuit.md)

## Proof depends on

- [Polynomial-time evaluation of a matrix-described circuit](matrix-circuit-evaluation-in-polynomial-time.md)
- [Polynomial-time agreement of the textbook and multi-stack models](textbook-and-multi-stack-polynomial-time.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009),
  §6.3, p. 113 (the circuit-to-advice direction);
  [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  Definitions 6.3 and 6.9, and the first direction of Theorem 6.11.
