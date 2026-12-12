# Polynomial-time decision from logspace-uniform circuits

Let $(C_n)_{n\ge 0}$ be an adjacency-matrix logspace-uniform family of
polynomial-size single-output Boolean circuits with $n$ inputs for $C_n$.
If $C_n(x)=1$ exactly when $x\in L$ for every $x$ of length $n$, then
$L\in\mathsf P_{\mathrm{AB}}$ in the textbook model.

## Proof sketch

On input $x$, compute $n=|x|$ and supply $1^n$ to the description queries.
A halting deterministic logarithmic-space query has only polynomially many
readable configurations: the finite state, the bounded read-only input head,
and the work tape contents and head positions. A repeated readable
configuration before halt would preclude halting. Output already emitted
is not available to the query as memory. Alternatively, use the description
bit and end-of-description tests, which only have to decide predicates.
The number of label and matrix entries is polynomial, so enumerate them to
write an explicit description in polynomial time and then evaluate it on $x$.

## Depends on

- [Adjacency-matrix logspace uniformity](matrix-uniform-circuit-family.md)
- [Polynomial time in the textbook multitape model](textbook-multitape-polynomial-time.md)

## Proof depends on

- [Polynomial-time evaluation of a matrix-described circuit](matrix-circuit-evaluation-in-polynomial-time.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009),
  p. 112, the paragraph after Definition 6.14 and the converse of Theorem 6.15;
  [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  Theorem 4.3 (time versus space), Definition 4.14, and Theorem 6.7.
