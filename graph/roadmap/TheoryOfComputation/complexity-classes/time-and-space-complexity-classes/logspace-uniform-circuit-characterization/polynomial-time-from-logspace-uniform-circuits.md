# Polynomial-time decision from logspace-uniform circuits

Let $(C_n)_{n\ge 0}$ be an adjacency-matrix logspace-uniform family of
polynomial-size single-output Boolean circuits with $n$ inputs for $C_n$.
If $C_n(x)=1$ exactly when $x\in L$ for every $x$ of length $n$, then
$L\in\mathsf P_{\mathrm{AB}}$ in the textbook model.

## Proof sketch

On input $x$, compute $n=|x|$. For $j=1,2,\ldots$, run the position-in-range
and bit decision tests on $(1^n,j)$. Stop at the first out-of-range
position. Each test is a language decision in logarithmic space, hence in
polynomial time by the textbook time-versus-space bound. The description
has polynomial length, so there are polynomially many tests, each on an
input of length polynomial in $n$. The deciding machine records their
Boolean answers on its own tapes, producing the explicit description in
polynomial time. It then evaluates the circuit on $x$. The query deciders
need not emit a whole description on an uncharged output tape.

## Depends on

- [Adjacency-matrix logspace uniformity](matrix-uniform-circuit-family.md)
- [Polynomial time in the textbook multitape model](textbook-multitape-polynomial-time.md)

## Proof depends on

- [Polynomial-time evaluation of a matrix-described circuit](matrix-circuit-evaluation-in-polynomial-time.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009),
  p. 112, the paragraph after Definition 6.14 and the converse of Theorem 6.15;
  [Chapter 4](https://doi.org/10.1017/CBO9780511804090.007), Theorem 4.2
  (time versus space) and Definition 4.16 (bit and length tests);
  [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  Theorem 4.3, Definition 4.14, and Theorem 6.7.
