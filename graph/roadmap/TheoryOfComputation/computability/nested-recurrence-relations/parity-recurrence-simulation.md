# The parity recurrence records each reverse tag step

Let $R$ be a reverse tag system with initial word of length $m\geq 1$, and let $B$, $\alpha$ and $c_0$ be its initialized parity recurrence, symbol code and table offset. Count the initial word as step zero. If step $i\geq 0$ exists and its word is $w_1\cdots w_k$, then at $N=c_0+2m+2i$ the even entry records its length and the preceding $k$ odd entries record its letters:

$$
B(N)=2k-2,\qquad
\bigl(B(N-2k+1),\ldots,B(N-1)\bigr)
=\bigl(\alpha(w_1),\ldots,\alpha(w_k)\bigr),
$$

where the indices on the left of the second equality increase by two.

## Depends on

- [Reverse tag systems](reverse-tag-system.md)
- [The parity recurrence initialized by a reverse tag system](initialized-parity-recurrence.md)
- [Symbol and ordered-pair codes for a reverse tag system](symbol-and-pair-codes.md)

## Sources

- M. Celaya and F. Ruskey, [*An Undecidable Nested Recurrence Relation*](https://doi.org/10.1007/978-3-642-30870-3_12), CiE 2012, pp. 107–117: [arXiv:1203.0586v1](https://arxiv.org/abs/1203.0586v1), §5, definition of computing a step, Theorem 2, and its induction starting at $c_0+2m$.
