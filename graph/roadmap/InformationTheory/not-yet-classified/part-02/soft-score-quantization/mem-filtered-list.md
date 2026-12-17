# Exact recovery from a complete integer oracle

Let $E$ assign a word of length $n$ over a finite alphabet to each candidate message, subject to
an admissibility predicate. Fix $k\ge1$, $\varepsilon>0$ and nonnegative real weights of norm
$W$. Assume that on the converted integer table $u$ the finite oracle list includes each
admissible $m$ with integer score squared greater than $(k-1)\sum_{i,a}u_{i,a}^2$. Then the
filtered list contains exactly the admissible messages with original score strictly above
$(1+\varepsilon)\sqrt{k-1}\,W$. Extra oracle outputs are allowed; at $W=0$ no word qualifies.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.4, Exercise 12.13(1)–(2), p. 269; the integer and slackened real list problems are posed for polynomial evaluations; here a complete integer list, even with extra outputs, suffices for exact recovery for arbitrary word maps; W=0 gives an empty list.
