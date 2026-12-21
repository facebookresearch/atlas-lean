# Exact soft-decision list for polynomial evaluation words

Fix evaluation points $\alpha_i$ in a finite field, an integer $k\ge1$, nonnegative weights,
and $\varepsilon>0$. A finite integer oracle need only include all polynomials of degree below
$k$ that pass the rounded squared-score test; it may also return other polynomials. Filtering
recovers exactly those polynomials of degree below $k$ whose score along $P(\alpha_i)$ exceeds
$(1+\varepsilon)\sqrt{k-1}$ times the original weight norm. No interpolation algorithm,
distinctness of the evaluation points, or time bound is assumed for this reduction.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.4, Exercise 12.13(1)–(2), p. 269; the integer and slackened real list problems are posed for polynomial evaluations; here filtering a complete integer oracle recovers exactly the qualifying degree-<k polynomials without requiring distinct points or proving runtime.
