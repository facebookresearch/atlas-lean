# Unique correction for the serialized code

Over a field $F$ with distinct evaluation points
$\alpha_1,\dots,\alpha_n$, represent symbols by distinct labels of $m>0$ bits. Suppose two
evaluation words of polynomials of degree below $k$ are each consistent with the same received
string up to $s$ windows of length $t$. Then the words coincide whenever $2B\lt \max\{n-k,0\}+1$
with $B=s(1+\lceil\max\{t-1,0\}/m\rceil)$. Their windows need not be the same.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107, for the binary burst-correction problem. This finite formulation and its conventions are used here, rather than asserted in the exercise.
