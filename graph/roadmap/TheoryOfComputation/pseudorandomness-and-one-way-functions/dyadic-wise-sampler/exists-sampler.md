# Dyadically biased independence from a short uniform seed

For natural $n,t,b$, put $m=\max(b,\lceil\log_2 n\rceil)$, using height zero for $n=0$.
A generator on exactly $mt$ independent fair bits produces $n$ bits with one-probability
$p=2^{-b}$ and the product law on every set of at most $t$ distinct labels. For $b>0$ use the
field of order $2^m$ and a subset of size $2^{m-b}$; at $b=0$ all outputs can simply be true.
No time bound is asserted for choosing the label, seed and field representations.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.14(4), pp. 106–107; The exercise asks for a budget of t(1+max(log₂(1/p),log₂ n)) fair bits at dyadic p≤1/2. Here exactly t max(b,⌈log₂ n⌉) bits suffice for p=2^(−b), with separate all-true output at b=0; no implementation time is established.
