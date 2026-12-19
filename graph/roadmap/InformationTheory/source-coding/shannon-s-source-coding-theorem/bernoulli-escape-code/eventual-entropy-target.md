# Eventual expected rate at a prescribed entropy target

If $p\lt q\le1/2$ with $p$ a Bernoulli probability, choose the fixed cutoff halfway between
$p$ and $q$. For all sufficiently large $n$, the lossless encoder at the corresponding floor
radius has expected bits per input bit at most $H_2(q)$. Taking $q=p+\varepsilon$ gives the
increasing-branch form; no bound below one is asserted for fair bits by crossing $1/2$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10(2), p. 130, asks for eventual rate $H_2(p+\varepsilon)$. Here that target is proved under $p<p+\varepsilon\le1/2$ by a cutoff strictly between the two arguments.
