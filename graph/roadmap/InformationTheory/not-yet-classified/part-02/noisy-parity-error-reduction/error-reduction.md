# Noisy-check error reduction

Take finite sets of data bits and binary parity checks, each
bit participating in exactly $D\ge8$ checks. Suppose every set $S$ of at most $K$ bit indices
has at least $3D|S|/4$ checks containing exactly one member of $S$. Let $a$ be the initial
data error count and $b$ the number of observed checks differing from the true parity labels.
If $a(D+1)+b\le K$, any run flipping bits with a strict majority of unsatisfied incident
checks until no such bit remains ends with $e$ incorrect data bits satisfying $De\le4b$ and
$2e\le b$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §18.2, Algorithm 18.2.1 and Lemma 18.2.1, pp. 374–375. The lemma bounds residual errors by half the check errors for its code family; its proof derives 4b/D via unique neighbors. Here D≥8, the 3D/4 unique-neighbor bound through size K and a(D+1)+b≤K suffice for both estimates for every complete run.
