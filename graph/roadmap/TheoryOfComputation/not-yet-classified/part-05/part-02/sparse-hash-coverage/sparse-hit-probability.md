# A sparse set hits each target with probability at least three quarters of its load

In a uniformly seeded hash family on a domain with at least two elements, assume that distinct
inputs have uniform joint output on $Y^2$, where $q=|Y|>0$ is finite. For any $t$-element input
set $S$ with $2t\le q$ and any fixed $y\in Y$, the probability that some member of $S$ maps to
$y$ is at least $3t/(4q)$. The seed set is finite and nonempty; $S$ may be empty.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §8.4, Claim 8.13.1 and its proof, p. 155, <https://theory.cs.princeton.edu/complexity/book.pdf>. For a set of $t\le 2^{k-1}$ bitstrings and an independent uniform $k$-bit target, the book gives hit probability at least $3t/(4\cdot2^k)$ and argues first for fixed targets. The fixed-target bound for arbitrary output size $q$, deriving marginals from a nontrivial domain, is proved here.
