# Probability of covering one specified hash value

For a finite seed set $K$, each seed selects a map $f_k:X\to Y$ into
an alphabet $Y$ with decidable equality. For a finite set $S\subseteq X$ and fixed $y\in Y$,
this is the fraction of seeds for which $y\in f_k(S)$, counting each seed once. This fraction
is zero for an empty seed set and a uniform-seed probability otherwise.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §8.4, Claim 8.13.1 and its proof, p. 155, <https://theory.cs.princeton.edu/complexity/book.pdf>. For a set of $t\le 2^{k-1}$ bitstrings and an independent uniform $k$-bit target, the book gives hit probability at least $3t/(4\cdot2^k)$ and argues first for fixed targets. The rational finite-seed density, including the zero convention for an empty seed set, is defined here.
