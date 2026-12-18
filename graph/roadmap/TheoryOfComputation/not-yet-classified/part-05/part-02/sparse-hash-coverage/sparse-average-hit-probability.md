# Sparse coverage for an independent uniform target

Let a uniformly random seed from
a nonempty finite set select a map on a domain with at least two points. Assume every pair
of distinct inputs has uniform joint output in a finite $q$-element alphabet, $q>0$, with
decidable equality. If an input set has $t$ members and $2t\le q$, then the mean hit
probability over an independently uniform target is at least $3t/(4q)$.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §8.4, Claim 8.13.1 and its proof, p. 155, <https://theory.cs.princeton.edu/complexity/book.pdf>. For a set of $t\le 2^{k-1}$ bitstrings and an independent uniform $k$-bit target, the book gives hit probability at least $3t/(4\cdot2^k)$ and argues first for fixed targets. The averaged bound for arbitrary finite output alphabets of size $q$ rather than $k$-bit targets is proved here.
