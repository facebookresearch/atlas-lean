# Second-order lower bound on hash-image coverage

Let $S$ contain $t$ distinct inputs and let $y$ be a fixed member of a finite output alphabet
of size $q>0$. A uniformly drawn seed from a nonempty finite set selects a hash. Suppose every
input hashes uniformly marginally and every two distinct inputs hash uniformly as an ordered
pair. The probability of hitting $y$ on $S$ is at least $t/q-t(t-1)/(2q^2)$ (rational
subtraction). No independence among triples is assumed.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §8.4, Claim 8.13.1 and its proof, p. 155, <https://theory.cs.princeton.edu/complexity/book.pdf>. For a set of $t\le 2^{k-1}$ bitstrings and an independent uniform $k$-bit target, the book gives hit probability at least $3t/(4\cdot2^k)$ and argues first for fixed targets. The bound $t/q-t(t-1)/(2q^2)$ with the exact unordered-pair count, arbitrary finite output alphabet and separately assumed uniform marginals is proved here.
