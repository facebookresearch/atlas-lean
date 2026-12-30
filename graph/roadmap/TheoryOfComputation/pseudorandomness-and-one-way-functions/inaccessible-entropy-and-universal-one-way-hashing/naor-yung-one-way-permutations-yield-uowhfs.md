# Naor–Yung: one-way permutations yield universal one-way hash functions

Let $f$ be a [one-way permutation family](../../complexity-classes/time-and-space-complexity-classes/is-one-way-permutation.md) on the $n$-bit strings. Naor and Yung claim that there exist a polynomial $p$ with natural-number coefficients and a single deterministic polynomial-time hash algorithm $H$ with the following properties (not read; unverified).

At each security parameter $n \in \mathbb{N}$, the key $k$ is drawn uniformly from the $p(n)$-bit strings by sampling $p(n)$ independent fair bits. Given the unary parameter $1^n$, the key $k$ and any finite bit string $x$, including the empty string, $H$ returns a digest $H_{n,k}(x)$ whose length depends only on $n$, not on the key or message.

The family is **target collision resistant** in the following sense. Fix any polynomial $q$ with natural-number coefficients and any pair of uniform polynomial-time algorithms $A$ and $B$. Both receive $1^n$ and the same tape $r$ of $q(n)$ independent fair bits. The first commits to $x = A(1^n,r)$ before seeing the key. The second also receives the independently sampled key $k$ and outputs $x' = B(1^n,k,r)$. The probability over $r$ and $k$ that $x' \ne x$ and $H_{n,k}(x') = H_{n,k}(x)$ is negligible in $n$: for every $c \in \mathbb{N}$ it is at most $1/n^c$ for all sufficiently large $n$.

## Remarks

The source's claims beyond the statement above. One step of the construction is $x \mapsto \pi_k(f(x))$, where $\pi_k$ drops one bit after a key-dependent invertible mixing (the original uses a pairwise-independent hash followed by truncation); a tree of such steps extends the domain (Naor and Yung, STOC 1989) (not read; unverified).

## Sources

- M. Naor and M. Yung, "Universal One-Way Hash Functions and their Cryptographic Applications", Proceedings of the 21st Annual ACM Symposium on Theory of Computing (STOC), 1989 (not read; unverified).
- O. Goldreich, "Foundations of Cryptography, Volume 2: Basic Applications", Cambridge University Press, 2004.
