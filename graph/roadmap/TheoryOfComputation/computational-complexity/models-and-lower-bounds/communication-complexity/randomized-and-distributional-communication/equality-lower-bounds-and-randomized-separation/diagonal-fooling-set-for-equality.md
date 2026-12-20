# Diagonal fooling set for equality

For every integer $n \ge 0$, the diagonal $S_n = \{(x, x) : x \in \{0,1\}^n\}$ is a $1$-fooling set of size $2^n$ for $\mathrm{EQ}_n$, so every cover of $\mathrm{EQ}_n^{-1}(1)$ by monochromatic-$1$ rectangles has at least $2^n$ rectangles.

## Statement

For every $n \in \mathbb{N}$, define the diagonal set

$$
S_n = \{(x, x) : x \in \{0,1\}^n\} \subseteq \{0,1\}^n \times \{0,1\}^n.
$$

Then $|S_n| = 2^n$ and $S_n$ is a $1$-fooling set for $\mathrm{EQ}_n$. Consequently, every cover of $\mathrm{EQ}_n^{-1}(1)$ by monochromatic-$1$ rectangles has size at least $2^n$.

## Proof

The map $x \mapsto (x, x)$ is a bijection from $\{0,1\}^n$ onto $S_n$, so $|S_n| = 2^n$. For every $(x, x) \in S_n$, $\mathrm{EQ}_n(x, x) = 1$. For any two distinct elements $(x, x), (y, y) \in S_n$, we have $x \ne y$, so both off-diagonal cross-pairs satisfy $\mathrm{EQ}_n(x, y) = 0 \ne 1$ and $\mathrm{EQ}_n(y, x) = 0 \ne 1$. Thus $S_n$ is a $1$-fooling set of cardinality $2^n$. No monochromatic-$1$ rectangle contains two distinct elements of $S_n$, since it would then contain an off-diagonal cross-pair; hence a cover by such rectangles has at least $|S_n| = 2^n$ members.

## Expansion

Statement prerequisites:

- [Equality function](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/eq-fn.md)
- [Fooling set](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/is-fooling-set.md)

Proof prerequisites:

- [Equality function](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/eq-fn.md)
- [Fooling set](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/is-fooling-set.md)
- [Fooling-set bound on rectangle covers](../../rectangles-rank-and-deterministic-protocols/fooling-sets-and-rectangle-covers/fooling-card-le.md)

## Background

- [Lower bound for equality](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/lt-depth-of-computes-eq-fn.md): The diagonal argument for $D(\mathrm{EQ}_n) \ge n + 1$.
- [Deterministic communication complexity of equality](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/comm-complexity-eq-fn.md): $D(\mathrm{EQ}_n) = n + 1$ for $n \ge 1$.

## Sources

- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 1.3, [https://doi.org/10.1017/CBO9780511574948](https://doi.org/10.1017/CBO9780511574948).
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Section 13.2.1, [https://doi.org/10.1017/CBO9780511804090](https://doi.org/10.1017/CBO9780511804090).
