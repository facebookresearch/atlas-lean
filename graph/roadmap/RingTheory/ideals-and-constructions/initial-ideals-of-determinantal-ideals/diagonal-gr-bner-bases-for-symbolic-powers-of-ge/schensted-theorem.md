# Schensted's theorem on insertion tableaux and increasing subsequences

Let $k\ge 1$ and $r=r_1,\dots,r_k$ be a sequence of integers, and let $\mathrm{Ins}(r)$ be the standard tableau determined by the iterated insertions of the $r_i$. A subsequence $v$ of $r$ is determined by a subset $U$ of $\{1,\dots,k\}$: if $U=\{i_1,\dots,i_t\}$ with $i_1<\cdots<i_t$ then $v=v(U,r)=r_{i_1},\dots,r_{i_t}$. The length of $v$ is the cardinality of $U$.

The length of the first row of $\mathrm{Ins}(r)$ is the length of the longest increasing subsequence of $r$. An increasing subsequence of length $t$ is written $r_{i_1}<\cdots<r_{i_t}$ with $i_1<\cdots<i_t$. The empty set $U=\emptyset$ gives the empty subsequence of length $0$.

## Depends on

(none)

## Proof depends on

(none)

## Expansion

- Define: The insertion tableau $\mathrm{Ins}(r)$ as the standard tableau determined by the iterated insertions of the $r_i$ (Bruns and Conca, §4).
- Define: An increasing subsequence of $r$ and the longest such, where a subsequence $v(U,r)=r_{i_1},\dots,r_{i_t}$ for $U=\{i_1,\dots,i_t\}\subseteq\{1,\dots,k\}$ has length $t=|U|$, and increasing means $r_{i_1}<\cdots<r_{i_t}$ (Bruns and Conca, §4, Theorem 4.8; §5, proof of Theorem 5.3).
- Prove: The length of the first row of $\mathrm{Ins}(r)$ is the length of the longest increasing subsequence of $r$ (Bruns and Conca, §4, Theorem 4.8).

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §4, Theorem 4.8 (Schensted) and the definitions of subsequence and insertion tableau there; §5, proof of Theorem 5.3 for the strict inequality in an increasing subsequence. Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
