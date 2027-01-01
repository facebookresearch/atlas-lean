# Sum of a series after removing its initial terms

Let $G$ be an abelian topological group written additively, $f:\mathbb N\to G$ a sequence, $k\in\mathbb N$, and $s\in G$. The series $\sum_{n=0}^{\infty} f(n+k)$ sums to $s-\sum_{n<k} f(n)$ if and only if $\sum_{n=0}^{\infty} f(n)$ sums to $s$. The two infinite sums are understood as limits of finite subsums directed by inclusion. For $k=0$ the finite sum is zero.

## Sources

Source: Mathlib, [`hasSum_nat_add_iff'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/NatInt.lean#L228 "hasSum_nat_add_iff'").
