# Unique translate into the fundamental parallelepiped

Let $K$ be a normed field that is a linearly ordered field with a floor function (such as
$\mathbb{R}$ or $\mathbb{Q}$), let $E$ be a normed vector space over $K$, and let
$b = (b_i)_{i \in \iota}$ be a finite basis of $E$ over $K$. Let

$$\Lambda = \Big\{ \sum_{i \in \iota} n_i b_i : n_i \in \mathbb{Z} \Big\}$$

be the $\mathbb{Z}$-span of $b$ and $P(b)$ its
[fundamental parallelepiped](fundamental-parallelepiped.md), the vectors whose coordinates in $b$
all lie in $[0, 1)$. Then for every $x \in E$ there is exactly one $v \in \Lambda$ with
$v + x \in P(b)$.

Equivalently, the translates $v + P(b)$, $v \in \Lambda$, are pairwise disjoint and cover $E$.

## Sources

- O. Regev, *Lattices in Computer Science*, Tel Aviv University, Fall 2004, Lecture 1
  ("Introduction"), the remark after Definition 3 (the translates of $P(B)$ by the lattice points
  tile the span of the lattice).
