# Exponential coordinate bound for minimal positive Diophantine solutions

Let $r\ge 1$ and $m\ge 0$ be integers, let $A=(a_{ij})\in\mathbb{Z}^{m\times r}$, and let $b=(b_i)\in\mathbb{Z}^m$. Consider the system $Ax=b$, $x_j\ge 1$ for every $j\in\{1,\ldots,r\}$. Define

$$
w=r+\sum_{i=1}^m |b_i|,\qquad c=\sum_{i=1}^m\sum_{j=1}^r |a_{ij}|,
$$

with empty sums equal to zero. For every componentwise-minimal natural solution $q$ of this system and every $j\in\{1,\ldots,r\}$,

$$
q_j\le (w+r)\exp(c/e),
$$

where $e=\exp(1)$.

## Depends on

- [Componentwise-minimal natural solution of an integer linear system](componentwise-minimal-natural-solution.md)

## Proof depends on

- [Determinant bound for minimal natural solutions of mixed linear systems](minor-bound-for-minimal-natural-solutions.md)
- [Exponential bound on integer matrix minors from the entry sum](exponential-bound-on-integer-matrix-minors.md)
- [Appending identity rows preserves an absolute minor bound](minor-bound-after-appending-identity-rows.md)

## Sources

- Artur Jeż, "Recompression: a simple and powerful technique for word equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3; Section 8, equations (5a)–(5b) and Lemma 36.
