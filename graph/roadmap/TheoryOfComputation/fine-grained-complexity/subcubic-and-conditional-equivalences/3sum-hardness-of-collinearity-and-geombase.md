# Gajentaan–Overmars 3SUM-hardness of GeomBase and point collinearity

3SUM fine-grained $(n^2, n^2)$-reduces to GeomBase (three points on three horizontal lines lying on a non-horizontal line) and to testing whether $n$ planar points are in general position, initiating the class of 3SUM-hard geometric problems.

## Statement

Let $n \ge 3$. Under the 3SUM Hypothesis (no $O(n^{2 - \varepsilon})$ algorithm for deciding whether $S \subseteq \{-n^4, \dots, n^4\}$ of size $n$ contains $a, b, c \in S$ with $a + b + c = 0$), neither of the following problems admits an $O(n^{2 - \varepsilon})$-time algorithm for any $\varepsilon > 0$:

1. *GeomBase*: given $n$ integer points lying on the three horizontal lines $y = 0$, $y = 1$, and $y = 2$, decide whether there exist three points lying on a *non-horizontal* line (equivalently, one point on each of $y = 0$, $y = 1$, and $y = 2$ that are collinear);
2. *General Position (3-Collinear)*: given $n$ points in $\mathbb{Z}^2$, decide whether any three distinct points are collinear.

## Proof

Given a 3SUM instance $S = \{s_1, \dots, s_n\} \subset \mathbb{Z}$ (distinct integers; first deduplicate in $O(n \log n)$ time and handle repeated-element solutions in $O(n \log n)$ time), for GeomBase construct $3n$ planar points on three horizontal lines:

$$
P_0 = \{(2 s_i, 0) : i \in [n]\}, \qquad P_1 = \{(-s_i, 1) : i \in [n]\}, \qquad P_2 = \{(2 s_i, 2) : i \in [n]\}.
$$

For three points $(2a, 0) \in P_0$, $(-c, 1) \in P_1$, and $(2b, 2) \in P_2$, the midpoint of $(2a, 0)$ and $(2b, 2)$ is $(a + b, 1)$, so they are collinear if and only if $a + b = -c$, i.e. $a + b + c = 0$. For General Position, map each $s_i \in S$ to the point $(s_i, s_i^3)$ on the cubic curve $y = x^3$: for distinct $a, b, c \in S$, the $3 \times 3$ homogeneous collinearity determinant equals

$$
\det \begin{pmatrix} 1 & a & a^3 \\ 1 & b & b^3 \\ 1 & c & c^3 \end{pmatrix} = (b - a)(c - a)(c - b)(a + b + c),
$$

which vanishes if and only if $a + b + c = 0$.

## Depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)

## Proof depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)

## Sources

- A. Gajentaan and M. H. Overmars, "On a class of $O(n^2)$ problems in computational geometry", *Computational Geometry* 5(3):165–185, 1995, Theorem 3.1, [https://doi.org/10.1016/0925-7721(95)00022-2](https://doi.org/10.1016/0925-7721(95)00022-2).
