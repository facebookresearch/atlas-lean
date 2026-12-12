# Maximum number of halving lines of a planar point set

Let $h(n)$ be the largest number of halving lines spanned by an even number $n$ of points in general position in the plane. For all sufficiently large even $n$ the cited classical bounds give $n e^{c\sqrt{\log n}} \le h(n) \le C n^{4/3}$ with absolute constants $c, C > 0$. What is the true order of $h(n)$, and in particular is it true that $h(n) = O(n^{1+\varepsilon})$ holds for every $\varepsilon > 0$?

Let $n \ge 2$ be even and let $P \subset \mathbb{R}^2$ be a set of $n$ points with no three on a line. A *halving line* of $P$ is a line through two points of $P$ such that each of the two open half-planes it bounds contains exactly $(n-2)/2$ points of $P$. Let

$$
h(n) = \max\{\text{number of halving lines of } P : P \subset \mathbb{R}^2,\ |P| = n,\ \text{no three points of } P \text{ collinear}\}.
$$

More generally, for $1 \le k \le n - 1$ a *$k$-set* of $P$ is a subset $S \subseteq P$ with $|S| = k$ that can be separated from $P \setminus S$ by a line, and $e_k(n)$ is the maximum number of $k$-sets over such $P$.

**Known bounds.** There are absolute constants $c, C > 0$ such that for all sufficiently large even $n$,

$$
n\, e^{c\sqrt{\ln n}} \le h(n) \le C\, n^{4/3},
$$

and $e_k(n) = O(n k^{1/3})$ for all $1 \le k \le n/2$.

**Open question.** Determine the order of growth of $h(n)$; in particular decide whether $h(n) = O(n^{1+\varepsilon})$ for every fixed $\varepsilon > 0$, a possibility discussed since Erdős, Lovász, Simmons and Straus. A weaker question is to determine $\limsup \log h(n)/\log n$ over even $n$, which lies in $[1, 4/3]$ and may be an intermediate exponent.

## Depends on

- [Lines determined by a finite planar point set](../../part-03/lower-bound-for-the-number-of-connecting-lines/connecting-lines.md)

## Proof depends on

None.

## What would settle it

Matching upper and lower bounds on $h(n)$ up to factors $n^{o(1)}$ settle the exponent question. A construction of point sets with $n^{4/3 - o(1)}$ halving lines shows that the exponent $4/3$ is the truth, while an upper bound $O(n^{1+\varepsilon})$ for every $\varepsilon > 0$ confirms the near-linear behaviour. A power-saving improvement of the upper exponent, such as the one stated on [Power-saving bound for planar halving pairs](../../power-saving-planar-halving-and-level-switches.md), would, if established, exclude the exponent $4/3$: with $\varepsilon$ below its saving, $h(n) \ge n^{4/3 - \varepsilon}$ could hold for only finitely many even $n$. It would narrow the gap without settling the question.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Dey proved the upper bound $O(n^{4/3})$ for halving lines and $O(nk^{1/3})$ for $k$-sets using the crossing lemma, improving the $O(n^{3/2})$ bound of Erdős, Lovász, Simmons and Straus. Tóth constructed point sets with $n e^{\Omega(\sqrt{\log n})}$ halving lines, improving earlier $\Omega(n \log n)$ constructions.

## Sources

- T. K. Dey, "Improved bounds for planar $k$-sets and related problems", *Discrete & Computational Geometry* 19 (1998), 373–382, https://doi.org/10.1007/PL00009354.
- G. Tóth, "Point sets with many $k$-sets", *Discrete & Computational Geometry* 26 (2001).
- P. Erdős, L. Lovász, A. Simmons and E. G. Straus, "Dissection graphs of planar point sets", in *A Survey of Combinatorial Theory*, North-Holland, 1973.
- P. Brass, W. Moser and J. Pach, *Research Problems in Discrete Geometry*, Springer, 2005.
