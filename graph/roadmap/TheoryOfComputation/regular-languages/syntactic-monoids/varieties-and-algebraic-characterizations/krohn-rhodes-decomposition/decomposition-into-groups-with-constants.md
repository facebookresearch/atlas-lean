# A finite transformation monoid divides a wreath product of groups with constants

Let $(X, M)$ be a finite [transformation monoid](transformation-monoids-and-strong-division.md). Then for some $n \ge 0$

$$(X, M) \prec \overline{(X_1, G_1)} \wr \cdots \wr \overline{(X_n, G_n)},$$

where each $(X_i, G_i)$ is a finite faithful transformation monoid with $|X_i| > 1$ whose monoid $G_i$ is a group dividing $M$. Here $\overline{(\,\cdot\,)}$ adjoins all [constant maps](closure-of-a-transformation-monoid-under-constants.md), $\wr$ is the iterated wreath product (for $n = 0$ the trivial transformation monoid $(\{1\}, \{1\})$) and $\prec$ is strong division. The source states this for every transformation monoid $(X, M)$ with $M$ finite; this page states the case in which $X$ is finite as well.

## Depends on

- [Transformation monoids, wreath products and strong division](transformation-monoids-and-strong-division.md)
- [Adjoining the constant maps to a transformation monoid](closure-of-a-transformation-monoid-under-constants.md)

## Proof depends on

- [Decomposition of a transformation monoid along a local divisor](decomposition-along-a-local-divisor.md)
- [A local divisor divides its monoid](local-divisor-divides-its-monoid.md)
- [Basic strong divisions of transformation monoids](basic-strong-divisions-of-transformation-monoids.md)
- [Wreath products preserve strong division](wreath-product-preserves-strong-division.md)
- [The wreath product of transformation monoids is associative](wreath-product-of-transformation-monoids-is-associative.md)
- [Division and strong division are transitive](division-and-strong-division-are-transitive.md)

## Remarks

The source's claims beyond the statement above. "Moreover, the number $n$ can be chosen such that $|G_1| + \cdots + |G_n| < 2^{|M|}$." (Corollary 3.2.)

## Sources

- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77, <https://doi.org/10.3233/FI-2012-669>, cited by the numbering of the authors' version arXiv:1111.1585v1, <https://arxiv.org/abs/1111.1585v1>: Corollary 3.2 and its proof (reduction to a faithful transformation monoid by Example 2.4, induction on $|M|$ through Theorem 3.1 at a non-unit generator $c$ of a minimal generating set, with $|M_c| < |M|$ and $|N| < |M|$; the empty wreath product by Remark 2.2), and the proof of Corollary 4.2 (for a faithful $(X, M)$, the sets of this decomposition satisfy $|X_i| \le |X| + |M|(|M| - 1)/2$, so each $X_i$ is finite).
