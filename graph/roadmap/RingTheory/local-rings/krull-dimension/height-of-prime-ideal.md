# Height of a prime ideal

Let $R$ be a commutative ring with identity and let $\mathfrak p$ be a prime ideal of $R$. The *height* of $\mathfrak p$, written $\operatorname{ht}(\mathfrak p)$, is the supremum of the integers $r \ge 0$ for which $R$ has a chain of prime ideals

$$
\mathfrak p_0 \subsetneq \mathfrak p_1 \subsetneq \cdots \subsetneq \mathfrak p_r = \mathfrak p
$$

ending at $\mathfrak p$. The chain consisting of $\mathfrak p$ alone has length $0$, so $\operatorname{ht}(\mathfrak p) \ge 0$, and $\operatorname{ht}(\mathfrak p) = \infty$ when such chains exist of every length. A prime ideal of height $h$ is called a height-$h$ prime.

## Depends on

- [Ideal of a ring](../../commutative-rings/ideal.md)

## Remarks

- Altman and Kleiman note that the height of $\mathfrak p$ is the Krull dimension of the localization $R_{\mathfrak p}$; see [The height of a prime ideal of a commutative ring equals the Krull dimension of the localization at it](../height-equals-dimension-localization.md). The Stacks Project takes this as its definition of the height (Definition 10.60.3, Tag 00KF).
- Gathmann calls the same number the codimension of $\mathfrak p$ and also writes $\operatorname{codim} \mathfrak p$.
- Mathlib's [Ideal.height](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Height.lean#L35 "Ideal.height") is defined for every ideal of a commutative ring, as the infimum of the heights of the prime ideals minimal over it, so it defines more than this page; for a prime ideal it is the supremum above.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, author-hosted at https://web.mit.edu/18.705/www/13Ed.pdf, Section 21 (Dimension), (21.7) (Height), including formula (21.7.1).
- Andreas Gathmann, *Commutative Algebra*, class notes, TU Kaiserslautern, 2013/14, https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf, Chapter 11 (Dimension), Definition 11.1 (b) and the convention following Definition 11.1.
- The Stacks Project, version 58aa526 (9 December 2026), Section 10.60 (Dimension), Definition 10.60.3, <https://stacks.math.columbia.edu/tag/00KF>.
