# Adjoining the constant maps to a transformation monoid

For a nonempty set $X$, let $T(X)$ be the monoid of all maps $X \to X$, acting on the right of $X$ by $x \cdot f = f(x)$, with the product $fg$ that applies $f$ first and then $g$. For $x \in X$ let $\bar x \in T(X)$ be the constant map onto $x$, so that $y \cdot \bar x = x$ for all $y \in X$, and let $\bar X = \{\bar x : x \in X\}$.

- $U_X = \bar X \cup \{1\}$ is a submonoid of $T(X)$, and $(X, U_X)$ is a faithful [transformation monoid](transformation-monoids-and-strong-division.md). For $X = \{a, b\}$, with $\bar a$ and $\bar b$ in the roles of $a$ and $b$, it is $(\{a, b\}, U_2)$, where $U_2$ is [the monoid $U_2$](the-monoid-u2.md).
- Let $(X, M)$ be a faithful transformation monoid, and identify each $m \in M$ with the map $x \mapsto x \cdot m$ in $T(X)$. Since $m \bar x = \bar x$ and $\bar x m = \overline{x \cdot m}$ for $m \in M$ and $x \in X$, the set $M \cup \bar X$ is a submonoid of $T(X)$. The faithful transformation monoid

    $$\overline{(X, M)} = (X, M \cup \bar X)$$

    is $(X, M)$ with all constant maps adjoined. If $|X| = 1$, then $M \cup \bar X = M = \{1\}$.

## Depends on

- [Transformation monoids, wreath products and strong division](transformation-monoids-and-strong-division.md)
- [The monoid $U_2$](the-monoid-u2.md)

## Sources

- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77, <https://doi.org/10.3233/FI-2012-669>, cited by the numbering of the authors' version arXiv:1111.1585v1, <https://arxiv.org/abs/1111.1585v1>: Section 2.1 (the monoid $T(X)$ acting on the right) and Section 2.4 (the constant maps $\bar x$, the transformation monoid $(X, U_X)$ and $U_X \cong U_n$ for $|X| = n \ge 2$, and the closure $\overline{(X, M)}$ of a faithful transformation monoid).
