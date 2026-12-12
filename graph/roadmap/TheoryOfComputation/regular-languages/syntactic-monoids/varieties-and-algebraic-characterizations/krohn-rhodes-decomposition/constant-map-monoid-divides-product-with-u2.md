# The monoid of constant maps on $n + 1$ points divides a product with $U_2$

Let $n \ge 2$ and let $a_0, \dots, a_n$ be distinct. For a finite set $Y$, let $U_Y$ be the monoid of the constant maps on $Y$ and the identity, acting on $Y$ ([Adjoining the constant maps to a transformation monoid](closure-of-a-transformation-monoid-under-constants.md)). Then

$$(\{a_0, \dots, a_n\}, U_{\{a_0, \dots, a_n\}}) \prec (\{a_0, \dots, a_{n-1}\}, U_{\{a_0, \dots, a_{n-1}\}}) \times (\{a_0, a_n\}, U_{\{a_0, a_n\}}),$$

where $\times$ is the direct product and $\prec$ strong division of [transformation monoids](transformation-monoids-and-strong-division.md); the last factor is a copy of $(\{a, b\}, U_2)$, with $a_0$ and $a_n$ in the roles of $a$ and $b$, where $U_2$ is [the monoid $U_2$](the-monoid-u2.md).

## Depends on

- [Transformation monoids, wreath products and strong division](transformation-monoids-and-strong-division.md)
- [Adjoining the constant maps to a transformation monoid](closure-of-a-transformation-monoid-under-constants.md)
- [The monoid $U_2$](the-monoid-u2.md)

## Proof depends on

- [Covers of generators give a strong division](covers-of-generators-give-a-strong-division.md)

## Sources

- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77, <https://doi.org/10.3233/FI-2012-669>, cited by the numbering of the authors' version arXiv:1111.1585v1, <https://arxiv.org/abs/1111.1585v1>: Lemma 2.10, with its proof in Section 5 (the surjection $(a_k, a_\ell) \mapsto a_{\max(k, \ell)}$ and the covers $(\bar a_i, \bar a_0)$ of $\bar a_i$ for $i < n$ and $(\bar a_0, \bar a_n)$ of $\bar a_n$). The source writes $U_k$ for the monoid of the constant maps on a $k$-element set and the identity, which is the monoid $U_k$ of its Section 2.4 for $k \ge 2$; this page states the lemma for $n \ge 2$, where all three monoids are of that form.
