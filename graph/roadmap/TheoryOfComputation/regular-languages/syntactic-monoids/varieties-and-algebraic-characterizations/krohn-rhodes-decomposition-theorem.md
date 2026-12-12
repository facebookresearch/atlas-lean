# Krohn–Rhodes decomposition theorem

Let $U_2 = \{1, a, b\}$ be the monoid with $aa = ba = a$ and $ab = bb = b$ ([the monoid $U_2$](krohn-rhodes-decomposition/the-monoid-u2.md)). Every finite monoid $M$ divides the monoid $W$ of a wreath product of transformation monoids

$$(X_1, M_1) \wr \cdots \wr (X_n, M_n) \qquad (n \ge 0)$$

in which each factor $(X_i, M_i)$ is either $(\{a, b\}, U_2)$, with $a$ and $b$ acting on $\{a, b\}$ as the constant maps, or $(G, G)$ for a [simple group](../../../../GroupTheory/group-basics/simple-group.md) $G$ with at least two elements that divides $M$, acting on itself by right multiplication (Krohn and Rhodes). That $M$ divides $W$ means that $M$ is the image of a submonoid of $W$ under a surjective monoid homomorphism; transformation monoids, the iterated wreath product (for $n = 0$ the trivial transformation monoid $(\{1\}, \{1\})$) and division are as in [Transformation monoids, wreath products and strong division](krohn-rhodes-decomposition/transformation-monoids-and-strong-division.md). For finite [aperiodic monoids](aperiodic-finite-monoids.md), see [Krohn–Rhodes theorem for aperiodic monoids](krohn-rhodes-theorem-for-aperiodic-monoids.md).

## Depends on

- [Transformation monoids, wreath products and strong division](krohn-rhodes-decomposition/transformation-monoids-and-strong-division.md)
- [The monoid $U_2$](krohn-rhodes-decomposition/the-monoid-u2.md)
- [Simple group](../../../../GroupTheory/group-basics/simple-group.md)

## Proof depends on

- [Krohn–Rhodes theorem for transformation monoids](krohn-rhodes-decomposition/krohn-rhodes-theorem-for-transformation-monoids.md), applied to $(M, M)$, a strong division of transformation monoids giving a division of their monoids

## Sources

- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77, <https://doi.org/10.3233/FI-2012-669>, cited by the numbering of the authors' version arXiv:1111.1585v1, <https://arxiv.org/abs/1111.1585v1>: Theorem 4.1 for the finite transformation monoid $(M, M)$ of Section 2.1, with Section 2.3 (a strong division $(X, M) \prec (Y, N)$ gives a division of $M$ by $N$); the theorem is attributed there to K. Krohn and J. Rhodes, "Algebraic theory of machines. I. Prime decomposition theorem for finite semigroups and machines", *Transactions of the American Mathematical Society* 116 (1965), 450–464.
- J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746, author's copy <https://www.irif.fr/~jep/PDF/HandBook.pdf>: Section 6.3, the definition of $U_2$ and Theorem 6.6, item (4), "Every monoid divides a wreath product of groups and copies of $U_2$", with its attribution to Krohn and Rhodes.
