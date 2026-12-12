# Mordell–Weil rank of an elliptic curve

For an elliptic curve $E$ over a field $K$, the Mordell–Weil rank $\operatorname{rk} E(K)$ is the dimension over $\mathbb{Q}$ of the group $E(K)$ of $K$-rational points tensored with $\mathbb{Q}$.

Let $K$ be a field and let $E$ be an elliptic curve over $K$ given by a Weierstrass equation

$$
y^2 + a_1 x y + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6 , \qquad a_1, a_2, a_3, a_4, a_6 \in K ,
$$

with nonzero discriminant. The set $E(K)$ of the points of $E$ with coordinates in $K$, together with the point at infinity $O$, is an abelian group, written additively, under the chord-and-tangent law with identity $O$. The *Mordell–Weil rank* of $E$ over $K$ is the dimension of the $\mathbb{Q}$-vector space $\mathbb{Q} \otimes_{\mathbb{Z}} E(K)$, with $\mathbb{Q}$ acting on the left factor,

$$
\operatorname{rk} E(K) = \dim_{\mathbb{Q}} \bigl( \mathbb{Q} \otimes_{\mathbb{Z}} E(K) \bigr) ,
$$

a cardinal number, as no finite generation of $E(K)$ is assumed. Exchanging the two factors identifies this space with $E(K) \otimes_{\mathbb{Z}} \mathbb{Q}$, so $\operatorname{rk} E(K) = \dim_{\mathbb{Q}} ( E(K) \otimes_{\mathbb{Z}} \mathbb{Q} )$. The sources take $K$ to be a number field and $E$ an elliptic curve over $K$ (in Koenigsmann's Theorem 5.1, an elliptic curve over $\mathbb{Q}$, with its points over a number field $K$).

Conventions:

- The rank depends on the field: for a finite extension $K'/K$ the inclusion $E(K) \subseteq E(K')$ gives $\operatorname{rk} E(K) \le \operatorname{rk} E(K')$ ([for every field extension](mordell-weil-rank/lift-mordell-weil-rank-le-base-change.md)).
- $\operatorname{rk} E(K) = 0$ exactly when $E(K)$ is a torsion group ([rank zero](mordell-weil-rank/mordell-weil-rank-eq-zero-iff.md)), and $\operatorname{rk} E(K) \ge 1$ exactly when $E(K)$ contains a point of infinite order ([positive rank](mordell-weil-rank/one-le-mordell-weil-rank-iff.md)).
- For an elliptic curve $E$ over a subfield $F \subseteq K$, $\operatorname{rk} E(K)$ means the rank of the base change of $E$ to $K$.

## Remarks

Over a number field $K$, the group $E(K)$ is finitely generated: this is the [Mordell–Weil theorem](../../AlgebraicGeometry/not-yet-classified/mordell-weil.md).

The source's claims beyond the statement above.

- Poonen, arXiv:math/0204001v1, Section 2, p. 3: "Before stating our theorem, let us recall the Mordell-Weil Theorem, which states that if E is an elliptic curve over a number field F, then the abelian group E(F) is finitely generated. Let rk E(F) denote the rank of E(F)."
- Koenigsmann, arXiv:1309.0441v1, Section 5.1, p. 38, footnote 6 to Theorem 5.1: "The set E(K) of K-rational points of E is a finitely generated abelian group isomorphic to the direct product of its torsion subgroup $E_{\mathrm{tor}}(K)$ and a free abelian group of rank ‘rk(E(K))’."

## Expansion

The decomposition is the structure theorem for finitely generated abelian groups applied to $E(K)$. The integer $r$ equals the dimension of $E(K) \otimes_{\mathbb{Z}} \mathbb{Q}$ because tensoring with $\mathbb{Q}$ kills the torsion subgroup and turns $\mathbb{Z}^r$ into $\mathbb{Q}^r$. Monotonicity in the field follows because $\mathbb{Q}$ is flat over $\mathbb{Z}$, so $E(K) \otimes \mathbb{Q} \to E(K') \otimes \mathbb{Q}$ is injective.

## Sources

- Jochen Koenigsmann, *Undecidability in number theory*, in: Model Theory in Algebra, Analysis and Arithmetic, Lecture Notes in Mathematics 2111, Springer, 2014, pp. 159–195, https://doi.org/10.1007/978-3-642-54936-6_5; footnote 6, to Theorem 5.1 in Section 5.1 of arXiv:1309.0441v1, states the decomposition of $E(K)$ into its torsion subgroup and a free abelian group of rank $\operatorname{rk} E(K)$.
- Bjorn Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's tenth problem over rings of algebraic integers*, in: Algorithmic Number Theory (ANTS-V, Sydney, 2002), Lecture Notes in Computer Science 2369, Springer, 2002, pp. 33–42, https://doi.org/10.1007/3-540-45455-1_4, read as arXiv:math/0204001v1 (the only arXiv version), which recalls the Mordell–Weil theorem and the notation $\operatorname{rk} E(F)$ just before Theorem 1, in Section 2.
