# Third isomorphism theorem for commutative rings

Throughout, as in Altman–Kleiman (1.1), rings are commutative with an identity element $1$, the zero ring (where $1 = 0$) is allowed, and ring maps preserve sums, products and $1$.

Let $R$ be a ring, let $\mathfrak a \subseteq \mathfrak b$ be ideals of $R$, and let $\mathfrak b/\mathfrak a = \{b + \mathfrak a : b \in \mathfrak b\}$ be the [corresponding ideal](correspondence-theorem-for-ideals-of-a-quotient.md) of the [quotient ring](../../commutative-rings/quotient-ring.md) $R/\mathfrak a$. The composite of the quotient maps $R \to R/\mathfrak a \to (R/\mathfrak a)/(\mathfrak b/\mathfrak a)$ is surjective with kernel $\mathfrak b$, so it induces an isomorphism of rings

$$
R/\mathfrak b \xrightarrow{\ \sim\ } (R/\mathfrak a)/(\mathfrak b/\mathfrak a), \qquad x + \mathfrak b \mapsto (x + \mathfrak a) + \mathfrak b/\mathfrak a .
$$

## Remarks

Judson states the theorem, as $R/I \cong (R/J)/(I/J)$ for ideals $J \subseteq I$, for rings that need not be commutative or have an identity, and leaves its proof as Exercise 21 of Chapter 16. Mathlib states it for a commutative ring, with $\mathfrak b/\mathfrak a$ written as the image of $\mathfrak b$ under the quotient map, as [DoubleQuot.quotQuotEquivQuotOfLE](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L955 "DoubleQuot.quotQuotEquivQuotOfLE"), which goes in the opposite direction.

## Depends on

- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Ideals of a quotient ring correspond to ideals containing the kernel](correspondence-theorem-for-ideals-of-a-quotient.md)

## Proof depends on

- [First isomorphism theorem for commutative rings](first-isomorphism-theorem-for-rings.md)
- [Ideals of a quotient ring correspond to ideals containing the kernel](correspondence-theorem-for-ideals-of-a-quotient.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of 1 September 2013 (13Ed1), author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf, Section 1, (1.9) (Nested ideals), p. 4, the last paragraph and its diagram.
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, open textbook, the author's PreTeXt source at commit a2ee960cb1dd024b791bb745289beab69316e22f, https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/rings.xml, Chapter 16 (Rings), Section 16.3 (Ring Homomorphisms and Ideals), the theorem titled Third Isomorphism Theorem.
