# Powers of comaximal ideals are comaximal

Throughout, as in Altman–Kleiman (1.1), rings are commutative with an identity element $1$, the zero ring (where $1 = 0$) is allowed, and ring maps preserve sums, products and $1$.

Let $R$ be a ring, let $\mathfrak a$ and $\mathfrak b$ be [comaximal](comaximal-ideals.md) ideals of $R$, and let $m, n \ge 1$ be integers. Then the powers $\mathfrak a^m$ and $\mathfrak b^n$ are comaximal: $\mathfrak a^m + \mathfrak b^n = R$. Here $\mathfrak a^m$ is the [product](sum-intersection-product-of-ideals.md) of $m$ copies of $\mathfrak a$.

## Remarks

Mathlib states this for all natural numbers $m$ and $n$, zero included (where $\mathfrak a^0 = R$), for ideals of a semiring that need not be commutative, as [Ideal.pow_sup_pow_eq_top](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L500 "Ideal.pow_sup_pow_eq_top").

## Depends on

- [Comaximal ideals](comaximal-ideals.md)
- [Sum, intersection and product of two ideals](sum-intersection-product-of-ideals.md)

## Proof depends on

- [An ideal comaximal to two ideals is comaximal to their product](comaximal-with-product.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of 1 September 2013 (13Ed1), author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf, Section 1, Exercise (1.14) (Chinese Remainder Theorem), part (3), p. 5, with its solution on p. 163.
