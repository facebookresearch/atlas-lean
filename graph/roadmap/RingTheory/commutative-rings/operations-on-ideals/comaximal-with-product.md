# An ideal comaximal to two ideals is comaximal to their product

Throughout, as in Altman–Kleiman (1.1), rings are commutative with an identity element $1$, the zero ring (where $1 = 0$) is allowed, and ring maps preserve sums, products and $1$.

Let $R$ be a ring and let $\mathfrak a$, $\mathfrak b$ and $\mathfrak b'$ be ideals of $R$. If $\mathfrak a$ is comaximal to $\mathfrak b$ and to $\mathfrak b'$, that is, $\mathfrak a + \mathfrak b = R$ and $\mathfrak a + \mathfrak b' = R$, then $\mathfrak a$ is comaximal to the product $\mathfrak b\mathfrak b'$:

$$
\mathfrak a + \mathfrak b\mathfrak b' = R .
$$

## Remarks

Taking the commutative semiring of ideals in [Coprimality with a product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Coprime/Basic.lean#L123 "IsCoprime.mul_right") gives the product criterion above: by [the join criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L728 "Ideal.isCoprime_iff_sup_eq"), two ideals are coprime exactly when their sum is the whole ring.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of 1 September 2013 (13Ed1), author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf, Section 1, Exercise (1.14) (Chinese Remainder Theorem), part (2), p. 5, with its solution on p. 163.
