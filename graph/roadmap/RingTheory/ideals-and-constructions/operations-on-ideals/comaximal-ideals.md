# Comaximal ideals

Throughout, as in Altman–Kleiman (1.1), rings are commutative with an identity element $1$, the zero ring (where $1 = 0$) is allowed, and ring maps preserve sums, products and $1$.

Let $R$ be a ring. Two ideals $\mathfrak a$ and $\mathfrak b$ of $R$ are *comaximal* if their [sum](sum-intersection-product-of-ideals.md) is the whole ring: $\mathfrak a + \mathfrak b = R$. Ideals $\mathfrak a_1, \dots, \mathfrak a_n$ are *pairwise comaximal* if $\mathfrak a_i$ and $\mathfrak a_j$ are comaximal whenever $i \neq j$.

## Remarks

The Stacks Project states the same condition as $I_a + I_b = R$ for $a \neq b$ in its Chinese remainder lemma, without naming it. Mathlib phrases it through the predicate of being coprime in a commutative semiring, which for two ideals $I$ and $J$ holds exactly when $I + J = R$: [Ideal.isCoprime_iff_sup_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L728 "Ideal.isCoprime_iff_sup_eq").

## Depends on

- [Sum, intersection and product of two ideals](sum-intersection-product-of-ideals.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of 1 September 2013 (13Ed1), author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf, Section 1, Exercise (1.14) (Chinese Remainder Theorem), parts (1) and (4), p. 5, which define comaximal ideals by $\mathfrak a + \mathfrak b = R$ and use pairwise comaximal families.
- The Stacks Project Authors, *The Stacks Project*, version ed88ff78 (Commutative Algebra chapter compiled 14 July 2026), Lemma 10.15.4 (Tag 00DT), https://stacks.math.columbia.edu/tag/00DT, part (1).
