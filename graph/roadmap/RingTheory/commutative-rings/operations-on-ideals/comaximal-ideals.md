# Comaximal ideals

Throughout, as in Altman–Kleiman (1.1), rings are commutative with an identity element $1$, the zero ring (where $1 = 0$) is allowed, and ring maps preserve sums, products and $1$.

Let $R$ be a ring. Two ideals $\mathfrak a$ and $\mathfrak b$ of $R$ are *comaximal* if their sum is the whole ring: $\mathfrak a + \mathfrak b = R$.

## Remarks

For the pairwise hypothesis in Stacks 00DT(1), see [Chinese remainder theorem for pairwise comaximal ideals](chinese-remainder-theorem-for-rings.md). Mathlib phrases it through the predicate of being coprime in a commutative semiring, which for two ideals $I$ and $J$ holds exactly when $I + J = R$: [Ideal.isCoprime_iff_sup_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L728 "Ideal.isCoprime_iff_sup_eq").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of 1 September 2013 (13Ed1), author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf, Section 1, Exercise (1.14) (Chinese Remainder Theorem), parts (1) and (4), p. 5, which define comaximal ideals by $\mathfrak a + \mathfrak b = R$ and use pairwise comaximal families.
- The Stacks Project Authors, *The Stacks Project*, version ed88ff78 (Commutative Algebra chapter compiled 14 July 2026), Lemma 10.15.4 (Tag 00DT), https://stacks.math.columbia.edu/tag/00DT, part (1).
