# Chinese remainder theorem for pairwise comaximal ideals

Throughout, as in Altman–Kleiman (1.1), rings are commutative with an identity element $1$, the zero ring (where $1 = 0$) is allowed, and ring maps preserve sums, products and $1$.

Let $R$ be a ring and let $\mathfrak a_1, \dots, \mathfrak a_n$ be [pairwise comaximal](comaximal-ideals.md) ideals of $R$, that is, $\mathfrak a_i + \mathfrak a_j = R$ whenever $i \neq j$. Then:

1. the intersection of the ideals equals their [product](sum-intersection-product-of-ideals.md): $\mathfrak a_1 \cap \cdots \cap \mathfrak a_n = \mathfrak a_1 \cdots \mathfrak a_n$;
2. the ring map from the [quotient ring](../../commutative-rings/quotient-ring.md) $R/(\mathfrak a_1 \cdots \mathfrak a_n)$ to the product ring $R/\mathfrak a_1 \times \cdots \times R/\mathfrak a_n$ (with componentwise operations) that sends the residue class of $x \in R$ to the tuple of its residue classes $(x + \mathfrak a_1, \dots, x + \mathfrak a_n)$ is an isomorphism of rings.

For $n = 2$ this says that comaximal ideals $\mathfrak a$ and $\mathfrak b$ satisfy $\mathfrak a\mathfrak b = \mathfrak a \cap \mathfrak b$ and $R/\mathfrak a\mathfrak b \cong R/\mathfrak a \times R/\mathfrak b$.

## Remarks

The Stacks Project states the same result for ideals $I_1, \dots, I_r$ with $I_a + I_b = R$ for $a \neq b$. The [algebra form](../chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md) states, for a finite family of pairwise coprime ideals, an isomorphism of algebras from the quotient by the intersection to the product of the quotients; Mathlib's ring version, for a family indexed by a finite type and with the quotient taken by the intersection, is [Ideal.quotientInfRingEquivPiQuotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L248 "Ideal.quotientInfRingEquivPiQuotient").

## Depends on

- [Comaximal ideals](comaximal-ideals.md)
- [Sum, intersection and product of two ideals](sum-intersection-product-of-ideals.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)

## Proof depends on

- [For comaximal ideals the product equals the intersection](comaximal-product-equals-intersection.md)
- [An ideal comaximal to two ideals is comaximal to their product](comaximal-with-product.md)
- [First isomorphism theorem for commutative rings](first-isomorphism-theorem-for-rings.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of 1 September 2013 (13Ed1), author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf, Section 1, Exercise (1.14) (Chinese Remainder Theorem), parts (1)(b), (4)(b) and (4)(c), p. 5, with the solution on pp. 162–163, which proves both parts by induction on $n$ from parts (1) and (4)(a) and identifies the isomorphism as the map to residues.
- The Stacks Project Authors, *The Stacks Project*, version ed88ff78 (Commutative Algebra chapter compiled 14 July 2026), Lemma 10.15.4 (Chinese remainder, Tag 00DT), https://stacks.math.columbia.edu/tag/00DT, part (1), with its proof, which shows that the map induced by the quotient maps is injective and surjective.
