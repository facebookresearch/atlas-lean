# A ring is Artinian iff it has finite length as a module over itself

Let $R$ be a commutative ring with identity. Then $R$ is [Artinian](artinian-ring.md) if and only if $R$, regarded as a module over itself, has finite [length](../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md) $\ell_R(R) < \infty$, the length being the supremum of the lengths $n$ of chains $0 = M_0 \subsetneq M_1 \subsetneq \cdots \subsetneq M_n = R$ of ideals of $R$.

## Remarks

- The source's claims beyond the statement above. Lemma 10.53.6 of the Stacks Project goes on to say that such a ring is also Noetherian, that its prime ideals are maximal and that it is the finite product of its localizations at its maximal ideals; these are stated on [Akizuki–Hopkins theorem: a ring is Artinian iff it is Noetherian of dimension zero](akizuki-hopkins-theorem.md), [Every prime ideal of an Artinian ring is maximal](artinian-prime-maximal.md) and [Structure theorem: an Artinian ring is a finite product of Artinian local rings](artinian-product-of-local-rings.md).
- Altman–Kleiman define the length through composition series (19.1), p. 112; see the remarks on [A module has finite length iff it is both Artinian and Noetherian](finite-length-iff-artinian-noetherian.md).
- Mathlib proves the equivalence for rings that need not be commutative, with left ideals: [Artinian iff finite length over itself](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HopkinsLevitzki.lean#L136 "isArtinianRing_iff_isFiniteLength").

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Artinian ring](artinian-ring.md)
- [Length of a module](../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)

## Proof depends on

- [Akizuki–Hopkins theorem: a ring is Artinian iff it is Noetherian of dimension zero](akizuki-hopkins-theorem.md)
- [A module has finite length iff it is both Artinian and Noetherian](finite-length-iff-artinian-noetherian.md)
- [Length ne top of forall is Maximal mem support](../../modules/finite-length-from-an-annihilating-quotient/length-ne-top-of-forall-is-maximal-mem-s.md)

## Sources

- The Stacks Project, version 58aa526 (10 December 2026), Lemma 10.53.6, first sentence, <https://stacks.math.columbia.edu/tag/00JB>; length is Definition 10.52.1, <https://stacks.math.columbia.edu/tag/02LY>.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, Worldwide Center of Mathematics, open copy under the CC BY-NC-SA 3.0 license at <https://web.mit.edu/18.705/www/13Ed.pdf>, Corollary (19.15), p. 115. Throughout the book every ring is commutative with identity, (1.1), p. 1.
