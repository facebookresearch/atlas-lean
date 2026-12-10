# Akizuki–Hopkins theorem: a ring is Artinian iff it is Noetherian of dimension zero

Let $R$ be a commutative ring with identity. Then $R$ is [Artinian](artinian-ring.md) if and only if $R$ is [Noetherian](../noetherian-ring.md) and of dimension zero, meaning that every prime ideal of $R$ is maximal, so that there is no strict inclusion $\mathfrak p \subsetneq \mathfrak q$ between prime ideals of $R$.

For a nonzero ring, dimension zero in this sense is the same as [Krull dimension](../../local-rings/krull-dimension/krull-dimension.md) $0$. The zero ring is Artinian and Noetherian and has no prime ideal, so it satisfies the condition vacuously, whereas the Krull dimension page assigns it dimension $-\infty$.

## Remarks

- In the source the theorem also asserts that such a ring has only finitely many prime ideals; see [An Artinian ring has only finitely many prime ideals](artinian-finitely-many-primes.md).
- The source summarizes the theorem in the introduction to its Chapter 19, p. 112, as the equivalence of being Artinian with being Noetherian with every prime maximal.
- Mathlib states the equivalence with Krull dimension at most zero, which includes the zero ring: [Artinian iff Noetherian of Krull dimension at most zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HopkinsLevitzki.lean#L177 "isArtinianRing_iff_isNoetherianRing_krullDimLE_zero").

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Artinian ring](artinian-ring.md)
- [Noetherian ring](../noetherian-ring.md)
- [Krull dimension of a commutative semiring](../../local-rings/krull-dimension/krull-dimension.md)

## Proof depends on

- [A module has finite length iff it is both Artinian and Noetherian](finite-length-iff-artinian-noetherian.md)
- [Nakayama's lemma for finitely generated submodules](../../local-rings/nakayama-lemma.md)
- [Length ne top of forall is Maximal mem support](../../modules/finite-length-from-an-annihilating-quotient/length-ne-top-of-forall-is-maximal-mem-s.md)
- [Is Maximal of mem support of length ne top](../../modules/finite-length-from-an-annihilating-quotient/is-maximal-of-mem-support-of-length-ne-t.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, Worldwide Center of Mathematics, open copy under the CC BY-NC-SA 3.0 license at <https://web.mit.edu/18.705/www/13Ed.pdf>, Theorem (19.11) (Akizuki–Hopkins), first sentence, p. 114, and the introduction to Chapter 19, p. 112; Krull dimension is defined in (15.10), p. 91. Throughout the book every ring is commutative with identity, (1.1), p. 1.
- The Stacks Project, version 58aa526 (10 December 2026), Lemma 10.60.5, <https://stacks.math.columbia.edu/tag/00KH>; Krull dimension of a ring is Definition 10.60.2, <https://stacks.math.columbia.edu/tag/00KE>.
