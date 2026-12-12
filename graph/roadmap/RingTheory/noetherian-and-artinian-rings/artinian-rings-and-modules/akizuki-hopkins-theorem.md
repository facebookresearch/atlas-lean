# Akizuki–Hopkins theorem

Let $R$ be a commutative ring with identity. It is Artinian precisely when it is Noetherian and every prime ideal of $R$ is maximal. Under these equivalent conditions $R$ has only finitely many prime ideals.

## Remarks

- For nonzero $R$, the condition on primes says that $R$ has Krull dimension zero. The zero ring has no prime ideals and satisfies the condition as well; see [Krull dimension of a commutative semiring](../../local-rings/krull-dimension/krull-dimension.md). The finiteness conclusion has its own page: [An Artinian ring has only finitely many prime ideals](artinian-finitely-many-primes.md).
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

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, Worldwide Center of Mathematics, open copy under the CC BY-NC-SA 3.0 license at <https://web.mit.edu/18.705/www/13Ed.pdf>, Theorem (19.11) (Akizuki–Hopkins), p. 114, and the introduction to Chapter 19, p. 112; Krull dimension is defined in (15.10), p. 91. Throughout the book every ring is commutative with identity, (1.1), p. 1.
- The Stacks Project, version 58aa526 (10 December 2026), Lemma 10.60.5, <https://stacks.math.columbia.edu/tag/00KH>; Krull dimension of a ring is Definition 10.60.2, <https://stacks.math.columbia.edu/tag/00KE>.
