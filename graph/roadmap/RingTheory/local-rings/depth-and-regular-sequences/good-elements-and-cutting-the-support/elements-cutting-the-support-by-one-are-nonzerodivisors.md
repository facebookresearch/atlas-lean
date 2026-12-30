# An element cutting the support of a Cohen–Macaulay module by one dimension is a nonzerodivisor

Fix a Noetherian local ring $(R, \mathfrak m)$ and a nonzero finitely generated [Cohen–Macaulay](../cohen-macaulay-module.md) $R$-module $M$.

**Lemma (Stacks Project).** Let $g \in \mathfrak m$ be such that the closed set $\operatorname{Supp}(M) \cap V(g)$ has [dimension](../../krull-dimension/krull-dimension-of-the-support-of-a-module/prime-chains-in-the-support.md) one less than the [support](../../../modules/module-support.md) $\operatorname{Supp}(M)$. Then multiplication by $g$ is injective on $M$, and $M/gM$ is Cohen–Macaulay of [depth](../local-depth.md) $\operatorname{depth} M - 1$.

## Depends on

- [Cohen–Macaulay module over a Noetherian local ring](../cohen-macaulay-module.md)
- [Support of a module](../../../modules/module-support.md)
- [Dimension measured by prime chains in the support](../../krull-dimension/krull-dimension-of-the-support-of-a-module/prime-chains-in-the-support.md)
- [Depth of a module over a local ring](../local-depth.md)

## Proof depends on

- [Good elements for a Cohen–Macaulay module are nonzerodivisors with a Cohen–Macaulay quotient](good-elements-for-a-cohen-macaulay-module-are-nonzerodivisors.md)
- [Depth is the length of a maximal regular sequence](../depth-via-regular-sequences.md), for a regular sequence of length $\dim \operatorname{Supp}(M)$.
- [Finiteness of the minimal prime ideals](../../../noetherian-and-artinian-rings/finitely-many-minimal-points-of-a-noetherian-pri/finiteness-of-the-minimal-prime-ideals.md), for the finitely many primes to avoid.
- [Prime avoidance](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-avoidance.md), for the auxiliary element $h$.
- [Support dimension after avoiding minimal primes](../../dimension-of-modules-and-regular-sequences/support-dimension-after-avoiding-minimal-primes.md) and [Dividing a Noetherian local ring by one element lowers its dimension by at most one](../../krull-dimension/dimension-of-quotient-by-one-element.md), for the dimensions of the supports cut by $h$.
- [Support of the quotient M/IM of a finitely generated module](../../../modules/support-quotient-by-ideal-times-module.md)
- [The annihilator cuts out the support of a finite module](../../graduate-commutative-algebra/supports-and-annihilators/finite-module.md)
- [Permuting a regular sequence on a Noetherian module over a local ring](../../graduate-commutative-algebra/regular-sequences-and-base-change/permuting-a-regular-sequence-over-a-local-ring.md), for swapping $h$ and $g$.
- [Depth drops by one modulo a nonzerodivisor](../depth-quot-smul-top.md)
- [Dimension of a finite module from its annihilator](../../krull-dimension/krull-dimension-of-the-support-of-a-module/quotient-by-the-annihilator.md)
- [Quotient of a local ring by a proper ideal is local](../../local-rings-and-residue-fields/quotient-of-ne-top.md)
- [A quotient of a Noetherian ring is Noetherian](../../../noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/quotient-rings.md)

## Sources

- The Stacks Project Authors, *The Stacks Project*, version 586f51c (24 December 2026, the latest commit the site listed when it was read on 29 December 2026), Section 10.103, Lemma 10.103.3 and its proof, <https://stacks.math.columbia.edu/tag/00N5>.
