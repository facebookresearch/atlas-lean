# Good elements for a Cohen–Macaulay module are nonzerodivisors with a Cohen–Macaulay quotient

Fix a Noetherian local ring $(R, \mathfrak m)$, a finitely generated [Cohen–Macaulay](../cohen-macaulay-module.md) $R$-module $M$ whose [support](../../../modules/module-support.md) has [dimension](../../krull-dimension/krull-dimension-of-the-support-of-a-module/prime-chains-in-the-support.md) $d \ge 1$, and an [$M$-regular sequence](../../regular-sequence.md) $f_1, \ldots, f_d$ in $\mathfrak m$. An element $g \in \mathfrak m$ is called *good* for $(M, f_1, \ldots, f_d)$ when, for each $i$ from $0$ to $d - 1$, the closed set $\operatorname{Supp}(M) \cap V(g, f_1, \ldots, f_i)$ has dimension $d - i - 1$.

**Lemma (Stacks Project).** If $g$ is good for $(M, f_1, \ldots, f_d)$, then multiplication by $g$ is injective on $M$, and $M/gM$ is Cohen–Macaulay, with $f_1, \ldots, f_{d-1}$ as a maximal $M/gM$-regular sequence.

## Depends on

- [Cohen–Macaulay module over a Noetherian local ring](../cohen-macaulay-module.md)
- [Support of a module](../../../modules/module-support.md)
- [Dimension measured by prime chains in the support](../../krull-dimension/krull-dimension-of-the-support-of-a-module/prime-chains-in-the-support.md)
- [Regular sequence on a module](../../regular-sequence.md)

## Proof depends on

- [Length ne top of forall is Maximal mem support](../../../modules/finite-length-from-an-annihilating-quotient/length-ne-top-of-forall-is-maximal-mem-s.md), for the kernel of $g$ when $d = 1$.
- [Nakayama's lemma for finitely generated submodules](../../nakayama-lemma.md)
- [Support of the quotient M/IM of a finitely generated module](../../../modules/support-quotient-by-ideal-times-module.md), for the quotients by $f_1$ and by $g$.
- [Permuting a regular sequence on a Noetherian module over a local ring](../../graduate-commutative-algebra/regular-sequences-and-base-change/permuting-a-regular-sequence-over-a-local-ring.md), for swapping $f_1$ and $g$.
- [Depth is the length of a maximal regular sequence](../depth-via-regular-sequences.md)
- [Support of a zero-dimensional module over a local ring](../../krull-dimension/krull-dimension-of-the-support-of-a-module/dimension-zero-over-a-local-ring.md), for the kernel of $g$ and for $M/gM$ when $d = 1$.
- [The annihilator cuts out the support of a finite module](../../graduate-commutative-algebra/supports-and-annihilators/finite-module.md)
- [The depth of a nonzero finitely generated module over a Noetherian local ring is at most its dimension](../depth-at-most-dimension.md), for $M/gM$ when $d = 1$.
- [Dividing a Noetherian local ring by one element lowers its dimension by at most one](../../krull-dimension/dimension-of-quotient-by-one-element.md), for $\dim \operatorname{Supp}(M/f_1M) = d - 1$ when $d > 1$.
- [Dimension of a finite module from its annihilator](../../krull-dimension/krull-dimension-of-the-support-of-a-module/quotient-by-the-annihilator.md)
- [Quotient of a local ring by a proper ideal is local](../../local-rings-and-residue-fields/quotient-of-ne-top.md)
- [A quotient of a Noetherian ring is Noetherian](../../../noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/quotient-rings.md)
- [Finitely generated modules over a Noetherian ring are Noetherian](../../../noetherian-and-artinian-rings/finitely-generated-module-noetherian.md), for the kernel of $g$.

## Expansion

A good expansion adds a page for the fact that an injective endomorphism of a module of finite length is surjective, which the Stacks Project uses in the case $d = 1$.

## Sources

- The Stacks Project Authors, *The Stacks Project*, version 586f51c (24 December 2026, the latest commit the site listed when it was read on 29 December 2026), Section 10.103, the definition of good elements before Lemma 10.103.2, and Lemma 10.103.2 with its proof, <https://stacks.math.columbia.edu/tag/00N4>.
