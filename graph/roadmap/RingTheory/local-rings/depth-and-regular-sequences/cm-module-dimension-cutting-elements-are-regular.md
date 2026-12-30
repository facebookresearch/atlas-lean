# Elements that cut down the support of a Cohen–Macaulay module form a regular sequence

Throughout, $(R, \mathfrak m)$ denotes a Noetherian local ring, and $M$ a nonzero finitely generated [Cohen–Macaulay](cohen-macaulay-module.md) $R$-module whose [support](../../modules/module-support.md) has [dimension](../krull-dimension/krull-dimension-of-the-support-of-a-module/prime-chains-in-the-support.md) $d$.

**Proposition (Stacks Project).** If $g_1, \ldots, g_c \in \mathfrak m$ satisfy

$$
\dim \operatorname{Supp}\bigl(M/(g_1, \ldots, g_c)M\bigr) = d - c,
$$

then the elements $g_1, \ldots, g_c$, in this order, form an [$M$-regular sequence](../regular-sequence.md), which extends to a maximal $M$-regular sequence in $\mathfrak m$.

## Depends on

- [Cohen–Macaulay module over a Noetherian local ring](cohen-macaulay-module.md)
- [Support of a module](../../modules/module-support.md)
- [Dimension measured by prime chains in the support](../krull-dimension/krull-dimension-of-the-support-of-a-module/prime-chains-in-the-support.md)
- [Regular sequence on a module](../regular-sequence.md)

## Proof depends on

- [Dividing a Noetherian local ring by one element lowers its dimension by at most one](../krull-dimension/dimension-of-quotient-by-one-element.md), applied to the support of $M$.
- [Prime avoidance](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-avoidance.md), to extend the sequence.
- [Quotient of a local ring by a proper ideal is local](../local-rings-and-residue-fields/quotient-of-ne-top.md)
- [A quotient of a Noetherian ring is Noetherian](../../noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/quotient-rings.md)
- [Dimension of a finite module from its annihilator](../krull-dimension/krull-dimension-of-the-support-of-a-module/quotient-by-the-annihilator.md)
- [Depth is the length of a maximal regular sequence](depth-via-regular-sequences.md)
- [Support of the quotient M/IM of a finitely generated module](../../modules/support-quotient-by-ideal-times-module.md), for the supports of the quotients $M/(g_1, \ldots, g_i)M$.
- [Finiteness of the minimal prime ideals](../../noetherian-and-artinian-rings/finitely-many-minimal-points-of-a-noetherian-pri/finiteness-of-the-minimal-prime-ideals.md), for the minimal primes avoided when the sequence is extended.
- [The annihilator cuts out the support of a finite module](../graduate-commutative-algebra/supports-and-annihilators/finite-module.md), to read the support of $M$ as the spectrum of $R/\operatorname{Ann}(M)$.

## Expansion

A good expansion adds pages, with these locators, for the step that an element cutting the support of a nonzero Cohen–Macaulay module by exactly one dimension is a nonzerodivisor with a Cohen–Macaulay quotient of depth one less, together with the lemma on good elements that it rests on (Lemmas 10.103.2 and 10.103.3, tags 00N4 and 00N5).

## Sources

- The Stacks Project Authors, *The Stacks Project*, version 586f51c (24 December 2026, the latest commit the site listed when it was read on 29 December 2026), Section 10.103 (Cohen–Macaulay modules), Proposition 10.103.4 and its proof, <https://stacks.math.columbia.edu/tag/00N6>.
