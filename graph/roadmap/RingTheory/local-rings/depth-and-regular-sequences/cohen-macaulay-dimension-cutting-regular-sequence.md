# Elements cutting the dimension of the support of a Cohen–Macaulay module form a regular sequence

Let $R$ be a [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md) that is a [local ring](../local-rings-and-residue-fields/local-ring.md) with maximal ideal $\mathfrak m$. Let $M$ be a [Cohen–Macaulay module](cohen-macaulay-module.md) over $R$ whose [support](../../modules/module-support.md) has [Krull dimension](../krull-dimension/krull-dimension.md) $d$. Let $c \ge 0$ be an integer and let $g_1, \ldots, g_c \in \mathfrak m$ be elements such that the [quotient module](../../../Algebra/modules/quotient-module.md) $M/(g_1, \ldots, g_c)M$ satisfies

$$
\dim \operatorname{Supp}(M/(g_1, \ldots, g_c)M) = d - c.
$$

Then $g_1, \ldots, g_c$ is an $M$-[regular sequence](../regular-sequence.md), and can be extended to a maximal $M$-regular sequence.

## Depends on

- [Cohen–Macaulay module over a Noetherian local ring](cohen-macaulay-module.md)
- [Krull dimension of a commutative semiring](../krull-dimension/krull-dimension.md)
- [Local ring](../local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)
- [Regular sequence on a module](../regular-sequence.md)
- [Support of a module](../../modules/module-support.md)

## Proof depends on

- [Prime avoidance](../../commutative-rings/prime-ideals-and-radicals/prime-avoidance.md)

## Expansion

- Prove that for a finite module $M$ over a Noetherian local ring with maximal ideal $\mathfrak m$ and any $g \in \mathfrak m$, $\dim \operatorname{Supp}(M/gM) \ge \dim \operatorname{Supp}(M) - 1$ (cited in the proof of Proposition 10.103.4).
- Prove that if $M$ is a Cohen–Macaulay module over a Noetherian local ring with maximal ideal $\mathfrak m$ and $g \in \mathfrak m$ satisfies $\dim \operatorname{Supp}(M/gM) = \dim \operatorname{Supp}(M) - 1$, then $g$ is a nonzerodivisor on $M$ and $M/gM$ is a Cohen–Macaulay module (cited in the proof of Proposition 10.103.4).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.103 (Cohen-Macaulay modules), Proposition 10.103.4.
