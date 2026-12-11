# Pseudo-radical of a commutative ring

Let $R$ be a commutative ring with identity. An element belongs to the **pseudo-radical** $P^*(R)$ if it belongs to each nonzero prime ideal of $R$:

$$P^*(R)=\bigcap_{\substack{\mathfrak p\text{ prime in }R\\\mathfrak p\ne(0)}}\mathfrak p.$$

Prime ideals here are proper, and the zero ideal is omitted even when it is prime.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)

## Proof depends on

None; this is a definition.

## Expansion

A local statement defining prime ideals is still needed; the intersection is taken inside the ambient ring.

## Related results

- [Prime ideal of a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md)

## Sources

- Robert W. Gilmer, Jr., [*The pseudo-radical of a commutative ring*](https://msp.org/pjm/1966/19-2/pjm-v19-n2-p10-s.pdf), Pacific Journal of Mathematics **19**, no. 2 (1966), 275–284, introduction, p. 276, definition for commutative rings with identity.
