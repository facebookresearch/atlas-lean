# The residue field at a prime ideal

Let $R$ be a commutative ring with identity and $\mathfrak p$ a prime ideal. Write $\kappa(\mathfrak p)=R_{\mathfrak p}/\mathfrak pR_{\mathfrak p}$ for the residue field at that prime. Let $\rho:R\to\kappa(\mathfrak p)$ be the composite of localization at $\mathfrak p$ and reduction modulo the maximal ideal of $R_{\mathfrak p}$. Then $\ker(\rho)=\mathfrak p$. The ideal is taken in $R$, not in its localization.

## Idea

The composite of localization and passage to the residue field kills the prime ideal and nothing more. This identifies the quotient domain inside the field and controls maps out of that field.

Related reading: [Residue field of a local ring](../residue-field-local-ring.md), [The residue field map of a local homomorphism](../induced-map-of-residue-fields.md), [An ideal is prime if and only if its quotient ring is an integral domain](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal-iff-quotient-domain.md).

## Statements

- [The canonical map to the residue field has kernel the prime ideal](kernel.md)
- [The quotient by a prime embeds in its residue field](quotient-embeds.md) — identifies the quotient by the kernel with a subring of the residue field.
- [At a maximal ideal the quotient maps bijectively onto the residue field](quotient-at-a-maximal-ideal.md) — describes when that subring is already a field.
- [Factoring a ring map through the residue field at a prime](factor-through-the-residue-field.md) — constructs maps by inverting the denominators and killing the prime.
- [Maps out of a prime residue field are determined on the original ring](maps-determined-on-the-base.md) — tests equality of two maps after restriction to the original ring.
