# Local lifts and field automorphisms

Let $E/F$ be a cyclic extension of non-archimedean local fields of characteristic zero, let $\sigma$ generate its Galois group, and let $n\ge1$. Let $\tau$ be a field automorphism of $E$ with $\tau(F)=F$. An example is any $\tau\in\mathrm{Gal}(E/L)$ when $E$ and $F$ are both Galois over a common subfield $L$. Then $\sigma'=\tau^{-1}\sigma\tau$ is again a generator of $\mathrm{Gal}(E/F)$. Field automorphisms act on matrix entries.

1. If $\rho$ is an irreducible admissible representation of $\mathrm{GL}_n(E)$, then so is $\rho\circ\tau$, and if $\rho$ is [tempered](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/tempered-and-unitary-representations-of-gl-n.md), then so is $\rho\circ\tau$. The same holds for $\mathrm{GL}_n(F)$ and $\tau|_F$.
2. Let $\pi$ be an irreducible admissible representation of $\mathrm{GL}_n(F)$, and let $\Pi$ be an irreducible admissible [generic](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/whittaker-models-for-gl-n.md) representation of $\mathrm{GL}_n(E)$ with $\Pi\simeq\Pi\circ\sigma$. If $\Pi$ [lifts](shintani-lifting-as-equality-on-regular-twisted-classes.md) $\pi$ with respect to $\sigma$, then $\Pi\circ\tau$ is generic and lifts $\pi\circ(\tau|_F)$ with respect to $\sigma'$.

Irreducible tempered representations of $\mathrm{GL}_n(E)$ are generic, so item 2 applies to them. It compares lifts for two generators and does not say that a lift with respect to $\sigma'$ is a lift with respect to $\sigma$.

## Depends on

- [Shintani lifting as equality on regular twisted classes](shintani-lifting-as-equality-on-regular-twisted-classes.md)
- [The norm map on GLₙ for a cyclic extension](norm-map-on-gl-n-for-a-cyclic-extension.md)
- [Whittaker models and the Gelfand–Kazhdan theorems for GLₙ](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/whittaker-models-for-gl-n.md), for generic representations
- [Tempered and unitary representations of GLₙ](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/tempered-and-unitary-representations-of-gl-n.md), for tempered representations

## Proof depends on

- [Twisted characters of GLₙ are locally integrable functions](regularity-of-twisted-characters.md)
- [Scalar normalization and descent of the cyclic intertwiner](scalar-normalization-and-descent-of-the-cyclic-intertwiner.md), for transport of the Whittaker normalization under $\tau$
- [Harish-Chandra's regularity theorem for characters of p-adic reductive groups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/harish-chandra-regularity-theorem-for-characters.md), for the values of the character of $\pi\circ(\tau|_F)$
- [Uniqueness of regular left-invariant measures up to a scalar](../../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md), for the invariance of the measures under $\tau$
- In a finite group whose order is prime to $r$, the map $x\mapsto x^r$ is bijective (`powCoprime` in Mathlib), for the invariance of the ring of integers of $E$ under $\tau$

## Expansion

- Source check: compare the canonical normalization with §2.1 of Chapter 1 of Arthur and Clozel, and the statement with Theorem 6.2(e) there.
- A good expansion states separately that the canonical normalization for a generic representation does not depend on the additive character of $F$, and that every field automorphism of a non-archimedean local field of characteristic zero preserves its absolute value.

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 1, §2.1, p. 10, for the normalization by a Whittaker functional, and §6.1, Definition 6.1 and Theorem 6.2(e), p. 51, for the lifting and for the statement with one generator. The statement with the two generators, for automorphisms $\tau$ with $\tau(F)=F$, is derived here.
