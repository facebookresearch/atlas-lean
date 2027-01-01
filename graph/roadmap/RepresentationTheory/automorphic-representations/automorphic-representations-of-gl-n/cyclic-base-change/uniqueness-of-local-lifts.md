# A representation of GLₙ over a local field has at most one lift

Let $E/F$ be a cyclic extension of non-archimedean local fields of characteristic zero, let $\sigma$ generate its Galois group, and let $n\ge1$. Let $\Pi$ and $\Pi'$ be irreducible admissible representations of $\mathrm{GL}_n(E)$ with $\Pi\simeq\Pi\circ\sigma$ and $\Pi'\simeq\Pi'\circ\sigma$, and let $\Theta_{\Pi,\sigma}$ and $\Theta_{\Pi',\sigma}$ be their [twisted characters](shintani-lifting-as-equality-on-regular-twisted-classes.md) for the [canonical normalizations](scalar-normalization-and-descent-of-the-cyclic-intertwiner.md).

If $\Theta_{\Pi,\sigma}(g)=\Theta_{\Pi',\sigma}(g)$ for all $\sigma$-regular $g\in\mathrm{GL}_n(E)$, then $\Pi\simeq\Pi'$.

In particular, for every irreducible admissible representation $\pi$ of $\mathrm{GL}_n(F)$, any two representations of $\mathrm{GL}_n(E)$ that [lift](shintani-lifting-as-equality-on-regular-twisted-classes.md) $\pi$ with respect to $\sigma$ are isomorphic. The representations need not be tempered.

## Depends on

- [Shintani lifting as equality on regular twisted classes](shintani-lifting-as-equality-on-regular-twisted-classes.md)
- [Scalar normalization and descent of the cyclic intertwiner](scalar-normalization-and-descent-of-the-cyclic-intertwiner.md), for the canonical normalizations
- [Smooth and admissible representations of p-adic groups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md)

## Proof depends on

- [Twisted characters of GLₙ are locally integrable functions](regularity-of-twisted-characters.md)
- [Hecke-algebra corners of smooth representations and independence of their characters](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/hecke-algebra-corners-and-character-independence.md), for an element of the Hecke algebra that separates two inequivalent representations
- [Uniqueness of regular left-invariant measures up to a scalar](../../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md), for the invariance of the measure under $\sigma$
- In a finite group whose order is prime to $r$, the map $x\mapsto x^r$ is bijective (`powCoprime` in Mathlib), for the invariance of the ring of integers of $E$ under $\sigma$

## Expansion

- Source check: compare with the uniqueness statement in Theorem 6.2(a) of Arthur and Clozel.

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 1, §6.1, Definition 6.1 and Theorem 6.2(a), p. 51, for the lifting and for the uniqueness of tempered lifts. The statement for irreducible admissible representations is derived here.
