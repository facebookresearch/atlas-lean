# Central characters of local lifts

Let $E/F$ be a cyclic extension of non-archimedean local fields of characteristic zero, let $\sigma$ generate its Galois group, and let $n\ge1$. Let $\pi$ and $\Pi$ be irreducible admissible representations of $\mathrm{GL}_n(F)$ and $\mathrm{GL}_n(E)$ with $\Pi\simeq\Pi\circ\sigma$, and let $\omega_\pi$ and $\omega_\Pi$ be their central characters, as characters of $F^\times$ and $E^\times$.

If $\Pi$ [lifts](shintani-lifting-as-equality-on-regular-twisted-classes.md) $\pi$ with respect to $\sigma$, then

$$
\omega_\Pi(z)=\omega_\pi(N_{E/F}z)\qquad\text{for all }z\in E^\times,
$$

where $N_{E/F}:E^\times\to F^\times$ is the field norm. The representations need not be tempered.

## Depends on

- [Shintani lifting as equality on regular twisted classes](shintani-lifting-as-equality-on-regular-twisted-classes.md)
- [Smooth and admissible representations of p-adic groups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for central characters

## Proof depends on

- [Twisted characters of GLₙ are locally integrable functions](regularity-of-twisted-characters.md)
- [Harish-Chandra's regularity theorem for characters of p-adic reductive groups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/harish-chandra-regularity-theorem-for-characters.md)
- [Nonzero polynomials over nondiscrete fields have Haar-null zero sets](../../../../MeasureTheory/lebesgue-measure/null-sets/zero-sets-of-polynomials/measure-set-of-eval-eq-zero-of-ne-zero.md), for the regular semisimple elements of $\mathrm{GL}_n(F)$
- [Hecke-algebra corners of smooth representations and independence of their characters](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/hecke-algebra-corners-and-character-independence.md), for the projection onto the vectors fixed by a compact open subgroup
- The inverse function theorem over a complete field with a nontrivial absolute value, in the form that a map with invertible strict derivative at a point carries the neighbourhoods of the point onto those of its image (`HasStrictFDerivAt.map_nhds_eq_of_equiv` in Mathlib). It gives that $k\mapsto k^{[E:F]}$ maps every neighbourhood of $1$ in $\mathrm{GL}_n(F)$ onto a neighbourhood of $1$.

## Expansion

- Source check: compare with Theorem 6.2(d) of Arthur and Clozel, which concerns tempered representations.
- A good expansion states separately that the character of $\pi$ takes a nonzero value at a regular semisimple norm in every neighbourhood of the identity.

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 1, §6.1, Definition 6.1 and Theorem 6.2(d), p. 51, for the lifting and for the tempered case. The statement for irreducible admissible representations is derived here.
