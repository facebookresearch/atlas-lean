# Milnor exact sequence for a CW union

Let $(X,A)$ be the union of an increasing sequence of CW pairs
$(X_i,A_i)$ with $A_i=X_i\cap A$, by subcomplex inclusions. Let $\widetilde E^*$ be a reduced
generalized cohomology theory with the wedge axiom, and use
$E^q(X,A)=\widetilde E^q(X/A)$, adjoining a disjoint basepoint if $A$
is empty. For every integer $q$ there is a short exact sequence

$$
0\longrightarrow \lim\nolimits_i^1 E^{q-1}(X_i,A_i)
\longrightarrow E^q(X,A)
\longrightarrow \lim\nolimits_i E^q(X_i,A_i)
\longrightarrow 0.
$$

The last arrow is restriction. It is an isomorphism if the degree
$q-1$ tower is Mittag–Leffler, in particular if its transition maps
are surjective.

## Depends on

- [Reduced generalized cohomology theories](generalized-cohomology.md)
- [CW complexes](../homotopy-theory/cw-complex.md)
- [CW pairs and subcomplexes](../homotopy-theory/cw-subcomplex.md): closed unions of cells.
- [Quotients of CW pairs](../homotopy-theory/cw-quotient-by-subcomplex.md): the quotient cells and attaching maps for a nonempty subcomplex.
- [Disjoint unions of CW complexes](../../not-yet-classified/sigma/sigma.md): the CW structure after adjoining an isolated vertex.
- [The first derived limit of a tower](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md)
- [The Mittag–Leffler condition](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/mittag-leffler-towers-have-vanishing-lim-one.md): stabilisation of the images at each level.

## Proof depends on

- [The characteristic disks present a CW complex as a quotient](../../not-yet-classified/circle-product/is-quotient-map-sigma-closed-ball.md): the weak topology with respect to the characteristic maps.
- [A CW subcomplex is a cofibration](../homotopy-theory/cw-pair-cofibration.md): the homotopy extension property.
- [The first derived limit of a tower](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md): the kernel and cokernel of the difference map.
- [Mittag–Leffler towers have vanishing first derived limit](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/mittag-leffler-towers-have-vanishing-lim-one.md)
- [Milnor exact sequence for an increasing union of CW subcomplexes](milnor-exact-sequence-absolute.md): the absolute sequence for subcomplexes based at a common vertex.

## Expansion

- Compatibility of CW quotients with increasing unions: the canonical maps
  identify the $X_i/A_i$ with increasing subcomplexes covering $X/A$ and
  sharing a basepoint vertex, with $X_+$ when $A$ is empty and $(X_i)_+$
  whenever $A_i$ is empty.

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Theorem 3F.8, for the absolute union theorem. Apply it to the increasing union of the quotient CW complexes $X_i/A_i$.
