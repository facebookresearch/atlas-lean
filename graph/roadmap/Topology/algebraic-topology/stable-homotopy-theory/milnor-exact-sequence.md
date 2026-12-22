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
- [The first derived limit of a tower](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md)

## Proof depends on

- [A CW subcomplex is a cofibration](../homotopy-theory/cw-pair-cofibration.md), for the comparison with the mapping telescope.
- [The first derived limit of a tower](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md), for the kernel and cokernel of the difference map.
- [Mittag–Leffler towers have vanishing first derived limit](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/mittag-leffler-towers-have-vanishing-lim-one.md), for the restriction isomorphism.
- [A CW subcomplex is a cofibration](../homotopy-theory/cw-pair-cofibration.md)
- [The first derived limit of a tower](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md)
- [Mittag–Leffler towers have vanishing first derived limit](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/mittag-leffler-towers-have-vanishing-lim-one.md)
- [Milnor exact sequence for an increasing union of CW subcomplexes](milnor-exact-sequence-absolute.md)

## Expansion

- Prove that $X/A$ is the CW complex given as the increasing union of the subcomplexes $X_i/A_i$, with $X_+$ and $(X_i)_+$ when $A$ is empty (used without proof in Hatcher, §3.F, proof of Theorem 3F.8).

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Theorem 3F.8, for the absolute union theorem. Apply it to the increasing union of the quotient CW complexes $X_i/A_i$.
