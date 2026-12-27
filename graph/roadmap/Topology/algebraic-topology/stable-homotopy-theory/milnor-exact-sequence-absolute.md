# Milnor exact sequence for an increasing union of CW subcomplexes

Let $X$ be a [CW complex](../homotopy-theory/cw-complex.md) that is the union of an increasing sequence $X_0\subset X_1\subset\cdots$ of [subcomplexes](../homotopy-theory/cw-complex.md). Let $h^*$ be any [reduced cohomology theory](generalized-cohomology.md), with $X$ and the $X_i$ based at a common $0$-cell. For every integer $n$ there is a short exact sequence

$$
0\longrightarrow \lim\nolimits^1_i h^{n-1}(X_i)
\longrightarrow h^n(X)
\longrightarrow \lim\nolimits_i h^n(X_i)
\longrightarrow 0.
$$

Here $\lim_i$ and $\lim^1_i$ are the [limit and first derived limit](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md) of the towers $(h^n(X_i))_{i\ge 0}$ and $(h^{n-1}(X_i))_{i\ge 0}$ with the restriction maps induced by the inclusions.

## Depends on

- [Reduced generalized cohomology theories](generalized-cohomology.md)
- [CW complexes](../homotopy-theory/cw-complex.md)
- [The first derived limit of a tower](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md)

## Proof depends on

- [The cokernel and kernel in four consecutive terms of an exact sequence](../../../CategoryTheory/homological-algebra/complexes-and-homology/exact-sequences-and-diagram-lemmas/finite-exact-sequences/cokernel-kernel-isomorphism-in-four-terms.md)

## Expansion

- Prove that the mapping telescope of $X_0\subset X_1\subset\cdots$ deformation retracts onto $X$ (used without proof in Hatcher, §3.F, proof of Theorem 3F.8).
- Prove the Mayer–Vietoris sequence for $h^*$ on a CW complex covered by two subcomplexes (used without proof in Hatcher, §3.F, proof of Theorem 3F.8).

## Sources

- A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Theorem 3F.8, Section 3.F, for the Milnor sequence. Proof on pp. 314-315 of the [online edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf) the author posts.
