# Milnor exact sequence for a tower of spectra

Let $X_0\leftarrow X_1\leftarrow\cdots$ be a tower of spectra indexed by
the natural numbers. For each integer $q$ there is a natural short
exact sequence

$$
0\longrightarrow \lim\nolimits_n^1\pi_{q+1}X_n
\longrightarrow \pi_q\operatorname{holim}_n X_n
\longrightarrow \lim\nolimits_n\pi_q X_n
\longrightarrow 0.
$$

The right-hand map is induced by the projections of the homotopy limit
to the stages.

## Depends on

- [The category of spectra](spectra.md)
- [Homotopy groups of a spectrum](stable-homotopy-groups.md)
- [The first derived limit of a tower](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md)

## Proof depends on

- [Homotopy groups of a spectrum](stable-homotopy-groups.md), for the description by maps out of a suspended sphere and hence preservation of products.
- [The first derived limit of a tower](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md), for the cokernel of the difference map.
- [Projections of a map between reindexed products](../../../CategoryTheory/limits-and-colimits/shapes-of-limits/products-coproducts-and-cofans/products-of-a-family-of-objects/projections-of-a-map-between-reindexed-products.md), for the $n$th component of the shift $s$ on $\prod_n X_n$.

## Expansion

Identify the homotopy limit with the fiber of $1-s$ on $\prod_n X_n$,
where the $n$th component of $s$ is the projection to $X_{n+1}$ followed
by the transition to $X_n$. Then apply homotopy groups to the fiber
sequence. Since homotopy groups commute with products, the two adjacent
maps in its long exact sequence are the tower difference maps in degrees
$q+1$ and $q$. Identify the cokernel and kernel and verify naturality
for maps of towers.

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, Appendix A, Definition A.5.14 and Proposition A.5.15 with the finite spectrum $E=\mathbb S$.
