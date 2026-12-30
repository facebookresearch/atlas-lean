# The reduced summand of the cohomological Atiyah–Hirzebruch sequence

Let $X$ be a finite CW complex with a chosen vertex $b$, and let $T$ be a spectrum representing a cohomology theory. Write $T^q(X)$ for cohomology with a disjoint base point added and $\widetilde T^q(X)$ for cohomology based at $b$. Let $i:\{b\}\to X$ be inclusion and $c:X\to\{b\}$ the constant map.

The cohomological skeletal spectral sequence for $T^*(X)$ splits from the first page into the image of $c^*$ and the kernel of $i^*$. The former is the sequence of the point in filtration zero. The latter has

$$
E_2^{s,t}=\widetilde H^s(X;T^t(\mathrm{pt})),\qquad
d_r:E_r^{s,t}\to E_r^{s+r,t-r+1}\quad(r\ge2),
$$

where the ordinary cohomology is reduced at $b$ with constant coefficients. For all integers $q$ and $s\ge0$ it satisfies

$$
E_\infty^{s,q-s}\cong F^s\widetilde T^q(X)/F^{s+1}\widetilde T^q(X),
$$

where $F^0=\widetilde T^q(X)$ and for $s\ge1$, $F^s$ is the kernel of restriction to the $(s-1)$-skeleton based at $b$. This includes disconnected $X$: only the chosen point summand is removed.

## Depends on

- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Cohomology represented by a spectrum](../../stable-homotopy-theory/spectrum-cohomology.md)
- [Singular cohomology with coefficients](../../homology-cohomology/singular-cohomology-coefficients.md)
- [Atiyah–Hirzebruch spectral sequence](../../spectral-sequences/atiyah-hirzebruch-spectral-sequence.md)
- [Spectral sequence pages and indexing](../../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md)

## Proof depends on

- [Exact couples](../../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md)
- [Abutment filtrations for a finite CW filtration](../../spectral-sequences/finite-filtration-abutments.md)
- [A CW subcomplex is a cofibration](../../homotopy-theory/cw-pair-cofibration.md)

## Expansion

Check the source for the base point convention. Track the retraction on all skeletal pairs, including the pair in filtration zero.

## Sources

- D. C. Ravenel, *Nilpotence and Periodicity in Stable Homotopy Theory*, Annals of Mathematics Studies 128, Princeton University Press, 1992. The formulation here is derived from the linked results.
