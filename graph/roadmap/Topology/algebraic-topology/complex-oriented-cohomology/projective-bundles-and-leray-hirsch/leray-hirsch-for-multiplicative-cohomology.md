# Leray–Hirsch for multiplicative cohomology

A finite homogeneous basis on the fibre that lifts to the total space gives a free module over the cohomology of the base.

Let $E$ be a homotopy commutative ring spectrum and $p:Y\to X$ a fibre bundle with finite CW fibre $F$ over a path-connected finite CW complex $X$. Suppose $v_1,\ldots,v_m$ are a homogeneous basis of $E^*(F)$ over $E^*(\mathrm{pt})$, with $m\ge 1$ and $|v_j|=d_j$. Let $b_j\in E^{d_j}(Y)$ be classes such that for every $z\in X$ some identification $i_z:F\to p^{-1}(z)\subseteq Y$ satisfies $i_z^*b_j=v_j$ for all $j$.

The absolute comparison, in degree $q\in\mathbb Z$ given by

$$
\Phi^q_{X,\varnothing}:\bigoplus_{j=1}^m E^{q-d_j}(X)\longrightarrow E^q(Y),\qquad
(a_j)_j\longmapsto\sum_{j=1}^m p^*a_j\smile b_j,
$$

is an isomorphism of graded $E^*(X)$-modules, with the action on $E^*(Y)$ through $p^*$.

## Depends on

- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [The reduced cohomology theory of a spectrum](../../stable-homotopy-theory/spectrum-cohomology.md)
- [Topological fibre bundle](../../homotopy-theory/fibre-bundles-and-local-trivializations/topological-fibre-bundle.md)
- [The relative Leray–Hirsch map](relative-leray-hirsch-map.md)

## Proof depends on

- [Fiber bundle projections are Serre fibrations](../../../not-yet-classified/serre-lifting/is-serre-fibration-proj.md)
- [Bundle pairs over successive skeleta](bundle-pairs-over-successive-skeleta.md)
- [Reduced generalized cohomology theories](../../stable-homotopy-theory/generalized-cohomology.md)
- [Five lemma for groups](../../../../Algebra/not-yet-classified/exactness-transport/original-grp-cat-five-lemma.md)
- [Finite CW complexes are compact](../../../not-yet-classified/is-compact-of-finite.md)
- [Homeomorphisms from a compact space to a Hausdorff space](../../../compactness/maps-from-compact-to-hausdorff/homeomorphism-criterion.md)
- [A CW subcomplex is a cofibration](../../homotopy-theory/cw-pair-cofibration.md)
- [Homotopy extension for the adjunction pair](../../../not-yet-classified/attaching-space-extension/has-homotopy-extension-property-range-of.md)
- [Smash product of based spaces](../../stable-homotopy-theory/smash-product-of-based-spaces.md)

## Expansion

First identify the homotopy cofibers, not just the complements. Over the $s$-skeleton use the pushout attaching $D^s\times F_e$ along $S^{s-1}\times F_e$ to the previous total space, with one pair per cell. Verify the pushout topology by compactness and Hausdorff separation. Check the cofibration on the product pairs and its preservation by attachment. After adjoining disjoint basepoints, identify the cofiber with a wedge of $S^s\wedge(F_e)_+$ and the base cofiber with a wedge of $S^s$. Treat $s=0$ as a disjoint union of fibres with one extra basepoint and the analogous based set of vertices.

Give the disk-pair comparison a separate page. For $s\ge 0$ and a homogeneous basis $v_1,\ldots,v_m$ of $E^*(F)$, the step needed is that the external products $\sigma_s\times v_j$ form a basis of $E^*(D^s\times F,S^{s-1}\times F)$, where $\sigma_s$ is the suspended unit and $S^{-1}=\varnothing$. Cite a source identifying external product with the suspended unit with the suspension isomorphism.

## Sources

- R. K. Haas and H. Uehara, [*A Note on Thom Classes in General Cohomology*](https://doi.org/10.1017/S0027763000018936), Nagoya Math. J. 79 (1980), §2, pp. 70–71, Theorem 2.1 for additive multiplicative cohomology with unit over an arcwise connected CW complex.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf#page=52), Chapter 6, §1, p. 44, lemma on pushouts of cofibrations; Chapter 8, §§3–4, pp. 58–60, for disjoint basepoints, smash quotients and the homotopy cofiber of a cofibration.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf#page=81), Chapter 10, §§1–2, pp. 73–75, for disk attachments and product cells.
