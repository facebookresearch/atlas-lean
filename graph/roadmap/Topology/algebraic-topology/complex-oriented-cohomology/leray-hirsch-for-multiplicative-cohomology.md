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

- [CW complexes](../homotopy-theory/cw-complex.md)
- [Homotopy ring spectra](../stable-homotopy-theory/homotopy-ring-spectra.md)
- [The reduced cohomology theory of a spectrum](../stable-homotopy-theory/spectrum-cohomology.md)
- [Topological fibre bundle](topological-fibre-bundle.md)
- [The relative Leray–Hirsch map](relative-leray-hirsch-map.md)

## Proof depends on

- [Fiber bundle projections are Serre fibrations](../../not-yet-classified/serre-lifting/is-serre-fibration-proj.md)
- [Bundle pairs over successive skeleta](bundle-pairs-over-successive-skeleta.md)
- [Reduced generalized cohomology theories](../stable-homotopy-theory/generalized-cohomology.md)
- [Five lemma for groups](../../../Algebra/not-yet-classified/exactness-transport/original-grp-cat-five-lemma.md)

## Expansion

Give the disk-pair comparison a separate page. For $s\ge 0$ and a homogeneous basis $v_1,\ldots,v_m$ of $E^*(F)$, the step needed is that the external products $\sigma_s\times v_j$ form a basis of $E^*(D^s\times F,S^{s-1}\times F)$, where $\sigma_s$ is the suspended unit and $S^{-1}=\varnothing$. Cite a source identifying external product with the suspended unit with the suspension isomorphism.

## Sources

- R. K. Haas and H. Uehara, [*A Note on Thom Classes in General Cohomology*](https://doi.org/10.1017/S0027763000018936), Nagoya Math. J. 79 (1980), §2, pp. 70–71, Theorem 2.1 for additive multiplicative cohomology with unit over an arcwise connected CW complex.
