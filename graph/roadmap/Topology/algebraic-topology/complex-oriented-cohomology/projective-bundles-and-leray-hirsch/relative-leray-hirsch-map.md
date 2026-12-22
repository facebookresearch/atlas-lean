# The relative Leray–Hirsch map

The relative comparison multiplies classes from a base pair by fixed absolute classes on the total space.

Let $p:Y\to X$ be a fibre bundle over a finite CW complex with finite CW fibre, $A\subseteq X$ a subcomplex, and $Y_A=p^{-1}(A)$. Let $E$ be a homotopy commutative ring spectrum. Given classes $b_j\in E^{d_j}(Y)$ for $1\le j\le m$, with $m\ge 1$ and $d_j\in\mathbb Z$, define in each degree $q\in\mathbb Z$

$$
\Phi^q_{X,A}:\bigoplus_{j=1}^m E^{q-d_j}(X,A)\longrightarrow E^q(Y,Y_A),\qquad
(a_j)_j\longmapsto\sum_{j=1}^m p^*a_j\smile b_j.
$$

Here $E^*(X,A)$ denotes reduced cohomology of the cofiber of $A\hookrightarrow X$, with a disjoint basepoint on $X$ when $A=\varnothing$. The absolute classes multiply on the right.

## Depends on

- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Topological fibre bundle](../../homotopy-theory/fibre-bundles-and-local-trivializations/topological-fibre-bundle.md)
- [Reduced generalized cohomology theories](../../stable-homotopy-theory/generalized-cohomology.md)
- [The reduced cohomology theory of a spectrum](../../stable-homotopy-theory/spectrum-cohomology.md)
- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)

## Proof depends on

None.

## Sources

- R. K. Haas and H. Uehara, [*A Note on Thom Classes in General Cohomology*](https://doi.org/10.1017/S0027763000018936), Nagoya Math. J. 79 (1980), §2, p. 70, internal products on pairs, and p. 71, Theorem 2.1, for the absolute comparison.
