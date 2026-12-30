# Reciprocal linear space and the broken circuit degree

Let $n\geq 0$ be an integer and $L\subseteq\mathbb C^n$ a linear subspace of dimension $d$. Assume that no coordinate form vanishes identically on $L$. Define the reciprocal linear space by taking the affine Zariski closure

$$
X_L=\overline{\{(x_1^{-1},\ldots,x_n^{-1}):x\in L\cap(\mathbb C^\times)^n\}}\subseteq\mathbb C^n.
$$

Fix a total order $w$ on $[n]=\{1,\ldots,n\}$. For each minimal dependent set $C$ of the coordinate forms restricted to $L$, forbid $C\setminus\{\min_w C\}$. Equal or proportional forms retain their distinct indices. Write $\mathcal F_w$ for the inclusion-maximal subsets of $[n]$ containing no forbidden set and $Y_w$ for the union of the coordinate spaces supported on these facets.

The variety $X_L$ is a homogeneous cone, pure of dimension $d$, and

$$
\deg X_L=\deg Y_w=|\mathcal F_w|.
$$

For each cone, dimension means the Krull dimension of its affine coordinate ring $A$, and purity means every irreducible component has that dimension. Degree is the value at $t=1$, after cancellation, of $(1-t)^d\sum_{q\geq 0}\dim_{\mathbb C}(A_q)t^q$ with every variable of degree one. For $n=0$ both cones consist of the unique point of $\mathbb C^0$ and have degree one.

## Depends on

- [Zariski closure](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/affine-tangent/zariski-closure.md) and [affine coordinate ring](../../../../AlgebraicGeometry/varieties-and-projective-geometry/affine-varieties-and-polynomial-maps/regular-functions-on-algebraic-sets/affine-coordinate-ring.md)
- [Representations of matroids over division rings](../../../../Combinatorics/matroid-theory/representability-of-matroids/representations-of-matroids-over-division-rings.md) over $\mathbb C$, and [facets](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-facet.md)
- [Krull dimension](../../../local-rings/krull-dimension/krull-dimension.md) and [Hilbert series](../../../syzygies-and-resolutions/multigraded-hilbert-series/hilbert-series.md) with all weights one

## Proof depends on

- [Broken circuit facets for indexed nonzero forms](broken-circuit-facets-for-indexed-nonzero-forms.md) and [multiplicity of the broken circuit coordinate cone](multiplicity-of-the-broken-circuit-coordinate-cone.md)
- [Fewer subspaces than field elements](../../../../LinearAlgebra/linear-maps-and-duality/a-small-union-of-proper-subspaces-cannot-cover/fewer-subspaces-than-field-elements.md) for the nonempty torus locus
- [Krull dimension equals transcendence degree](../../../local-rings/units-residues-dimension-and-depth-of-local-ring/ring-krull-dim-eq-to-enat-trdeg-of-finit.md) for the reciprocal cone
- [Multigraded Hilbert–Serre theorem](../../../syzygies-and-resolutions/hilbert-serre.md) for rationality of the Hilbert series

## Expansion

Use inversion on the dense open torus locus for dimension and irreducibility, and scaling for homogeneity. The degree comparison needs a separate argument. Develop the projection and limiting slice for deletion and contraction, then compare the degree recurrence with the facet count. Treat coloops separately. A contraction creating a zero form gives the empty reciprocal space of degree zero, not the point for an empty index set.

Alternatively, a degeneration to the broken circuit ideal established independently of the degree comparison would allow transfer by [invariance of the Hilbert function](initial-hilbert-function.md). [Containment of the broken circuit ideal](broken-circuit-initial-containment.md) alone does not establish this degeneration.

## Sources

- For the reciprocal space and degree comparison in the loopless case: Nicholas Proudfoot and David Speyer, *A broken circuit ring*, Beitr. Algebra Geom. 47 (2006), no. 1, 161–166, [arXiv:math/0410069v2](https://arxiv.org/pdf/math/0410069v2), §§1–2, pp. 1–3, and §3, Lemma 2 and its proof including Theorem 3, pp. 3–4 (not read; unverified).
- For dimension and multiplicity of a Stanley–Reisner ring: Winfried Bruns and Aldo Conca, *Gröbner bases and determinantal ideals*, in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66, [arXiv:math/0302058v3](https://arxiv.org/pdf/math/0302058v3), §6, Lemma 6.1 and its proof, p. 40 (not read; unverified).
