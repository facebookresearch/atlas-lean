# Broken circuit facets for indexed nonzero forms

Let $n\geq 0$ be an integer, let $L\subseteq\mathbb C^n$ be a linear subspace of dimension $d$, and fix a total order $w$ on $[n]=\{1,\ldots,n\}$. Suppose each coordinate form $\ell_i=x_i|_L$ is nonzero. The forms are indexed by their positions, even when two are equal or proportional.

A circuit is a set $C\subseteq[n]$ such that $(\ell_i)_{i\in C}$ is linearly dependent but every proper subfamily is independent. Its broken circuit is $C\setminus\{\min_w C\}$. Let $K_w$ be the simplicial complex of subsets of $[n]$ containing no broken circuit, and let $\mathcal F_w$ be its facets, the inclusion-maximal members of $K_w$.

For every $F\in\mathcal F_w$, the forms $\ell_i$ with $i\in F$, listed in order $w$, form a basis of the complex dual $L^*$. In particular, $K_w$ is pure: every facet has cardinality $d$. When $n=0$, the only facet is $\varnothing$ and the basis is empty.

## Depends on

- [Representations of matroids over division rings](../../../../Combinatorics/matroid-theory/representability-of-matroids/representations-of-matroids-over-division-rings.md) over $\mathbb C$, and [minimal dependence](../../../../Combinatorics/matroid-theory/matroid-circuits/minimal-dependence.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md) and [dimension](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Finite abstract simplicial complex](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md), [facet](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-facet.md) and [purity](../../../../Combinatorics/polytopes-simplicial-complexes/partitionable-and-interval-decomposable-complexe/is-pure.md)

## Proof depends on

- [Testing whether a finite list of functionals spans the dual](../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/evaluation-maps/span-range-eq-top-iff-injective-pi.md)
- [Dimension of the dual space](../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/natural-number-dimension-of-the-dual.md)

## Sources

The basis assertion is derived here. The references give context for the conventions.

- For broken circuits: Nicholas Proudfoot and David Speyer, *A broken circuit ring*, Beitr. Algebra Geom. 47 (2006), no. 1, 161–166, [arXiv:math/0410069v2](https://arxiv.org/pdf/math/0410069v2), §§1–2, pp. 1–3, and §3, Lemma 2 and its proof including Theorem 3, pp. 3–4 (not read; unverified).
- For dimension and multiplicity of a Stanley–Reisner ring: Winfried Bruns and Aldo Conca, *Gröbner bases and determinantal ideals*, in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66, [arXiv:math/0302058v3](https://arxiv.org/pdf/math/0302058v3), §6, Lemma 6.1 and its proof, p. 40 (not read; unverified).
