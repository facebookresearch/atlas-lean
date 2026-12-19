# Extendability from a fixed wedge into a sphere or a wedge of two spheres is undecidable

There is a fixed integer $m$ such that, for every fixed integer $l>1$, the following problem is [undecidable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

Let $Y_l=S^l$ for even $l$ and $Y_l=S^l\vee S^l$ for odd $l$, where $S^l$ is the boundary of the $(l+1)$-simplex, and let $V^{2l-1}_m$ be the wedge of $m$ copies of $S^{2l-1}$. The input is a [finite simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md) $X$ of dimension at most $2l$, a specified subcomplex that is a subdivision of $V^{2l-1}_m$, and a simplicial map $\beta:V^{2l-1}_m\to Y_l$ on the specified subdivision. Decide whether $\beta$ extends to a PL map $X\to Y_l$.

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Solvability of symmetric and skew quadratic integer systems is undecidable](quadratic-diophantine-systems-undecidable.md)
- [Quadratic systems are equivalent to homotopy left divisibility](quadratic-systems-and-homotopy-left-divisibility.md)
- [Extension over a mapping cylinder is equivalent to homotopy left divisibility](mapping-cylinder-extension-equivalence.md)

## Expansion

- Prove that the two maps associated with an integer system in the [quadratic-system equivalence](quadratic-systems-and-homotopy-left-divisibility.md) admit effectively constructible simplicial representatives on a common subdivision of their domain (stated without proof in Skopenkov, 2023, Section 1, proof of Theorem 1.2).
- Prove that the mapping cylinder of a simplicial map from a subdivision of $V^{2l-1}_m$ to a subdivision of a finite wedge of $l$-spheres admits a triangulation of dimension at most $2l$ (not covered in Skopenkov, 2023, Section 1, proof of Theorem 1.2).

## Sources

A. Skopenkov, Extendability of simplicial maps is undecidable, Discrete Comput. Geom. 69, 250–259, 2023, [published version](https://doi.org/10.1007/s00454-022-00454-0), arXiv:2008.00492v2: Section 1, Theorem 1.2 and its proof.
