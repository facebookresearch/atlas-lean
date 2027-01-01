# Effective homology-sphere realization of the word-problem family

**Lemma (Poonen, §7.1).** Fix an integer $n \ge 5$ and a finite presentation of a group $G$ with undecidable word problem. Write $S^n$ for the $n$-dimensional unit sphere. There is an algorithm that takes a word $w$ in the generators of $G$ and their inverses and returns a finite simplicial complex $X_w$. Its geometric realization $|X_w|$ is a closed $n$-manifold whose integral singular homology is isomorphic in every degree to that of $S^n$. The fundamental group of $|X_w|$ is trivial exactly when $w$ represents the identity in $G$.

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Closed manifold, not required to be connected](../closed-topological-manifold.md)
- [Integral singular homology](../../algebraic-topology/homology-cohomology/hurewicz-theorem/integral-homology.md)
- [Unit sphere in Euclidean space](../annulus-theorem/sph.md)

## Proof depends on

- [Reduction from the word problem to triviality with vanishing low-degree group homology](word-problem-reduction-to-triviality-with-vanishing-group-homology.md)

## Sources

- Bjorn Poonen, *Undecidable problems: a sampler*, in *Interpreting Gödel: Critical Essays*, Cambridge University Press, 2014, pp. 211–241, https://doi.org/10.1017/CBO9780511756306.015; §7.1, [arXiv:1204.0299v2](https://arxiv.org/pdf/1204.0299v2), p. 10, the construction of $G_w$ and the effective construction of $X_w$ immediately before the two cases for $w$.
