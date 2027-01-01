# The Alexander–Newman theorem on stellar moves

Let $n\ge 0$ be an integer. Two finite simplicial complexes $K$ and $L$ of dimension $n$ are PL homeomorphic if and only if they are stellar equivalent. Here dimension $n$ means that the largest face has $n+1$ vertices. Thus the moves connecting the complexes may include both stellar subdivisions and their inverses, as well as relabellings. There is no manifold hypothesis.

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Largest face size](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/top-card.md)
- [PL homeomorphism of finite simplicial complexes](pl-homeomorphism-of-complexes.md)
- [Stellar equivalence of finite simplicial complexes](stellar-equivalence.md)

## Proof depends on

None.

## Expansion

The difficult direction reduces to connecting a complex $K$ to any subdivision $K'$ of it by stellar moves. In the proof of Theorem 4.5, Lickorish cuts $K$ and $K'$ by hyperplanes to obtain a common cell subdivision, then triangulates its top-dimensional cells by coning their subdivided boundaries. Induction on dimension and the number of cuts relates this triangulation by stellar moves to both $K$ and $K'$.

Separate the argument that turns a stellar ball into a cone without changing its boundary (Theorem 3.6), the gluing step for the two parts of a cut cell (Theorem 3.9 in the proof of Theorem 4.5), and the passage from subdivisions of individual simplices to a subdivision of the whole complex (Lemma 4.4). The last step of Theorem 4.5 supplies the common subdivision by cuts.

## Sources

- W. B. R. Lickorish, [*Simplicial moves on complexes and manifolds*](https://arxiv.org/pdf/math/9911256v1), Geometry & Topology Monographs 2 (1999), 299–320, §§3–4, especially Theorems 3.6 and 3.9, Lemma 4.4 and Theorem 4.5 with its proof, pp. 311–312.
- G. Kuperberg, [*Algorithmic homeomorphism of 3-manifolds as a corollary of geometrization*](https://arxiv.org/pdf/1508.06720v4), Pacific Journal of Mathematics 301 (2019), 189–241, Theorem 3.2 and the discussion on pp. 5–6 of the linked version, for the attribution to Alexander and Newman.
