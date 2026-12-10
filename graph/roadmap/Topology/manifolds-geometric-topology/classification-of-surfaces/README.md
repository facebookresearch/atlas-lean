# Classification of surfaces

## The closed unit disc

- [Closed unit disc in the complex plane](closed-unit-disc.md)
- [Boundary point of the unit disc at a real parameter](bdy-pt-of-real.md)

## Classification of surfaces

- [Gluing relation for the orientable normal form](orientable-rel.md)
- [Gluing relation for the non-orientable normal form](non-orientable-rel.md)
- [Classification of compact surfaces](classification-of-surfaces.md)

## Noncompact surfaces

- [Which ends carry genus?](which-ends-carry-genus.md)

## Why a closed surface in three-space is orientable

The [classification of compact surfaces](classification-of-surfaces.md) describes surfaces as abstract spaces. Embedding in three-space imposes a further restriction: a closed nonorientable surface, including the Klein bottle, admits no topological embedding into $\mathbb R^3$. Closed means compact and without boundary. The obstruction applies to homeomorphisms onto subspaces, with no smoothness or local-flatness assumption on the embedding.

Hatcher’s Corollary 3.45 gives Alexander duality for a locally contractible compact set $K$ in $S^n$, provided neither $K$ nor its complement is empty. With integer coefficients it identifies $\widetilde H_i(S^n\setminus K)$ with $\widetilde H^{n-i-1}(K)$. Corollary 3.46 gives a restriction on the integral homology of a compact locally contractible subset of $\mathbb R^n$ with $n\ge1$: it vanishes in degrees at least $n$, and has no torsion in degrees $n-1$ and $n-2$.

For a connected closed $m$-manifold, Hatcher’s Corollary 3.28 identifies the torsion subgroup of the integral homology in degree $m-1$: it is $0$ in the orientable case and $\mathbb Z/2$ in the nonorientable case. The example following Corollary 3.46 uses this to rule out embeddings of closed nonorientable $m$-manifolds in $\mathbb R^{m+1}$.

## Sources

- Frédéric Paulin, [*Topologie, analyse et calcul différentiel*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=11), ENS 2008–09, §1.2, p. 11 (the orientability restriction for closed surfaces in three-space).
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=264), §3.3, [Corollary 3.28, p. 238](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=247), Corollary 3.45 on p. 255, and Corollary 3.46 and its nonembedding example on p. 256.
- [Computing the end space from a compact exhaustion](ends-from-compact-exhaustion.md)
