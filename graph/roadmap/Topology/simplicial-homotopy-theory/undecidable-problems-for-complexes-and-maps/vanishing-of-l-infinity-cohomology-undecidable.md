# Vanishing of ℓ∞-cohomology is undecidable for finitely presented groups and finite simplicial complexes

For every $n \ge 1$ there is no algorithm that decides whether the $\ell^\infty$-cohomology in degree $n$ with real coefficients vanishes, either for the group given by a finite presentation or for a given finite simplicial complex.

Let $X$ be a connected CW complex with fundamental group $G$, and let $V$ be a normed real vector space. Let $\ell^\infty(G, V)$ be the $\mathbb{R}[G]$-module of functions $G \to V$ with bounded image. The $\ell^\infty$-*cohomology* $H^\bullet_{(\infty)}(X; V)$ of $X$ is the cohomology of $X$ with coefficients in the local system $\ell^\infty(G, V)$; for a group $G$, $H^\bullet_{(\infty)}(G; V)$ is the group cohomology $H^\bullet(G; \ell^\infty(G, V))$. When $X$ has a finite $m$-skeleton, $H^k_{(\infty)}(X; V)$ for $k < m$ is the cohomology of the complex of cellular cochains on the universal cover of $X$ whose values are bounded, Gersten's original definition.

**Theorem (Milizia).** For every $n \ge 1$ the following algorithmic problems are undecidable:

1. given a finite presentation $\langle S \mid R \rangle$, decide whether $H^n_{(\infty)}(\langle S \mid R \rangle; \mathbb{R}) = 0$;
2. given a finite simplicial complex $X$, decide whether $H^n_{(\infty)}(X; \mathbb{R}) = 0$.

Conventions: a finite simplicial complex is described by its vertex set and the list of its simplices; the degree $n$ is fixed. The source proves finer statements for complexes of each fixed dimension. Gersten introduced $\ell^\infty$-cohomology to bound Dehn functions; for a finitely presented group, vanishing in degree $2$ for all normed coefficients characterizes hyperbolicity (Mineyev).

## Depends on


- [Integral singular homology](../../algebraic-topology/homology-cohomology/hurewicz-theorem/integral-homology.md)
- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [ℓ∞-cohomology of a space with real coefficients](space-l-infinity-cohomology.md)

## Proof depends on


- [Cellular cochains bounded on deck orbits compute ℓ∞-cohomology](cellular-l-infinity-cohomology.md)
- [Torus products have nonzero ℓ∞-cohomology for infinite fundamental group](l-infinity-torus-product-nonvanishing.md)
- [ℓ∞-cohomology is invariant under passage to finite-index subgroups](l-infinity-finite-index-invariance.md)
- [Adian–Rabin theorem: Markov properties of finitely presented groups are undecidable](../../../GroupTheory/presentations-and-decision-problems/isomorphism-recognition-and-search-problems/markov-properties-of-finite-presentations/adian-rabin-theorem.md)

## Expansion

Proposition 7.1 supplies the common nonvanishing input. In degree one, distance from a fixed vertex in the lifted $1$-skeleton is unbounded, but its cellular coboundary is bounded by $1$ in absolute value on edges. There are finitely many orbits of vertices, so orbitwise boundedness in degree zero is equivalent to uniform boundedness. Every primitive differs from the distance function by a constant, so none is bounded on orbits. For a positive-dimensional torus factor, the proof tests the product cocycle on products of long shortest paths with cubical boxes. The ratio of its value to the boundary norm grows without bound, while the boundary cells lie in finitely many deck orbits.

**Finite presentations (Theorem 7.2).** From a finite presentation of $H$, construct one of $G=\mathbb Z^{n-1}\times H$ by adjoining $n-1$ mutually commuting generators and requiring them to commute with the generators of $H$. If $H$ is infinite, use a cellular $K(H,1)$ with finite $1$-skeleton and take its product with the $(n-1)$-torus. A $K(H,1)$ here is a connected CW complex with fundamental group $H$ and contractible universal cover. The product is a $K(G,1)$, so its ℓ∞-cohomology agrees with that of $G$ (Remark 2.3), and Proposition 7.1 gives nonvanishing. If $H$ is finite, apply finite-index invariance to $\mathbb Z^{n-1}\times\{1\}$. Its classifying space is the $(n-1)$-torus, which has no $n$-cells, so its degree-$n$ ℓ∞-cohomology vanishes. Thus a vanishing test would decide finiteness. The linked Adian–Rabin theorem applies because finiteness is invariant under isomorphism, the trivial group is finite and finitely presented, and no finite group contains the finitely presented group $\mathbb Z$.

**Finite simplicial complexes (Theorem 7.3, $1\le n<m$, in particular $m=n+1$).** The external input is Novikov’s sequence: for each integer $d\ge 6$ an algorithm outputs a finite $d$-dimensional simplicial complex $Y_i$ on input $i\ge 0$, each $Y_i$ is either contractible or has infinite fundamental group, and no algorithm decides the contractible case from the index. Milizia invokes this result from Section 10 of Volodin, Kuznetsov and Fomenko rather than proving it. Choose $d\ge\max\{6,m-n+1\}$, compute a triangulation of $(S^1)^{n-1}\times Y_i$, and take its $m$-skeleton $X_i$. Because $m\ge 2$, this inclusion preserves the fundamental group, and because $n+1\le m$, it preserves the lifted cells and coboundaries needed in degree $n$. Thus the cellular computation identifies the degree-$n$ ℓ∞-cohomology of $X_i$ with that of the full product. Proposition 7.1 gives nonvanishing when $\pi_1(Y_i)$ is infinite. If $Y_i$ is contractible, the full product is homotopy equivalent to the $(n-1)$-torus, so its degree-$n$ ℓ∞-cohomology vanishes. A vanishing test would therefore decide which $Y_i$ are contractible.

## Sources

- Francesco Milizia, *$\ell^\infty$-cohomology: amenability, relative hyperbolicity, isoperimetric inequalities and undecidability*, J. Topol. Anal. 18 (2026), no. 6, 1645–1674 (online 2025), https://doi.org/10.1142/S1793525325500268, read in the copy arXiv:2107.09089v4: the statement is Theorem 1.6 there, the definitions are in its introduction, and the proof, with the nonvanishing result for infinite fundamental groups (Proposition 7.1), is in Section 7 ("Some undecidable algorithmic problems"), with the finer statements for complexes of fixed dimension in Theorem 7.3, whose proof uses Novikov's sequence of complexes from Section 10 of the survey of Volodin, Kuznetsov and Fomenko.
- I. A. Volodin, V. E. Kuznetsov and A. T. Fomenko, *The problem of discriminating algorithmically the standard three-dimensional sphere*, Russian Math. Surveys 29 (1974), no. 5, 71–172, https://doi.org/10.1070/RM1974v029n05ABEH001296, whose Section 10 gives Novikov's sequence of complexes used for clause 2; cited beside the copy read above.
