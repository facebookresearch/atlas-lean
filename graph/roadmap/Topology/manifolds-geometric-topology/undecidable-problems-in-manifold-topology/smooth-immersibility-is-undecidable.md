# Smooth immersibility of manifolds in Euclidean space is undecidable in a range of even codimension

Let $n \ge 4$ and $m < n$ with $n - m$ even and $5m \ge 4n$. There is no algorithm that decides whether a given smooth $m$-manifold immerses in $\mathbb{R}^n$, even when only closed manifolds are allowed as inputs.

As in Section 2.2.1 of the source, a compact smooth $m$-manifold is given by a $C^1$ triangulation: a finite simplicial complex together with, for each top-dimensional simplex, a polynomial map with rational coefficients to some $\mathbb{R}^N$, such that the derivatives are nonsingular and the maps on adjacent simplices patch together to a $C^1$ immersion; whether such data defines a closed manifold, or a manifold with boundary, can be decided from it. An *immersion* of a smooth manifold $M$ in $\mathbb{R}^n$ is a smooth map whose differential is injective at every point.

**Theorem (Manin–Weinberger).** Let $n \ge 4$ and $m < n$ be natural numbers.

1. If $n - m$ is even and $5m \ge 4n$, then there is no algorithm that decides whether a given smooth $m$-manifold immerses in $\mathbb{R}^n$; this remains true when only closed manifolds are considered.
2. If $n - m = 2$ and $n \ge 10$, then there is no algorithm that decides whether a given PL $m$-manifold has a locally flat PL immersion in $\mathbb{R}^n$.

Conventions: the dimensions $m$ and $n$ are fixed and the manifold is the input. The same theorem of the source states decidability in the complementary cases it settles: smooth immersibility is decidable when $n - m$ is odd or $3m \le 2n - 1$, PL immersibility when $n - m \ne 2$, and not necessarily locally flat PL immersibility when $n - m = 2$; some pairs with $n - m$ even remain open.

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Closed manifold, not required to be connected](../closed-topological-manifold.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

- Prove that for $m < n$, an oriented smooth $m$-manifold $M$ immerses smoothly in $\mathbb{R}^n$ if and only if its tangent classifying map $M\to\mathrm{BSO}_m$ lifts up to homotopy through the map from the oriented Grassmannian $\mathrm{Gr}^+_m(\mathbb{R}^n)$ classifying the tautological bundle (used without proof in Manin and Weinberger, arXiv:1812.09413v4, Section 3, proof of Theorem 3.1, p. 11, citing Hirsch 1959).
- Prove that for $m < n$, a PL $m$-manifold $M$ has a locally flat PL immersion in $\mathbb{R}^n$ if and only if its PL tangent microbundle admits a locally standard monomorphism into the trivial rank-$n$ PL bundle (used without proof in Manin and Weinberger, arXiv:1812.09413v4, Section 3, proof of Theorem 3.1, p. 11, citing Haefliger and Poenaru 1964).
- Prove that the stabilization map of Stiefel manifolds $V_m(\mathbb{R}^n) \to V_{m+1}(\mathbb{R}^{n+1})$ is $(n - 1)$-connected (used without proof in Manin and Weinberger, arXiv:1812.09413v4, Section 3, proof of Theorem 3.1, p. 11).
- Prove that deciding whether a finite system of bilinear quadratic Diophantine equations $\sum_{1 \le i < j \le r} a_{ij}^{(k)} x_i x_j = b_k$ has an integer solution is undecidable (used without proof in Manin and Weinberger, arXiv:1812.09413v4, Section 3, equation (3.4), p. 13, citing Čadek et al. 2014, Lemma 2.1).
- Prove that for even $c \ge 2$, the Euler class $\eta \in H^c(\mathrm{BSO}_c; \mathbb{Z})$ and the pullback $\tilde{p} \in H^{2c}(\mathrm{BSO}_c; \mathbb{Z})$ of the degree-$2c$ Pontryagin class satisfy $n_3 \eta^2 = n_4 \tilde{p}$ for some nonzero integers $n_3, n_4$ (stated without proof in Manin and Weinberger, arXiv:1812.09413v4, Section 3, p. 14).
- Prove that for even $c \ge 2$, the homotopy group $\pi_{2c-1}(\mathrm{BSO}_c)$ is finite (stated without proof in Manin and Weinberger, arXiv:1812.09413v4, Section 3, p. 14).
- Prove that for every finite $2c$-dimensional CW complex $X$, map $f \colon X \to \mathrm{BSO}$, and $q \ge 4c$, there exists a compact $(q + 1)$-dimensional smooth manifold with boundary $M$ homotopy equivalent to $X$ whose stable tangent classifying map is homotopic to $f$, such that $(M, \partial M)$ is $(q - 2c)$-connected and the stable tangent classifying map of $\partial M$ is homotopic to the composite $\partial M \hookrightarrow M \to \mathrm{BSO}$ (used without proof in Manin and Weinberger, arXiv:1812.09413v4, Section 3, p. 14, citing Wall 1966, Section 5).
- Prove that an oriented PL manifold $M$ admits a smoothing if and only if the classifying map $M \to \widetilde{\mathrm{BPL}}$ of its stable PL tangent bundle lifts to $\mathrm{BSO}$ (used without proof in Manin and Weinberger, arXiv:1812.09413v4, Section 3, p. 15, citing Hirsch and Mazur 1974, Part II).
- Prove that the homotopy fiber $\mathrm{PL}/\mathrm{O}$ of $\mathrm{BSO} \to \widetilde{\mathrm{BPL}}$ has finite homotopy groups (stated without proof in Manin and Weinberger, arXiv:1812.09413v4, Section 3, p. 16).

## Sources

- Fedor Manin and Shmuel Weinberger, *Algorithmic aspects of immersibility and embeddability*, Int. Math. Res. Not. IMRN 2024, no. 17, 12433–12454, https://doi.org/10.1093/imrn/rnae170, read in the copy arXiv:1812.09413v4, whose numbering is used here: the input model is Section 2.2.1; the statement is Theorem 3.1 at the start of Section 3 ("Immersibility"), clauses (ii) and (iv), with the decidable clauses (i) and (iii) and the reduction to lifting problems in its proof; the theorem is also quoted in Section 1.2.
