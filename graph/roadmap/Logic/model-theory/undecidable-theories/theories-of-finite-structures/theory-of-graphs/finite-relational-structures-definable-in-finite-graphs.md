# Finite relational structures are Σ₁-elementarily definable in finite undirected graphs

For every finite relational first-order language $L$ with equality, the class $\mathrm{F\text{-}LStructures}$ of all finite nonempty $L$-structures is [$\Sigma_1$-elementarily definable](sigma-k-elementary-definability.md) (without parameters) in the class $\mathrm{F\text{-}SymGraphs}$ of all finite nonempty [undirected graphs](first-order-theory-of-graphs.md) in the language $\{E\}$ without equality.

## Remarks

The source's claims beyond the statement above. In the proof of Theorem 4.2, Nies builds for each finite $L$-structure $\mathbf{A}$ a finite undirected graph $G_{\mathbf{A}}$ using induced even cycles $\mathrm{Cyc}_k(x)$ for $k \ge 3$ and chains of length $N + 2i$, where $N = 4(2m + 1) + 8$ and $m$ is the number of non-equality relation symbols of $L$, so that $\varphi_{R_0}$ gives the identity relation on the definable domain $U_{\mathbf{A}}$ (pp. 18–20). In the proof of Theorem 4.3, Nies notes that the same construction defines $\mathrm{F\text{-}LStructures}$ in $\mathrm{F\text{-}SymGraphs}^{\ge 3}$, the class of finite undirected graphs with at least $3$ vertices (p. 20), and in Corollary 4.5 notes that $G_{\mathbf{A}}$ can be built as a bipartite graph because all cycles and chains used have even length (p. 21). Nies credits ideas used in the construction to M. Lerman, *Degrees of Unsolvability*, Springer, 1983 (not read; unverified) (p. 18).

## Depends on

- [The first-order theory of graphs](first-order-theory-of-graphs.md)
- [Σ_k-schemes and Σ_k-elementary definability](sigma-k-elementary-definability.md)

## Proof depends on

None.

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the published PDF posted by the author at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf>: Section 4, proof of Theorem 4.2, pp. 18–20 (including Figure 1), proof of Theorem 4.3, p. 20, and Corollary 4.5, p. 21.
