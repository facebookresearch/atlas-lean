# Alexander duality

Let $n \ge 0$ and let $K$ be a compact, nonempty, proper subspace of the sphere $S^n$ that is *locally contractible*: for each $x \in K$ and each neighborhood $U$ of $x$ in $K$ there is a neighborhood $V \subseteq U$ of $x$ such that the inclusion $V \hookrightarrow U$ is nullhomotopic. Then for every integer $i$

$$
\tilde H_i(S^n \setminus K; \mathbb{Z}) \cong \tilde H^{\,n-i-1}(K; \mathbb{Z}),
$$

where $\tilde H_i$ is [reduced singular homology](../homology-cohomology/singular-homology/reduced-homology.md) and $\tilde H^j$ is reduced singular cohomology, the cohomology of the dual $\operatorname{Hom}(-, \mathbb{Z})$ of the augmented singular chain complex; $\tilde H^j = H^j$ for $j > 0$.

## Depends on

- [Reduced homology groups H̃_n(X) of a nonempty space, from the augmented singular chain complex](../homology-cohomology/singular-homology/reduced-homology.md)
- [Singular cohomology with coefficients in an abelian group](../homology-cohomology/singular-cohomology-coefficients.md)

## Proof depends on

- [Long exact sequence of reduced homology of a pair: for a nonempty subspace $A$ of $X$, $\cdots \to \tilde H_n(A) \to \tilde H_n(X) \to H_n(X, A) \to \tilde H_{n-1}(A) \to \cdots$ is exact](../homology-cohomology/singular-homology/reduced-homology-long-exact-sequence-pair.md)
- [Homology groups of spheres](../homology-cohomology/singular-homology/homology-of-spheres.md)
- [Poincaré duality for noncompact manifolds: H^k_c(M; R) ≅ H_{n−k}(M; R) for an R-oriented n-manifold M](poincare-duality-noncompact.md)

## Expansion

This page becomes ready once:

- Proof prerequisite: for a compact, locally contractible subspace $K$ of a closed orientable $n$-manifold $M$, $H_i(M, M \setminus K; \mathbb{Z}) \cong H^{n-i}(K; \mathbb{Z})$ for all $i$ (Hatcher, Theorem 3.44), which is not yet stated.
- Proof prerequisite: a compact subspace $K$ of $\mathbb{R}^n$ is a retract of some neighborhood if and only if $K$ is locally contractible in the weak sense above (Hatcher, Theorem A.7, p. 525), which is not yet stated.

## Sources

- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html), Cambridge University Press, 2002, §3.3, Corollary 3.45 (p. 255): "If K is a compact, locally contractible, nonempty, proper subspace of Sⁿ, then H̃ᵢ(Sⁿ − K; Z) ≈ H̃ⁿ⁻ⁱ⁻¹(K; Z) for all i"; its proof uses Theorem 3.44 and, through it, Theorem A.7, whose weak sense of local contractibility is the one stated above; §3.1, "Reduced Groups" (p. 199), for reduced cohomology.
