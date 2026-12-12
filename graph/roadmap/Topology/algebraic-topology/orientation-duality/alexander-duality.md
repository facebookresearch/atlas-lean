# Alexander duality

Let $n \ge 1$ and let $K$ be a compact, nonempty, proper subspace of the sphere $S^n$ that is *locally contractible*: for each $x \in K$ and each neighborhood $U$ of $x$ in $K$ there is a neighborhood $V \subseteq U$ of $x$ such that the inclusion $V \hookrightarrow U$ is nullhomotopic. Then for every integer $i$

$$
\tilde H_i(S^n \setminus K; \mathbb{Z}) \cong \tilde H^{\,n-i-1}(K; \mathbb{Z}),
$$

where $\tilde H_i$ is [reduced singular homology](../homology-cohomology/singular-homology/reduced-homology.md) and $\tilde H^j$ is reduced singular cohomology, the cohomology of the dual $\operatorname{Hom}(-, \mathbb{Z})$ of the augmented singular chain complex; $\tilde H^j = H^j$ for $j > 0$.

## Depends on

- [Reduced homology groups H̃_n(X) of a nonempty space, from the augmented singular chain complex](../homology-cohomology/singular-homology/reduced-homology.md)
- [Singular cohomology with coefficients in an abelian group](../homology-cohomology/singular-cohomology-coefficients.md)

## Sources

- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html), Cambridge University Press, 2002, §3.3, Corollary 3.45 (p. 255): "If K is a compact, locally contractible, nonempty, proper subspace of Sⁿ, then H̃ᵢ(Sⁿ − K; Z) ≈ H̃ⁿ⁻ⁱ⁻¹(K; Z) for all i"; its proof uses Theorem 3.44 and, through it, Theorem A.7, whose weak sense of local contractibility is the one stated above; §3.1, "Reduced Groups" (p. 199), for reduced cohomology.
