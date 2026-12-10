# Regular level sets are manifolds

Let `f : E → F` be `Cⁿ` (`1 ≤ n`) on an open set `U`
containing `f ⁻¹' {y}`, with surjective derivative at every point of `f ⁻¹' {y}`, and let `H` be
a finite-dimensional normed space with `dim H + dim F = dim E` (with `E` finite-dimensional and `F`
complete, over `𝕜 = ℝ` or `ℂ`). Then, with the charts of
`RegularLevelSet.chartedSpace`, the level set `f ⁻¹' {y}` is a `Cⁿ` manifold modelled on `H`.

## Notes

Regularity of a level set does not make its induced metric nondegenerate. Write the signature $(p,q)$ of a nondegenerate real quadratic form with $p$ the maximal dimension of a subspace on which it is negative definite. A pseudo-Riemannian metric of signature $(p,q)$ on a manifold $M$ is a smooth section $g$ of $S^2T^*M$ such that each $g_x$ is nondegenerate of signature $(p,q)$. For an immersion $i:N\to M$ into a pseudo-Riemannian manifold $(M,g)$, if $(i^*g)_x$ is nondegenerate for every $x$, its signature is constant on each connected component of $N$. If $(i^*g)_x$ is nondegenerate of constant signature for every $x\in N$, a condition that is not automatic, then $(N,i^*g)$ is a pseudo-Riemannian manifold.

For example, on the upper sheet of $\{-x_0^2+x_1^2+\dots+x_n^2=-1\}$ in $\mathbb R^{n+1}$, the tangent space at $v$ is the orthogonal of the line $\mathbb Rv$ for the Lorentzian form $g_{1,n}$. Since $g_{1,n}$ is negative definite on $\mathbb Rv$, it restricts to a positive definite form on that tangent space: this is the hyperboloid model of real hyperbolic space. More generally, for $0\le p\le n$, the quadrics $\{g_{p,n-p+1}=+1\}$ and $\{g_{p+1,n-p}=-1\}$ in $\mathbb R^{n+1}$, with the restricted forms, are pseudo-Riemannian manifolds of signature $(p,n-p)$.

## Expansion

Derived here, not stated by the cited sources: for a regular level, the metric dual of the defining covector decides nondegeneracy.

Let $S=f^{-1}(c)$ be a regular level of a smooth real-valued function on a finite-dimensional pseudo-Riemannian manifold $(M,g)$ of signature $(r,s)$. At $x\in S$, let $n$ be the unique vector satisfying $g_x(n,\cdot)=df_x$. Then $n\ne0$ and $T_xS=\ker df_x=n^\perp$. The annihilator of this hyperplane is spanned by $df_x$; hence $(T_xS)^\perp=\mathbb R n$ and the radical of the restricted form is $T_xS\cap\mathbb R n$. If $g_x(n,n)=0$, the entire normal line lies **in** the tangent hyperplane and is exactly its radical. Otherwise $T_xM=\mathbb R n\mathbin{\perp\!\oplus}T_xS$: the restricted form is nondegenerate, of signature $(r-1,s)$ for a negative normal and $(r,s-1)$ for a positive normal. The pullback tensor is smooth; where the normal stays non-null its sign is locally constant. The criterion does not depend on the choice of defining function, since a different regular defining covector for the same hypersurface is a nonzero scalar multiple at the point.

For example, in $\mathbb R^{p+1}\times\mathbb R^q$ put $Q(x,y)=-\lVert x\rVert^2+\lVert y\rVert^2$ and let $B$ be its polar bilinear form, normalised by $B(v,v)=Q(v)$. At $Q(v)=-1$, $dQ_v(w)=2B(v,w)$ and $dQ_v(v)=-2$. Thus the entire quadric is regular with negative normal $2v$; its tangent metric has $p$ negative and $q$ positive directions. Every $A\in O(p+1,q)$ preserves $Q$ and $B$, takes $v^\perp$ onto $(Av)^\perp$, and has tangent map $w\mapsto Aw$. Its restriction is an isometry even if it exchanges components. In contrast, the punctured zero cone of an indefinite $B$ is also regular, but there the radial line is tangent and is exactly the radical. The vertex is not part of this comparison.

## References for the notes on induced metrics

- Frédéric Paulin, [*Groupes et géométries*, M2 AAG 2026–27, PDF of 10 December 2026](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=237), chapter 3, p. 237 (signature convention), and §3.1, pp. 237–241: pseudo-Riemannian metrics, Example (ii) on induced metrics and their possible degeneracy, Sub-example (b) on the hyperboloid, and the quadrics of equations (105) and (106). The notes index the quadrics by dimension and index.
- Sheet 7 of the Orsay course *Groups and geometry*, M2 AAG 2026–2027, [Exercise 1](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/td7-26.pdf), asks for the signature of the pseudo-hyperbolic space $H^{p,q}=\{v\in\mathbb R^{p+1,q}:g_{p+1,q}(v)=-1\}$ and for a proof that $O(p+1,q)$ acts on it isometrically; the sheet indexes the negative quadric by index and coindex.
