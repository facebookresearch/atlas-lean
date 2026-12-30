# Relative p-width of a compact manifold with boundary

Let $K$ be a connected compact smooth manifold of dimension $n+1$, with $3\le n+1\le 7$ and nonempty smooth boundary, and let $h$ be a Riemannian metric on $K$ whose coefficients are locally Lipschitz. Fix an integer $p\ge 1$. Write $I_k(K;\mathbb Z_2)$ for the $k$-dimensional integral flat chains modulo two supported in $K$: rectifiable chains of finite mass with rectifiable boundary of finite mass. Use relative cycle classes $[T]$ represented by $T\in I_n(K;\mathbb Z_2)$ such that $T-\partial Q$ is supported on $\partial K$ for some filling $Q\in I_{n+1}(K;\mathbb Z_2)$. Representatives that differ by an $n$-chain on $\partial K$ give the same class. Equip the class space with the relative flat metric, whose distance from $[T]$ to zero is

$$\mathcal F_{\mathrm{rel}}([T])=\inf\{\mathbf M_h(A)+\mathbf M_h(B): T+R=A+\partial B,\ A\in I_n(K;\mathbb Z_2),\ B\in I_{n+1}(K;\mathbb Z_2),\ R\in I_n(\partial K;\mathbb Z_2)\},$$

where $\mathbf M_h$ is mass for $h$. Relative mass on a Borel set $E\subset K$ is $\mathbf M_{\mathrm{rel}}([T];E)=\mathbf M_h(T\mathbin{\llcorner}(E\cap\operatorname{int}K))$, where $\llcorner$ denotes restriction. Let $\lambda$ be the degree-one singular cohomology class with $\mathbb Z_2$ coefficients that classifies the double cover of the relative cycle space by fillings, with the mass topology on the filling space. The two fillings of a class differ by the mod-two fundamental chain, which has multiplicity one on $K$. A relative $p$-sweepout is a map $\Psi$ from a nonempty finite cubical parameter complex $X$ to this class space, continuous for the relative flat metric, for which $\Psi^*(\lambda^p)\ne 0$ in $H^p(X;\mathbb Z_2)$; here $\lambda^p$ is the $p$-fold cup power. Such a sweepout has no concentration of mass if

$$\lim_{r\downarrow 0}\sup_{x\in X,\ y\in K}\mathbf M_{\mathrm{rel}}(\Psi(x);B_h(y,r))=0,$$

where $B_h(y,r)$ is the intrinsic metric ball in $K$. The compact relative $p$-width is

$$\omega_p(K,h)=\inf_{(X,\Psi)}\sup_{x\in X}\mathbf M_{\mathrm{rel}}(\Psi(x);K),$$

where the infimum runs over all such sweepouts with no concentration of mass, allowing $X$ to vary.

## Depends on

- [Almgren–Pitts min-max theory and the volume spectrum](almgren-pitts-min-max-theory.md)

## Proof depends on

None.

## Sources

- A. Song, "Existence of infinitely many minimal hypersurfaces in closed manifolds", Annals of Mathematics 197 (2023), 859–895, doi:10.4007/annals.2023.197.3.1; arXiv:1806.08816v2, Section 2.3, the compact width definition before equation (3) and the discussion of relative cycles before Definition 8, pp. 12–13.
