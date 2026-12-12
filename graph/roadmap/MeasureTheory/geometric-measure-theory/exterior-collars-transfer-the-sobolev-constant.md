# Exterior collars transfer the Sobolev constant to surface area

Fix $n\ge2$, put $q=n/(n-1)$ and let $C>0$ be any constant for which the homogeneous endpoint Sobolev inequality

$$
\|u\|_{L^q(\mathbb R^n)}\le C\int_{\mathbb R^n}|\nabla u|\,dx
$$

holds for all real $u\in W^{1,1}(\mathbb R^n)$. Here the integral uses the Euclidean length of the weak gradient and Lebesgue measure. Then **the same $C$** satisfies

$$
|\Omega|^{(n-1)/n}\le C\,\mathcal H^{n-1}(\partial\Omega)
$$

for every bounded domain $\Omega\subset\mathbb R^n$ with smooth boundary. Here $|\Omega|$ is volume and $\mathcal H^{n-1}$ is normalized to give ordinary Euclidean surface area.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [The space $L^p$ of a measure](../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Has Smooth Boundary](../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Normalized Hausdorff measure](../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/normalized-hausdorff-measure.md)

## Proof sketch

For $\varepsilon>0$ let $d(x)=\operatorname{dist}(x,\Omega)$, and define on all of $\mathbb R^n$

$$
u_\varepsilon(x)=\max\{1-d(x)/\varepsilon,0\},\qquad
A_\varepsilon=\{x:0<d(x)<\varepsilon\}.
$$

This function is one on $\overline\Omega$, zero where $d\ge\varepsilon$, and compactly supported since $\Omega$ is bounded. It is $1/\varepsilon$-Lipschitz, so belongs to $W^{1,1}$. Its weak gradient agrees almost everywhere with the classical gradient, whose Euclidean length at a differentiability point is at most $1/\varepsilon$. At differentiability points where the value is zero or one the gradient vanishes, since those are global extrema. Consequently $|\nabla u_\varepsilon|\le\varepsilon^{-1}\mathbf 1_{A_\varepsilon}$ almost everywhere. Applying the assumed inequality gives

$$
|\Omega|^{1/q}\le \|u_\varepsilon\|_q\le C\int |\nabla u_\varepsilon|\,dx
\le C\,\frac{|A_\varepsilon|}{\varepsilon}.
$$

For a smooth compact boundary the **one-sided** collar volume divided by its width tends to surface area. In outward normal coordinates the volume Jacobian tends uniformly to one as the normal distance tends to zero. Taking $\varepsilon\downarrow0$ yields the stated bound without changing $C$; no equality for the cutoff gradient is needed.

## Proof depends on

- [The distance to a set is 1-Lipschitz](../../Topology/metric-spaces/distance-to-a-set.md): the Lipschitz bound on the distance gives the cutoff slope bound.
- [The distance to a nonempty set vanishes exactly on its closure](../../Topology/metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md): the zero-distance set is the closure, so the boundary value of the cutoff is also one.

## Expansion

Supply the identification of the weak and almost-everywhere classical gradients of a compactly supported Lipschitz cutoff, and the one-sided collar formula for a smooth compact boundary: the outward normal map parametrizes a sufficiently thin exterior layer with volume Jacobian tending uniformly to one.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.1, Remark 3.9, exterior distance cutoff, p. 67](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=70); [gradient estimate, collar limit and transfer of the constant, p. 68](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=71).

## Related topics

- [Gagliardo–Nirenberg–Sobolev inequality on Euclidean space](../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md): its endpoint is the input inequality.
- [Isoperimetric inequality](../../Geometry/convex-geometry/convex-bodies/extremal-volume-and-area-bounds/isoperimetric-inequality.md): a planar sharp bound with a circle equality criterion, rather than this implication.
