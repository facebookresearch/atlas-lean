# Removal of codimension-one Hausdorff-null sets

Let $n\ge2$, $1\le p<\infty$, and $\Omega\subseteq\mathbb R^n$ be open. Suppose $E$ is relatively closed in $\Omega$ (so $\Omega\setminus E$ is open) and $\mathcal H^{n-1}(E)=0$. Then $E$ has $n$-dimensional Lebesgue measure zero and restriction identifies the unrestricted first-order Sobolev spaces

$$
W^{1,p}(\Omega)\ \longrightarrow\ W^{1,p}(\Omega\setminus E).
$$

In particular, each $u\in W^{1,p}(\Omega\setminus E)$ extends to a unique almost-everywhere class $U\in W^{1,p}(\Omega)$. For every coordinate $i$, $D_iU$ restricts to $D_i u$ almost everywhere on $\Omega\setminus E$. Thus arbitrary values assigned to the function or its weak derivatives on $E$ do not change their Lebesgue classes or their norms.

Equivalently, for each such $u$ there are $v_j\in C^\infty(\Omega)\cap W^{1,p}(\Omega)$ with

$$
\bigl\|v_j|_{\Omega\setminus E}-u\bigr\|_{W^{1,p}(\Omega\setminus E)}\longrightarrow0.
$$

No zero boundary values are required.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative of order `m` on a set](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Hausdorff measure](../d-dimensional-hausdorff-measure/hausdorff-measure.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Hausdorff measure](../d-dimensional-hausdorff-measure/hausdorff-measure.md): for each coordinate direction $e_i$, let $\pi_i$ delete coordinate $i$. Projection cannot increase the diameters of the sets in a Hausdorff cover, so $\mathcal H^{n-1}(\pi_i E)=0$.
- [Hausdorff measure on Euclidean space](../../euclidean-hausdorff-measure/hausdorff-measure-eq-smul-volume.md): in $e_i^\perp\cong\mathbb R^{n-1}$ the projected set therefore has zero $(n-1)$-dimensional Lebesgue measure. A line $z+\mathbb R e_i$ with $z\notin\pi_i E$ misses $E$ altogether.
- [Absolutely continuous function on an interval](../../../real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): discard also the exceptional transverse base points from the coordinate-line characterization on $\Omega\setminus E$ (Theorem 2.36). On the remaining lines each compact segment inside $\Omega$ misses $E$, and the absolutely continuous slices and their derivatives are unchanged.
- [Product integral as an iterated integral](../../../integration/iterated-integrals/product-integral-as-an-iterated-integral.md): first work in bounded coordinate boxes: lines through the null set of transverse base points contribute zero volume. On the other lines, one-dimensional integration by parts against compactly supported tests gives the same weak partials as before deletion. Integrating in the transverse variable gives the weak derivative identity on $\Omega$. The original $L^p$ bounds are unchanged across the null set.
- [Meyers–Serrin theorem (H = W)](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md): approximate the extended class in the Sobolev norm by smooth functions on the original open set and then restrict. Finite $p$ is used for this density step.
- [Completeness of Sobolev spaces on open domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): conversely, smooth approximants whose restrictions converge on $\Omega\setminus E$ are Cauchy on $\Omega$: integrating their differences and first derivatives gives the same norms since $E$ is null. Their limit restricts to $u$.

## Expansion

Supply the local coordinate-line characterization in Theorem 2.36, with a null set of transverse base points for each direction and absolute continuity on every compact segment on the remaining lines.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.6, Remark 2.41, p. 60, definition and removability assertion](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=63); [Theorem 2.36, p. 55, coordinate-line characterization](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=58); [Theorem 1.21, p. 19, smooth density for finite exponents](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=22).
