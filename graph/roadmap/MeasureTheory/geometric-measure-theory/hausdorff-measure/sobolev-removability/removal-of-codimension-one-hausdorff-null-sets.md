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

- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): relative closedness means closedness in the open domain with its induced topology.
- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative of order `m` on a set](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Hausdorff measure](../d-dimensional-hausdorff-measure/hausdorff-measure.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Firm nonexpansiveness of the convex projection](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection-firmly-nonexpansive.md): projecting onto the closed coordinate hyperplane $e_i^\perp$ is $1$-Lipschitz. Identifying it isometrically with $\mathbb R^{n-1}$ gives the coordinate-deletion map $\pi_i$; projecting a Hausdorff cover cannot increase its diameters. Hence $\mathcal H^{n-1}(\pi_i E)=0$.
- [Hausdorff measure on Euclidean space](../../euclidean-hausdorff-measure/hausdorff-measure-eq-smul-volume.md): the projected set has zero Lebesgue measure in $\mathbb R^{n-1}$. For $z\notin\pi_i E$, the whole coordinate line through $z$ avoids $E$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): apply the forward direction of Theorem 2.36 on a countable cover by boxes compactly contained in $\Omega\setminus E$. For each direction discard the union of their exceptional base sets and the Fubini exceptions for equality of representatives on overlaps. On each remaining line the local continuous representatives agree on overlapping intervals, since they agree almost everywhere there. Each compact segment in $\Omega$ on a line missing $E$ is covered by finitely many such intervals. The slices thus remain locally absolutely continuous, with the original derivative, on that line. Apply one-dimensional integration by parts with a smooth compactly supported test.
- [Product integral as an iterated integral](../../../integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): in a bounded coordinate box, the set over null transverse base points is null by the product formula, so $E$ itself is null by countable covering. Extend the function and its candidate partial derivatives by zero on $E$. Integrating the slice identities on boxes compactly contained in $\Omega$ gives the local weak derivative identities there, hence on $\Omega$. The original $L^p$ bounds are unchanged.
- [Meyers–Serrin theorem (H = W)](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md): approximate the extended class in the Sobolev norm by smooth functions on the original open set and then restrict. Finite $p$ is used for this density step.
- [Completeness of Sobolev spaces on open domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): conversely, smooth approximants whose restrictions converge on $\Omega\setminus E$ are Cauchy on $\Omega$: integrating their differences and first derivatives gives the same norms since $E$ is null. Their limit restricts to $u$.
- [Absolute continuity on coordinate lines for Sobolev functions](absolute-continuity-on-coordinate-lines-for-sobolev-functions.md): apply the forward theorem on each relatively compact box in the punctured domain. For each direction, the exceptional transverse set is null, and the derivative of each good slice agrees almost everywhere with the original weak partial.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.6, Remark 2.41, p. 60, definition and removability assertion](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=63); [Theorem 2.36, p. 55, coordinate-line characterization](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=58); [Theorem 1.21, p. 19, smooth density for finite exponents](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=22).
- Pinned Mathlib proves the [Hausdorff-measure bound for Lipschitz images](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L743-L747) and [almost-everywhere slicing of a product-measure assertion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L440-L447); these are inputs, not the removability theorem.
