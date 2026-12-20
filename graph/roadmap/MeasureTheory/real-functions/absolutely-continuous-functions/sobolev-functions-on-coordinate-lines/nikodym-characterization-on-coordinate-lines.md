# Nikodym’s characterization by absolute continuity on coordinate lines

Let $\Omega$ be open in $\mathbb R^n$, let $1\le p\le\infty$, and fix an open $V$ whose closure is compact and contained in $\Omega$. Membership in $W^{1,p}(V)$ means that the function and its first weak partial derivatives belong to $L^p(V)$. The subscript $\mathrm{loc}$ on $\Omega$ requires this membership on every such $V$.

If $u\in W^{1,p}_{\mathrm{loc}}(\Omega)$, there is a function $v:\Omega\to[-\infty,\infty]$ equal to $u$ almost everywhere on $V$ with the following properties:

- For each coordinate $i$, outside a Lebesgue-null subset of the perpendicular coordinate hyperplane $e_i^\perp\cong\mathbb R^{n-1}$, each base point $z$ gives a slice $t\mapsto v(z+t e_i)$ that is absolutely continuous on every compact interval $[a,b]$ with $z+[a,b]e_i\subset V$. Here $e_i$ is the $i$th coordinate unit vector.
- For each $i$, the ordinary partial derivative $\partial_i v$ (the derivative along that coordinate line) exists and equals the weak derivative $D_i u$ almost everywhere in $V$.

Conversely, let $u\in L^p(V)$ agree almost everywhere there with a function $v:\Omega\to[-\infty,\infty]$ having the stated absolute continuity on coordinate segments. If the ordinary partial derivatives of $v$ belong to $L^p(V)$, then $u\in W^{1,p}(V)$ and $D_i u=\partial_i v$ almost everywhere in $V$ for each $i$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak partial derivative on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Absolutely continuous function on an interval](../absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Local smooth approximation of Sobolev functions by mollification](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md): applied after localization, in the first-order $L^1$ Sobolev norm.
- [Monotone convergence theorem with suprema](../../../integration/monotone-convergence-theorem/lintegral-i-sup.md): sums the nonnegative integrals of successive differences.
- [Product integral as an iterated integral](../../../integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): separates a coordinate from the other variables and reassembles the weak-derivative identity.
- [$L^p$ is complete for $1 \le p \le \infty$](../../../lp-spaces/completeness-of-lp-spaces/inst-complete-space.md): gives the $L^1$ limit of the derivatives on a good slice.
- [Fundamental theorem of calculus for absolutely continuous functions](../fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): relates slice increments to the derivative; in the converse it is applied to a product with a test function.

## Expansion

Supply the cutoff localization and the slice-limit construction in Theorem 2.36 (pp. 56–58) that gives one representative whose good slices are indefinite integrals of their derivative limits.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §2.6, [Theorem 2.36, p. 55; proof, pp. 56–59](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=58). For the local and global Sobolev notation see [§1.2, Definition 1.8 and the local convention, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7).
