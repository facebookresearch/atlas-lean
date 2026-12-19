# Harmonic gradient perturbations of representing arrays

Let $\Omega\subseteq\mathbb R^n$ be bounded and open, $1<p<\infty$, and $p'=p/(p-1)$. Let $h:\mathbb R^n\to\mathbb R$ be twice continuously differentiable and harmonic on all of $\mathbb R^n$, so $\sum_{j=1}^n\partial_j^2h=0$. For an array $a=(a_0,\ldots,a_n)$ of real $L^{p'}(\Omega)$ functions, the array

$$
b=(a_0,\,a_1+\partial_1 h,\ldots,a_n+\partial_n h),
$$

where the derivatives of $h$ are restricted to $\Omega$, represents the same functional as $a$ on $W^{1,p}_0(\Omega)$. Explicitly, for every $u$ in that space,

$$
\int_\Omega\left(b_0u+\sum_{j=1}^n b_j D_j u\right)dx
=\int_\Omega\left(a_0u+\sum_{j=1}^n a_j D_j u\right)dx.
$$

Here $D_j u$ is a weak partial derivative. Representing arrays need not be unique.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Weak partial derivative on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [The space $L^p$ of a measure](../../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Is Harmonic On](../../../../Analysis/potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Test function on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): for each compactly supported test $\varphi$, coordinate integration by parts gives $\int_\Omega (\partial_jh)\,\partial_j\varphi=-\int_\Omega(\partial_j^2h)\,\varphi$. Summing gives zero because $\Delta h=0$; it is the sum, not necessarily each term, that vanishes.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): approximate the zero-boundary function by smooth compactly supported tests in Sobolev norm; the gradient of the globally twice continuously differentiable function is bounded on the bounded domain, so its components give continuous pairings.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.4, Remark 2.29, harmonic example following (2.30), pp. 50–51](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=53).
- Pinned Mathlib supplies [integration by parts in a coordinate direction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean#L223-L235): apply it to $\partial_jh$ and the test function with direction $e_j$. The products are integrable by compact support. This supplies the test-function identity, not the Sobolev-dual theorem.
