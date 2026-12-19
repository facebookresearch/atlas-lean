# Bounded pairing with a first derivative array

Let $\Omega\subseteq\mathbb R^n$ be open, $1<p<\infty$, and $p'=p/(p-1)$. Every array $a=(a_0,\ldots,a_n)$ of real functions in $L^{p'}(\Omega)$ defines a bounded real linear functional on $W^{1,p}_0(\Omega)$ by

$$
L_a(u)=\int_\Omega \left(a_0u+\sum_{j=1}^n a_j D_j u\right)\,dx.
$$

Here $D_j u$ is the $j$th weak partial derivative and the integral uses Lebesgue measure. With the Sobolev norm $\bigl(\|u\|_p^p+\sum_{j=1}^n\|D_j u\|_p^p\bigr)^{1/p}$, the operator norm satisfies

$$
\|L_a\|\le \left(\sum_{j=0}^n\|a_j\|_{p'}^{p'}\right)^{1/p'}.
$$

All component norms are on $\Omega$.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Weak partial derivative on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [The space $L^p$ of a measure](../../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): apply the integral inequality to each pair of components, then apply it with counting measure to the two finite sequences of component norms.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.4, coefficient pairing and bound, pp. 47–48](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=50); also [Remark 2.29, equation (2.30), p. 50](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=53).
