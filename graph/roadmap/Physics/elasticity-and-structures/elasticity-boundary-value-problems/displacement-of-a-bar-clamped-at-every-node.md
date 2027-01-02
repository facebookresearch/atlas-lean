# Displacement of a bar clamped at every node

Fix $0=x_0<x_1<\cdots<x_m<x_{m+1}=1$ with $m\ge0$, write $\ell_i=x_{i+1}-x_i$, and let $f\in L^2(0,1)$ be real. There is a unique $u\in H^1_0(0,1)$, with point values those of its absolutely continuous representative, such that $u(x_i)=0$ for every node and

$$
\int_0^1 u'v'\,dx=\int_0^1 fv\,dx
$$

for every $v\in H^1_0(0,1)$ vanishing at every node. On each cell, with $G$ the Green's kernel of $[0,1]$,

$$
u(x)=\int_{x_i}^{x_{i+1}}\ell_i\,G\Bigl(\frac{x-x_i}{\ell_i},\frac{y-x_i}{\ell_i}\Bigr)f(y)\,dy\qquad(x_i\le x\le x_{i+1}).
$$

## Depends on

- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md)
- [Green's kernel of the Dirichlet Laplacian on $[0, 1]$](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md)

## Proof depends on

- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md): the representation $u(x)=\int_0^xu'$.
- [Integration by parts of a primitive against a function of H¹₀(0, 1)](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-diffusion-ibp.md): $\int_0^1Fv'=-\int_0^1fv$ for the primitive $F$ of $f$.
- [Fubini's theorem on a triangle](../../../MeasureTheory/real-functions/absolutely-continuous-functions/integral-mul-integral-swap.md): exchanging the order of integration over triangles.
- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md): $f\in L^2(0,1)$ is integrable.
- Affine change of variables in interval integrals (Mathlib, `intervalIntegral.integral_comp_mul_add`).
- Additivity of interval integrals over adjacent intervals (Mathlib, `intervalIntegral.integral_add_adjacent_intervals`).
- A nonnegative integrable function with zero integral vanishes almost everywhere (Mathlib, `MeasureTheory.integral_eq_zero_iff_of_nonneg`): applied to the square of a derivative.

## Expansion

- Formalize the displacement of a bar clamped at every node.

## Sources

- The result is derived here.
