# Outgoing Helmholtz potential of a smooth compactly supported source

Let $k>0$ and let $f\colon\mathbb R^3\to\mathbb C$ be smooth with compact
support. Write $\Delta=\sum_{j=1}^3\partial_j^2$ and take the outgoing
Green function $G_k(z)=e^{ik|z|}/(4\pi|z|)$ for $z\ne0$. Its value at
zero is immaterial to the integral. Define

$$
u_k(x)=(G_k*f)(x)=\int_{\mathbb R^3}
\frac{e^{ik|x-y|}}{4\pi|x-y|}f(y)\,dy.
$$

The integral converges absolutely for every $x$. The field $u_k$ is
smooth on all of $\mathbb R^3$ and solves

$$
(\Delta+k^2)u_k=-f.
$$

It satisfies the outgoing Sommerfeld condition uniformly in direction,

$$
\lim_{r\to\infty}\sup_{|\theta|=1}
r\left|\frac{d}{dr}u_k(r\theta)-ik u_k(r\theta)\right|=0.
$$

## Depends on

- [Acoustic Helmholtz equation](linearized-acoustic-helmholtz-equation.md)
- [Outgoing three-dimensional Helmholtz Green's function and Sommerfeld radiation condition](outgoing-helmholtz-greens-function-and-sommerfeld-condition.md) for local integrability and the sign of the point source
- [Test functions on an open set](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md) for the real and imaginary parts
- [Laplacian as a sum of second derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/laplacian-as-a-sum-of-second-derivatives/an-orthonormal-basis-trace-formula.md)

## Proof depends on

- [Regularity of convolution with a compactly supported right factor](../../../Analysis/potential-theory/regularity-of-harmonic-functions/regularity-of-convolution-with-a-compactly-supported-right-factor.md)
- [Differentiation under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Derivative of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)

## Expansion

Check the convolution identity at points inside the support, including
the sign of the distributional source. For the radiation condition,
check that the estimate for the radial derivative is uniform over the
source support and the observation sphere.

## Sources

- The form given here and its proof are derived here.
