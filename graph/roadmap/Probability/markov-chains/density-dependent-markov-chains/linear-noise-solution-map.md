# The solution map for the linear noise equation

Let $T>0$, let $d$ be a nonnegative integer, and let
$A\colon[0,T]\to\mathbb R^{d\times d}$ be continuous. Write
$a=\max_{0\le t\le T}\lVert A(t)\rVert$ for the maximum of the Euclidean
operator norm. Let $\Phi$ be the fundamental matrix with
$\Phi(0)=I$ and $\Phi'(t)=A(t)\Phi(t)$.

For every bounded Borel function $z\colon[0,T]\to\mathbb R^d$, there is a
unique bounded Borel function $v$ satisfying, at every $t\in[0,T]$,

$$
v(t)=z(t)+\int_0^t A(s)v(s)\,ds.
$$

The integrals are Lebesgue integrals. The solution $v=S(z)$ is given by

$$
S(z)(t)=z(t)+\Phi(t)\int_0^t\Phi(s)^{-1}A(s)z(s)\,ds.
$$

The map $S$ is linear, $S(z)-z$ is continuous, and

$$
\sup_{0\le t\le T}|S(z)(t)|\le e^{aT}\sup_{0\le t\le T}|z(t)|.
$$

In particular $S$ preserves continuous paths and càdlàg paths
(right-continuous on $[0,T)$ with left limits on $(0,T]$).
For $d=0$ the only path is zero.

## Depends on

- [Fundamental matrix of a linear system](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
- [Càdlàg paths on a compact interval](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)

## Proof depends on

- [Fundamental matrix of a linear system](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md) for existence and invertibility
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Càdlàg functions are bounded on compact sets](../../convergence-of-measures/skorokhod-space/cadlag-compact-image-is-bounded.md)

## Expansion

Separate the integral identity for the continuous correction $S(z)-z$
from the uniform estimate for bounded Borel solutions. The identity must
allow jumps in $z$, including a jump at $T$.

## Sources

- The form given here and its proof are derived here.
