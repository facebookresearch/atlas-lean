# Sharp space-time increment bound for the one-dimensional heat kernel

For $r>0$ and $z\in\mathbb R$, put $p_r(z)=(2\pi r)^{-1/2}\exp(-z^2/(2r))$.
For $t\ge 0$ and $x\in\mathbb R$, define a function on the half-plane
$[0,\infty)\times\mathbb R$ by

$$
K_{t,x}(s,y)=
\begin{cases}
p_{t-s}(x-y) & 0\le s<t,\\
0 & s\ge t.
\end{cases}
$$

Each $K_{t,x}$ belongs to $L^2$ of the half-plane with Lebesgue measure.
Write $\|\cdot\|_2$ for the norm in this space. For every time shift $a\ge 0$,
position $x\in\mathbb R$ and spatial shift $h\in\mathbb R$,

$$
\sup_{t\ge 0}\|K_{t+a,x+h}-K_{t,x}\|_2^2
=\int_{\mathbb R}|h+\sqrt a\,z|\,p_1(z)\,dz
\le |h|+\sqrt{2a/\pi}.
$$

The inequality is an equality if $a=0$ or $h=0$.

## Depends on

- [Fundamental solution of the heat equation](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/heat-kernel.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [The heat kernel has total mass one](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/integral-heat-kernel.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

The overlap integral of two shifted kernels and the time derivative of the
Gaussian average of the absolute value.

## Sources

- `MathlibExt.Analysis.PDE.HeatKernel.heatKernel` for the kernel convention only, with time argument $r/2$. The sharp increment formula is derived here.
