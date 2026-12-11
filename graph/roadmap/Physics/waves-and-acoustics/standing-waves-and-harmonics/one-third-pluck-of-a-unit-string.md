# Sine series for a unit string plucked at one third of its length

Consider a string of length one and wave speed one, with both ends held at zero displacement. In the interior its equation of motion is $u_{tt}=u_{xx}$. The prescribed initial velocity is zero. The initial displacement $g$ is linear on each of the segments joining $(0,0)$ to $(1/3,1/10)$ and $(1/3,1/10)$ to $(1,0)$.

For each positive integer $j$, the displacement coefficient is

$$
 a_j=2\int_0^1 g(s)\sin(j\pi s)\,ds
     =\frac{9}{10\pi^2 j^2}\sin\!\left(\frac{j\pi}{3}\right).
$$

The velocity contributes no sine-in-time term. For $0\le x\le1$ and $t\ge0$, the resulting formal displacement series is

$$
 u(x,t)=\frac{9}{10\pi^2}\sum_{j=1}^{\infty}
 \frac{\sin(j\pi/3)}{j^2}\sin(j\pi x)\cos(j\pi t).
$$

## Depends on

- [Classical time derivative](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Oriented interval integral](../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Normal modes of a string with fixed ends](normal-modes-of-a-string-with-fixed-ends.md)
- [Fourier series of a square-integrable function converge in L²](../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): apply the coefficient formula on the circle of length two to the odd periodic extension in Step 3 (p. 58). Pairing the positive and negative frequencies gives the real sine coefficient $2\int_0^1 g(s)\sin(j\pi s)\,ds$; no pointwise wave-equation conclusion is needed.
- [Product rule in integral form](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md): apply integration by parts separately on $[0,1/3]$ and $[1/3,1]$ to the two affine pieces of the profile in Example 2.71.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§2.13, (2.68), pp. 55–56](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=58) (endpoint and initial data); [Step 3 and Theorem 2.69, pp. 58–59](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=61) (coefficients and formal series). Theorem 2.69 gives a formal series; verifying it as an actual solution is posed as an exercise on p. 59.
- Kinnunen, [§2.13, Example 2.71, pp. 59–60](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=62): the split coefficient integral and its value on p. 59, and the resulting displacement series on p. 60.
