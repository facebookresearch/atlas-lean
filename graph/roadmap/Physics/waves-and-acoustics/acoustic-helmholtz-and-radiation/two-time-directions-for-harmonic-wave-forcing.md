# Two limiting amplitudes for a time-harmonic source in three dimensions

Fix $c>0$ and $\omega>0$, and write $k=\omega/c$. Let $f,g,h$ be complex-valued smooth functions on $\mathbb R^3$ which, together with all their derivatives, decrease faster than every inverse power of $1+|x|$. Consider the classical Cauchy solution

$$\Delta u-c^{-2}u_{tt}=f(x)e^{i\omega t},\qquad u(x,0)=g(x),\qquad u_t(x,0)=h(x).$$

For each fixed $x$, $e^{-i\omega t}u(x,t)$ has a limit $v_+(x)$ as $t\to+\infty$ and a limit $v_-(x)$ as $t\to-\infty$. Both solve $(\Delta+k^2)v=f$. They depend on the spatial source, not on the initial data. The Green kernels acting on $f$ are respectively

$$G_+(z)=-\frac{e^{-ik|z|}}{4\pi|z|},\qquad G_-(z)=-\frac{e^{ik|z|}}{4\pi|z|}\qquad (z\ne0).$$

## Depends on

- [Classical wave Cauchy problem in Euclidean space](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/classical-wave-cauchy-problem.md): take three spatial variables, rescale the time variable for speed $c$, and apply the scalar equation to real and imaginary parts.
- [Linearized acoustic wave equation, Helmholtz equation and characteristic impedance](linearized-acoustic-helmholtz-equation.md): the stationary Helmholtz operator corresponds to a fixed temporal frequency; use the source sign displayed here.

## Proof depends on

- [Kirchhoff’s formula for the three-dimensional wave equation](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/kirchhoff-formula.md): the free part uses the means of $g,h$ and the derivative of the mean of $g$ on the sphere of radius $c|t|$. At fixed $x$ the data and $\nabla g$ decay there faster than any power of $|t|$, so the free part tends to zero in either time direction.
- [Retarded potential for the forced three-dimensional wave equation](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/retarded-potential-for-the-forced-wave.md): for $t>0$ the source is sampled at $t-|x-y|/c$ in the ball $|x-y|<ct$. Rescaling to the unit-speed equation contributes $-f$, since the stated PDE uses $\Delta-c^{-2}\partial_t^2$. After removing the temporal phase, this is the integral of $G_+(x-y)f(y)$ over the ball. For negative time apply the positive-time formula to $u(x,-t)$ with frequency $-\omega$.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the absolute value is dominated by $|f(y)|/(4\pi|x-y|)$, integrable by local boundedness in three dimensions and rapid decay at infinity. The expanding balls exhaust space. For smooth data the truncated formula is continuous in $x$ (translate the kernel variable), so its almost-everywhere identity also gives the fixed-point formula.
- [Outgoing three-dimensional Helmholtz Green's function and Sommerfeld radiation condition](outgoing-helmholtz-greens-function-and-sommerfeld-condition.md): the kernel $e^{ik|z|}/(4\pi|z|)$ has Helmholtz source $-\delta_0$; conjugating changes the phase and negating changes the source to $+\delta_0$. Applying either resulting fundamental solution to the smooth source gives the stated stationary equation.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=296), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §9.1.5, (9.1.17)–(9.1.18), pp. 286–287 (time-harmonic source and fixed-point limits); (9.1.20) and Remark 9.1.4(a)–(b), (9.1.23), p. 287 (Helmholtz equation and the two Green kernels). The delayed-potential proof uses (9.1.12)–(9.1.13), p. 284.
