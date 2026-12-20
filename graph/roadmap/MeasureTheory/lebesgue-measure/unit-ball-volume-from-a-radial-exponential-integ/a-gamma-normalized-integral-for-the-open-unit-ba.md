# A gamma-normalized integral for the open unit ball

Let $E$ be a finite-dimensional real normed space with its Borel measurable structure, $\mu$ an additive Haar measure, $d$ the real dimension of $E$ and $p>0$ a real number. The mass of the open unit ball about zero equals $\int_E\exp(-\lVert x\rVert^p)\,d\mu(x)$ divided by $\Gamma(1+d/p)$, interpreted in the extended nonnegative reals by sending a real value $t$ to $\max(t,0)$. Here $\Gamma$ is the gamma function. In dimension zero the ball is the whole singleton space, the integrand is one and the denominator is one.

Source: Mathlib, [`MeasureTheory.measure_unitBall_eq_integral_div_gamma`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean#L51 "MeasureTheory.measure_unitBall_eq_integral_div_gamma").
