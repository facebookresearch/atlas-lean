# Sine of $\pi/2^{n+2}$ as a nested radical

Define a real sequence by $a_0 = 0$ and $a_{j+1} = \sqrt{2+a_j}$ for integers $j \ge 0$,
using nonnegative square roots. For every integer $n \ge 0$,

$$
\sin\left(\frac{\pi}{2^{n+2}}\right) = \frac{\sqrt{2-a_n}}{2}.
$$

## Sources

- Mathlib, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`, `Real.sqrtTwoAddSeries` and `Real.sin_pi_over_two_pow_succ`.
