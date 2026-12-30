# Cosine of $\pi/2^{n+1}$ as a nested radical

Define a real sequence by $a_0 = 0$ and $a_{j+1} = \sqrt{2+a_j}$ for integers $j \ge 0$,
using nonnegative square roots. For every integer $n \ge 0$,

$$
\cos\left(\frac{\pi}{2^{n+1}}\right) = \frac{a_n}{2}.
$$

## Sources

- Mathlib, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`, `Real.sqrtTwoAddSeries` and `Real.cos_pi_over_two_pow`.
