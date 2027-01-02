# Weighted layer cake with strict upper level sets

Let $\mu$ be a measure on a measurable space $X$ and $f:X\to\mathbb R$ an
almost everywhere measurable function that is nonnegative almost everywhere
for $\mu$. Suppose $g:\mathbb R\to\mathbb R$ is Lebesgue integrable on
$[0,u]$ for each $u>0$ and nonnegative almost everywhere on $(0,\infty)$.
Put $v_+=\max(v,0)$ for a real number $v$. Then

$$
\int_X\left(\int_0^{f(x)}g(t)\,dt\right)_+\,d\mu(x)
=\int_{(0,\infty)}\mu\{x:t<f(x)\}\,g(t)_+\,dt.
$$

The inner integral is oriented, with value zero for a nonintegrable interval;
its values where $f<0$ do not affect the formula. Both outer integrals are
nonnegative integrals in $[0,\infty]$, with $0\cdot\infty=0$. No finiteness
assumption on $\mu$ is required.

## Sources

- Mathlib, [`MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Layercake.lean#L494-L503).
