# Strict comparison of interval integrals

Let $a,b\in\mathbb R$ with $a<b$, and let $f,g:\mathbb R\to\mathbb R$ be continuous on $[a,b]$. Suppose $f(x)\le g(x)$ for every $x\in(a,b]$ and $f(c)<g(c)$ for some $c\in[a,b]$. Then the interval integrals with respect to Lebesgue measure satisfy

$$
\int_a^b f(x)\,dx < \int_a^b g(x)\,dx.
$$

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1366).
