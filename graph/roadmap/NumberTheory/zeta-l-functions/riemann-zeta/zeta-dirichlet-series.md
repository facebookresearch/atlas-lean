# The Dirichlet series of the Riemann zeta function

Let $s$ be a complex number with $\operatorname{Re}s>1$. The Riemann zeta function satisfies

$$
\zeta(s)=\sum_{n=0}^{\infty}\frac{1}{(n+1)^s}.
$$

Here $(n+1)^s=\exp(s\log(n+1))$ uses the real logarithm of the positive base.

## Sources

- Mathlib, [`zeta_eq_tsum_one_div_nat_add_one_cpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L214-L219).
