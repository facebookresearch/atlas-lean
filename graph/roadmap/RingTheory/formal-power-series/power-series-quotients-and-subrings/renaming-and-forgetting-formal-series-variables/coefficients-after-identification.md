# Adding coefficients when renamed monomials coincide

Let $R$ be a commutative semiring, let $f:S\to T$ have finite fibers, and write $P=\sum_a c_a X^a$ for a formal power series over $R$. For a finitely supported exponent vector $a:S\to\mathbb N$, define its renamed exponent by

$$(f_*a)(t)=\sum_{s:\,f(s)=t}a(s).$$

If $b:T\to\mathbb N$ is finitely supported, the coefficient at $Y^b$ after renaming $X_s$ to $Y_{f(s)}$ is

$$[Y^b]\rho_f(P)=\sum_{a:\,f_*a=b} c_a.$$

The sum is over the finite fiber of the **exponent map**. It is not a sum over the variable indices in a single fiber of $f$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.coeff_rename](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Rename.lean#L119 "MvPowerSeries.coeff_rename").
