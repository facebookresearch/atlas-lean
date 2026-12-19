# Renaming formal variables along a map with finite fibers

Let $R$ be a commutative semiring. Write $R[[X_s:s\in S]]$ for the multivariate formal power series whose monomials have finitely supported exponents on $S$. Suppose $f:S\to T$ has finite fibers: for each $t\in T$, only finitely many $s$ satisfy $f(s)=t$. Renaming defines an $R$-algebra homomorphism

$$\rho_f:R[[X_s:s\in S]]\longrightarrow R[[Y_t:t\in T]]$$

that replaces $X_s$ by $Y_{f(s)}$. Variables can be identified, not just permuted; the finiteness condition is on each fiber, not on $S$ or $T$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.rename](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Rename.lean#L111 "MvPowerSeries.rename").
