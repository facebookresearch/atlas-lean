# Setting variables outside an embedding to zero

Let $e:S\hookrightarrow T$ be an injection and let $R$ be a commutative semiring. There is an $R$-algebra homomorphism

$$\pi_e:R[[Y_t:t\in T]]\longrightarrow R[[X_s:s\in S]]$$

that sends $Y_{e(s)}$ to $X_s$ and every $Y_t$ with $t\notin e(S)$ to $0$. On a series it retains just the monomials supported in $e(S)$, writing those monomials in the variables indexed by $S$. Neither variable set needs to be finite.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.killCompl](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Rename.lean#L239 "MvPowerSeries.killCompl").
