# The partial derivative of the inverse of a unit series

Let $R$ be a commutative ring with identity and $I$ any set of variables. Let $u$ be a unit of $R[[X_j:j\in I]]$ and $u^{-1}$ its **multiplicative** inverse in that ring. For each $i\in I$,

$$D_i(u^{-1})=-(u^{-1})^2D_i(u),$$

where $D_i$ is the first formal partial derivative in $X_i$. There is no assertion about taking an inverse of a nonunit or about inversion under composition.

## Sources

- B. Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7 (1 August 2026), Lemma 3.10(iv) and proof, p. 12, quotient rule for complex one-variable series, together with Definition 8.12, p. 47, treating the other variables as coefficients. The pinned identity uses a unit in the series ring over any commutative ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.pderiv_inv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Derivative.lean#L183 "MvPowerSeries.pderiv_inv").
