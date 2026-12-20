# The power rule for a formal partial derivative

Let $R$ be a commutative semiring with identity and $I$ any set of variables. For $i\in I$, let $D_i$ denote formal differentiation with respect to $X_i$. For any multivariate formal series $g$ over $R$ in these variables and any $n\in\mathbb N$,

$$D_i(g^n)=(n1_R)\,g^{\max(n-1,0)}D_i(g).$$

The scalar on the right acts as a constant series. When $n=0$ the exponent is zero and the scalar factor is also zero, so the formula includes the constant power $g^0=1$.

## Sources

- B. Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7 (1 August 2026), proof of Lemma 3.10(v), p. 12 (power rule for complex series), and Definition 8.12, p. 47, for differentiation in one of finitely many variables. The pinned result also holds over commutative semirings of positive characteristic.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.pderiv_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Derivative.lean#L159 "MvPowerSeries.pderiv_pow").
