# Formal partial derivative

Let $R$ be a commutative semiring with identity and $I$ any set of variables. Write $A=R[[X_j:j\in I]]$ for the formal series with a coefficient for each finitely supported exponent vector $I\to\mathbb N$. For $i\in I$, the **formal partial derivative** $D_i:A\to A$ differentiates each monomial in $X_i$, leaving its other variable factors fixed. A term not involving $X_i$ contributes zero; a factor $X_i^k$ with $k>0$ is replaced by $kX_i^{k-1}$. Coefficients from $R$ are held constant. This operator is an $R$-derivation: it is $R$-linear, annihilates constants and satisfies $D_i(fg)=fD_i(g)+gD_i(f)$.

## Idea

A partial derivative shifts a single coordinate of the exponent vector. Its coefficient formula makes sense for a formal series without any topological convergence assumption.

## Statements

- [Formal differentiation in one chosen variable](first-partial-as-a-derivation.md)
- [The coefficient shift for one formal partial derivative](coefficient-of-a-first-partial.md) — computes the derivative one coefficient at a time.
- [Polynomial and series partial derivatives agree on polynomials](polynomials-inside-formal-series.md) — recovers ordinary polynomial differentiation.
- [Truncating a first partial derivative](truncation-before-differentiation.md) — makes low-degree derivative data computable from a finite truncation.
- [The power rule for a formal partial derivative](power-rule-for-a-first-partial.md) — describes the effect of taking powers.
- [The partial derivative of the inverse of a unit series](differentiating-a-unit-inverse.md) — extends the product rule to an invertible series.
- [First partial derivatives and the constant coefficient determine a series](uniqueness-from-first-partials.md) — gives the hypotheses under which the derivatives determine the nonconstant coefficients.
