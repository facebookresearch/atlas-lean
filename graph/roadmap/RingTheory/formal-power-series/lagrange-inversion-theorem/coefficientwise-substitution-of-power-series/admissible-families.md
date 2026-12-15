# Admissible families of formal power series

Let $S$ be a commutative ring with identity. For sets $I$ and $J$, assign to each $i\in I$ a formal series $a_i$ over $S$ in variables $(Y_j)_{j\in J}$. Write $[Y^e]a_i$ for the coefficient with exponent vector $e:J\to\mathbb N$ of finite support. The zero vector gives the constant coefficient.

The family is **admissible for substitution** if both conditions hold:

1. For every $i$, the constant coefficient of $a_i$ is nilpotent in $S$: some positive power of that coefficient is zero.
2. For each fixed exponent vector $e$, the set of indices $i$ with $[Y^e]a_i\ne 0$ is finite.

The finite set in the second condition can depend on $e$. Neither $I$ nor $J$ has to be finite, and the first condition does not say that the series $a_i$ themselves are nilpotent.

## Related results

- [Only finitely many source monomials contribute to a given coefficient](finite-contributions.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.HasSubst](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Substitution.lean#L77 "MvPowerSeries.HasSubst").
