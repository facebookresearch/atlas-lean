# Reversing an S-pair

Let $R$ be a commutative ring with identity and fix a monomial order on $R[X_s:s\in\sigma]$ for any variable set $\sigma$. Use the [S-polynomial without division by leading coefficients](s-polynomial.md), also for zero inputs. For any polynomials $f,g$, one has $S(f,g)=-S(g,f)$.

## Sources

- Mathlib, [`MonomialOrder.sPolynomial_antisymm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/MonomialOrder.lean#L1248-L1249), `Mathlib.RingTheory.MvPolynomial.MonomialOrder`, revision `fc4f59e577fe`.
