# Reading the prepared factors from division of a monomial

Let $(A,\mathfrak m)$ be a commutative local ring with identity. For
$g\in A[[X]]$, assume $\bar g\ne0$ over $A/\mathfrak m$ and let
$d=\operatorname{ord}(\bar g)$ be its least nonzero coefficient index. Suppose
$q\in A[[X]]$ and $r\in A[X]$ satisfy $X^d=gq+r$ with $\deg r<d$, using
$\deg 0=-\infty$. Then $q$ is invertible, and the division yields the factorization

$$ g=(X^d-r)\,q^{-1}. $$

The polynomial $X^d-r$ is monic with all its lower coefficients in $\mathfrak m$,
and the other factor is a unit of $A[[X]]$. This includes $d=0$ and assumes the
division is already given, not that $A$ is complete.

## Sources

- N. Sankaran, [*Rings of formal power series*](https://doi.org/10.4153/CMB-1971-036-x), Canadian Mathematical Bulletin 14 (1971), §2, p. 209, the monomial choice in the several-variable preparation argument, with the opposite sign convention for the monomial. The source does not give this conditional statement over arbitrary local rings.
- Pinned formal statement: [PowerSeries.IsWeierstrassDivision.isWeierstrassFactorization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L748 "PowerSeries.IsWeierstrassDivision.isWeierstrassFactorization").
