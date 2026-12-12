# The degree of the prepared polynomial is the residue order

Let $I$ be a proper ideal of a commutative ring $A$ with identity. Suppose
$g=P u$ in $A[[X]]$, where $u$ is a unit and $P\in A[X]$ is monic with every
coefficient below its leading term in $I$. Then

$$ \deg P=\operatorname{ord}(\bar g), $$

where $\bar g$ is obtained by reducing coefficients modulo $I$ and the order on the
right is the finite index of its first nonzero coefficient. The common value may be
zero. Neither completeness nor maximality of $I$ is assumed.

## Sources

- Jesse Elliott, [*Factoring formal power series over principal ideal domains*](https://arxiv.org/pdf/1107.4860v4), arXiv:1107.4860v4 (2012), Theorem 1.3, p. 3, degree assertion for a distinguished series and the factorization over a complete filtered coefficient ring. The credited statement starts with the factors and requires only a proper ideal.
- Pinned formal statement: [PowerSeries.IsWeierstrassFactorizationAt.degree_eq_coe_lift_order_map_of_ne_top](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L667 "PowerSeries.IsWeierstrassFactorizationAt.degree_eq_coe_lift_order_map_of_ne_top").
