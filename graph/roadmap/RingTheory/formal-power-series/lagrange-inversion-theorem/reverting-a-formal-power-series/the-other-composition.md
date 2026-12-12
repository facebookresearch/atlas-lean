# An admissible right inverse is also a left inverse

Let $P,Q\in R[[X]]$ for a commutative ring $R$ with identity. Assume $P$ has zero constant term and a unit linear coefficient, and $Q$ has nilpotent constant term. Then

$$P(Q(X))=X\quad\Longrightarrow\quad Q(P(X))=X.$$

The conclusion reverses the order of substitution. The hypotheses distinguish the zero constant term of $P$ from the admissibility condition on $Q$.

## Sources

- Benjamin Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7, Theorem 3.4, pp. 9–10, for two-sided inversion under composition over a field. The stated implication with nilpotent constant term for the inner candidate $Q$ is the pinned commutative-ring result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.subst_eq_X_of_subst_eq_X](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Substitution.lean#L605 "PowerSeries.subst_eq_X_of_subst_eq_X").
