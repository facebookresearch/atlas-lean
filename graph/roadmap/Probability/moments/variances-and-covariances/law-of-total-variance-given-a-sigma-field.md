# Law of total variance given a σ-field

Let $(\Omega,\mathcal F,P)$ be a probability space, $\mathcal G\subseteq\mathcal F$ a sub-σ-field and $Z$ a square-integrable real function, measurable up to a $P$-null set. Write $M=E[Z\mid\mathcal G]$ and $\operatorname{Var}(Z\mid\mathcal G)=E[(Z-M)^2\mid\mathcal G]$. Then

$$
E[\operatorname{Var}(Z\mid\mathcal G)]+\operatorname{Var}(M)=\operatorname{Var}(Z).
$$

## Sources

- Mathlib, [`ProbabilityTheory.integral_condVar_add_variance_condExp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/CondVar.lean#L136-L148) in `Mathlib.Probability.CondVar`, with the definition of [`ProbabilityTheory.condVar`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/CondVar.lean#L41).
