# Integrating a conditional distribution function

Let $\rho$ be a finite measure on $X\times\mathbb R$ and $\rho_1$ its first marginal. For each real $r$ and each measurable $A\subseteq X$, integrating the conditional probability of the interval $(-\infty,r]$ at the conditioning input over $A$ against $\rho_1$ gives the real mass of $A\times(-\infty,r]$ under $\rho$.

Source: Mathlib, [`ProbabilityTheory.setIntegral_condCDF`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Disintegration/CondCDF.lean#L301 "ProbabilityTheory.setIntegral_condCDF").
