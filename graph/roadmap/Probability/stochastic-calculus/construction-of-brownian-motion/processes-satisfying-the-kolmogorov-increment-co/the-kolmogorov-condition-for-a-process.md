# The Kolmogorov condition for a process

Let $X$ be a process on a measured outcome space with measure $P$, with time and state spaces carrying extended pseudometrics $d_T,d_E$. For real $p,q$ and a finite nonnegative constant $M$, the Kolmogorov condition requires $p>0$, $q>0$, every pair $(X_s,X_t)$ to be measurable for the Borel σ-algebra of the product state space, and $\int d_E(X_s,X_t)^p\,dP≤M d_T(s,t)^q$ for every $s,t$. The integral is the nonnegative extended integral. Both sides take values in $[0,∞]$; if $M=0$ and the time distance is infinite, the product on the right is zero.

Source: Mathlib, [`ProbabilityTheory.IsKolmogorovProcess`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Kolmogorov.lean#L55 "ProbabilityTheory.IsKolmogorovProcess").
