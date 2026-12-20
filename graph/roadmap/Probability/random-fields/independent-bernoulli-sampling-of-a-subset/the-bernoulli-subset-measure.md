# The Bernoulli subset measure

Fix a set $U$ of indices and $p∈[0,1]$. The Bernoulli subset measure is the product law in which each index in $U$ is included independently with probability $p$, and each fixed index outside $U$ has inclusion probability zero. Mathlib transports the product of the two-valued coordinate laws to the space of sets by identifying a subset with its membership predicate. At $p=0$ this law equals the Dirac measure at the empty set; at $p=1$ it equals the Dirac measure at $U$.

Source: Mathlib, [`ProbabilityTheory.setBernoulli`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/SetBernoulli.lean#L44 "ProbabilityTheory.setBernoulli").
