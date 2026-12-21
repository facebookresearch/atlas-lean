# Independence on ordered time grids

A process $X$ indexed by a preorder, with values in a measurable space admitting subtraction, has independent increments under a measure if for every finite nondecreasing sequence $t_0,\ldots,t_n$, the family of differences $X_{t_{i+1}}-X_{t_i}$ for $0≤i<n$ is mutually independent under that measure. The product rule for mutual independence includes the empty subfamily. If there is at least one time, a one-time grid has no increments, and that rule already requires the measure to have total mass one. If the time set is empty, there are no grids to test and the condition is vacuous.

Source: Mathlib, [`ProbabilityTheory.HasIndepIncrements`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Process/HasIndepIncrements/Basic.lean#L60 "ProbabilityTheory.HasIndepIncrements").
