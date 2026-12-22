# Almost sure convergence of averages under pairwise independence

Let $X_0,X_1,\ldots$ be pairwise independent functions on one measure space $(Ω,ℱ,μ)$ with values in a real Banach space with its Borel σ-algebra. Assume they are identically distributed: each $X_i$ is $μ$-almost everywhere measurable and its pushforward of $μ$ equals that of $X_0$. If $X_0$ is integrable, then almost surely the averages $n^{-1}\sum_{i=0}^{n-1}X_i$ tend in norm to $\int X_0\,dμ$ as $n$ tends to infinity. The sum is empty at $n=0$, and real inversion uses $0^{-1}=0$.

Source: Mathlib, [`ProbabilityTheory.strong_law_ae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/StrongLaw.lean#L787 "ProbabilityTheory.strong_law_ae").
