# The strong law for pairwise independent identically distributed variables

Let $X_0,X_1,\ldots$ be pairwise independent functions on one measure space $(Ω,ℱ,μ)$ with values in a real Banach space with its Borel σ-algebra. Assume they are identically distributed: each $X_i$ is $μ$-almost everywhere measurable and its pushforward of $μ$ equals that of $X_0$. If $X_0$ is integrable, then almost surely the averages $n^{-1}\sum_{i=0}^{n-1}X_i$ tend in norm to $\int X_0\,dμ$ as $n$ tends to infinity. The sum is empty at $n=0$, and real inversion uses $0^{-1}=0$.

## Idea

Pairwise independence is weaker than mutual independence of the whole sequence. The limit is still the integral of a single coordinate; the theorem does not ask for a second moment.

## Statements

- [Almost sure convergence of averages under pairwise independence](almost-sure-convergence-of-averages-under-pairwi.md) (`ProbabilityTheory.strong_law_ae`)
