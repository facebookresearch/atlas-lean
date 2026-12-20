# Accumulating conditional mean increments

Let $X_n$ be a process with values in a real normed vector space and let the filtration $𝓕_n$ record information available at time $n$. Under a measure $μ$, the predictable part at $n$ is the sum, for $0≤i<n$, of the conditional means of $X_{i+1}-X_i$ given $𝓕_i$. The empty sum at time zero is zero. The conditional mean of an increment is set to zero if that increment is not integrable or the measure is not σ-finite on the conditioning σ-algebra.

Source: Mathlib, [`MeasureTheory.predictablePart`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Martingale/Centering.lean#L47 "MeasureTheory.predictablePart").
