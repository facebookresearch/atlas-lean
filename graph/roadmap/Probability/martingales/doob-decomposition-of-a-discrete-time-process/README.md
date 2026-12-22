# Doob decomposition of a discrete-time process

Let $X_n$ be a process with values in a real normed vector space and let the filtration $𝓕_n$ record information available at time $n$. Under a measure $μ$, the predictable part at $n$ is the sum, for $0≤i<n$, of the conditional means of $X_{i+1}-X_i$ given $𝓕_i$. The empty sum at time zero is zero. The conditional mean of an increment is set to zero if that increment is not integrable or the measure is not σ-finite on the conditioning σ-algebra. For an integrable increment with σ-finite trimmed measure, Mathlib returns the increment itself if it is strongly measurable for the conditioning σ-algebra. Otherwise it uses a representative of the conditional expectation in $L^1$ (`condExpL1`); that representative is zero almost everywhere if the corresponding $L^1$ space is incomplete.

## Idea

Each increment is replaced by the part predicted one step earlier. Subtracting these predictions isolates the unexpected changes.

## Statements

- [Accumulating conditional mean increments](accumulating-conditional-mean-increments.md) (`MeasureTheory.predictablePart`)

## In Mathlib

- [`MeasureTheory.martingalePart_add_predictablePart`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Martingale/Centering.lean#L156 "MeasureTheory.martingalePart_add_predictablePart"): recombining the martingale and predictable parts.
- [`MeasureTheory.martingale_martingalePart`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Martingale/Centering.lean#L174 "MeasureTheory.martingale_martingalePart"): the martingale property for a strongly adapted process with integrable time slices in a complete space and a sigma-finite filtration.
