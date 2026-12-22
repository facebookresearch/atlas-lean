# Pareto distributions

For real parameters $t,r$, the real Pareto density function in Mathlib takes value $r t^r x^{-(r+1)}$ when $x≥t$, and zero when $x<t$, using real powers.

## Idea

The cutoff removes values below the scale; above it, increasing $x$ by a constant factor changes the density by a fixed power of that factor.

## Statements

- [A power-law profile above a threshold](a-power-law-profile-above-a-threshold.md) (`ProbabilityTheory.paretoPDFReal`)

## In Mathlib

- [`ProbabilityTheory.paretoMeasure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Pareto.lean#L117 "ProbabilityTheory.paretoMeasure"): forming the measure from its density.
- [`ProbabilityTheory.isProbabilityMeasure_paretoMeasure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Pareto.lean#L120 "ProbabilityTheory.isProbabilityMeasure_paretoMeasure"): positive scale and shape suffice for the resulting measure to be a probability measure.
