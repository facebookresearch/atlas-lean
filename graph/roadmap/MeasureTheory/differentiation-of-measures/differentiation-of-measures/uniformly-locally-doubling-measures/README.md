# Uniformly locally doubling measures

A measure $μ$ on a pseudometric space with a measurable structure is uniformly locally doubling if some finite nonnegative constant $C$ satisfies the following condition: for all sufficiently small positive radii $r$ and every centre $x$, the closed ball of radius $2r$ about $x$ has mass at most $C$ times that of the closed ball of radius $r$ about $x$.

## Idea

The same radius threshold and bound work at every centre. Lebesgue measure on the line gives the simplest model: doubling the radius of an interval doubles its mass.

## Statements

- [Uniform control of mass under doubling the radius](uniform-control-of-mass-under-doubling-the-radiu.md) — `IsUnifLocDoublingMeasure`.

## In Mathlib

- [`IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/DensityTheorem.lean#L140 "IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div"): density points for locally finite uniformly locally doubling measures on second-countable Borel pseudometric spaces.
