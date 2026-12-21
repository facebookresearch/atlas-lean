# Vitali–Carathéodory theorem

The strict lower semicontinuous half of the Vitali–Carathéodory theorem is as follows. Let $μ$ be a σ-finite weakly regular Borel measure on a topological space. For every integrable real function $f$ and every real $ε>0$ there is a lower semicontinuous extended-real function $g$ strictly above $f$ at every point. It is finite almost everywhere, its real-valued conversion is integrable, and the integral of that conversion is strictly less than the integral of $f$ plus $ε$.

## Idea

A strict upper bound is required even on the exceptional points of the original function. Allowing extended-real values permits exceptional behaviour there while the integral estimate controls the excess on the measured part.

## Statements

- [Approximation from strictly above](approximation-from-strictly-above.md) — `MeasureTheory.exists_lt_lowerSemicontinuous_integral_lt`.

## In Mathlib

- [`MeasureTheory.exists_upperSemicontinuous_lt_integral_gt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/VitaliCaratheodory.lean#L499 "MeasureTheory.exists_upperSemicontinuous_lt_integral_gt") — the upper semicontinuous minorant gives the strict approximation from below.
