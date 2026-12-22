# Summability of inverse powers on the integer lattice

Let $s>2$ be real. On integer pairs $v=(c,d)$ use the maximum norm $\|v\|=\max(|c|,|d|)$. Then the family $\|v\|^{-s}$, indexed by $v\in\mathbb Z^2$, is summable. In the real-power convention of the statement the term at the origin is zero; equivalently one can omit the origin.

## Idea

The lattice points of maximum norm $m\geq1$ lie on the boundary of a square. There are $(2m+1)^2-(2m-1)^2=8m$ of them, each contributing $m^{-s}$. Thus the question reduces to the convergence of $\sum_{m\geq1}m^{1-s}$. This estimate supplies a majorant for sums over primitive pairs as well.

## Statements

- [The inverse-power lattice sum in two dimensions](the-inverse-power-lattice-sum-in-two-dimensions.md) — `EisensteinSeries.summable_one_div_norm_rpow`.

## In Mathlib

- [`EisensteinSeries.norm_eq_max_natAbs`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/EisensteinSeries/Summable.lean#L31 "EisensteinSeries.norm_eq_max_natAbs") — the norm on an integer pair is the maximum of the two absolute values.
