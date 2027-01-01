# Integrating over a measurable subset as a space of its own

Let $\mu$ be a measure on a measurable space $X$, let $S\subseteq X$ be measurable, and let $E$ be a real normed space. As a space of its own, $S$ carries the σ-algebra of the measurable subsets of $X$ that lie in $S$, and the measure $\mu_S$ that gives each of them its mass for $\mu$. This is the pullback of $\mu$ along the inclusion of $S$. For every function $f:X\to E$,

$$
\int_S f|_S\,d\mu_S=\int_S f\,d\mu,
$$

where the right side is the integral of $f$ for the restriction of $\mu$ to $S$. Here the Bochner integral is zero for a nonintegrable integrand or an incomplete target.

Source: Mathlib, [`MeasureTheory.integral_subtype_comap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1130 "MeasureTheory.integral_subtype_comap").
