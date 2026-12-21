# Uniqueness of densities over a σ-finite measure

Let $\mu$ be a σ-finite measure on a measurable space $X$. Suppose each of
$f,g:X\to[0,\infty]$ agrees $\mu$-almost everywhere with a measurable function.
For each $h\in\{f,g\}$, let $\nu_h$ be the measure given on measurable sets $A$ by
$\nu_h(A)=\int_A h\,d\mu$ using the nonnegative integral. Then

$$
\nu_f=\nu_g \quad\Longleftrightarrow\quad f=g\quad\mu\text{-almost everywhere}.
$$

## Sources

- Mathlib, [`MeasureTheory.withDensity_eq_iff_of_sigmaFinite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AEEqOfLIntegral.lean#L205 "MeasureTheory.withDensity_eq_iff_of_sigmaFinite") (v4.36.0).
