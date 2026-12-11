# Bivariate copula

A function `C : ℝ → ℝ → ℝ` is a copula if on the unit square it is
grounded, `C 0 v = 0` and `C u 0 = 0`, has uniform margins, `C 1 v = v` and `C u 1 = u`, and is
2-increasing: `0 ≤ C u₂ v₂ - C u₂ v₁ - C u₁ v₂ + C u₁ v₁` whenever `0 ≤ u₁ ≤ u₂ ≤ 1` and
`0 ≤ v₁ ≤ v₂ ≤ 1`. Only the values of `C` on `[0, 1]²` are constrained.

## Sources

- standard; C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*, Biometrika 110 (2023), Section 2 (checked against the open-access preprint arXiv:2104.06872), define a copula as a bivariate distribution function on `[0, 1]²` with uniform margins rather than by these conditions.
