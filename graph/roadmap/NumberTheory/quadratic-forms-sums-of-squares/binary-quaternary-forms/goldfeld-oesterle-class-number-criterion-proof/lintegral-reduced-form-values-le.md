# Comparing the values of a reduced form with a continuous measure

Let
`q(m, n) = a m² + b m n + c n²` with integers `|b| ≤ a ≤ c` (for instance a Gauss-reduced form) and
`a > 0`, so that `d = 4ac - b² > 0`. Let `μ = ∑_{(m, n) ∈ ℤ × ℤ_{≥1}} δ_{q(m, n)}`, and let `μ'` be
the sum of `(π/2) δ_{√d/2}` and of the measure of density `π/√d` with respect to Lebesgue measure
on `[√d/2, ∞)`. Then for every `x ≥ 0`

$$\int_0^x \mu((0, t]) \, dt \le \int_0^x \mu'((0, t]) \, dt.$$

Here `n ≥ 1` is written `k + 1` for `k : ℕ`, the integrals are lower Lebesgue integrals over
`Ioc 0 x`, and `μ((0, t])` is `μ([0, t])`, as `q > 0`. The proof evaluates the left side as
`∑_{n ≥ 1} ∑_m (x - q(m, n))_+` and the right side as `π (x² - d/4)_+/(2√d)`; these evaluations are
not part of this statement. For `Re s > 1` the
transforms are `μ̂(s) = ∑ q(m, n)^{-s}` and `μ̂'(s) = (π/2) (s/(s - 1)) (√d/2)^{-s}`; they are not
part of this statement.

## Sources

- recomputed; Oesterlé states the inequality and refers to the announced article [Oe] for it: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §1.3 (p. 312) and §3.3, Exemples 1) (p. 316).
