# Uniform estimates for the closing constants of Oesterlé's proof

Let `M` be a real
number. For every `ε > 0` there is `λ₁` with the following property. Let `h ≥ 1` be an integer,
`d` a real number with `d ≥ e^{λ₁h}`, `m` a real number with `1 ≤ m ≤ √(h/2) + 1`,
`U = (√d/2)^{1/m}`, `V = (d/4)^{1/h}`, and `P` a finite set of primes with at most `log₂ h + 1`
elements. Then each of the following has absolute value at most `ε`:

* `h/U`, `(h/√U)(|log(dM/U)| + 3)⁴` and `h/√d`, terms of Oesterlé's `α₅` (with `h/U` inside
  `α₁`);
* `V^{-1/4} log V`;
* `(log d)⁻¹ ∏_{p ∈ P} (1 - p^{-1/4})^{-2}`, the product term of `α₆` without its factor
  `c₃α₄/|c₁|`;
* the normalised prime sum `(log d)⁻¹ ∑_{p ∈ P} p^{-1/2} log p/(1 - p⁻¹)`.

So these six quantities tend to `0` as `λ → ∞`, uniformly in `d`, `h`, `m` and `P` subject to
`d ≥ e^{λh}`; the other terms of `α₅` and `α₆` are not covered. For `M ≤ 0`, `log(dM/U)` is
Lean's `Real.log`, with `log 0 = 0` and `log x = log |x|`.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, pp. 318–319 (`α₁`, `α₅`, `α₆`; « on vérifie aisément », p. 319); the six estimates are derived here.
