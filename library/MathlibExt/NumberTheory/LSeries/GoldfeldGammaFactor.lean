/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The archimedean factors of Goldfeld's condition (C3) for a newform and its twist

* `MetaMathlibExt.goldfeld_gammaFactor_eq`: `d^s (N/4π²)^s Γ(s)²` is the product of
  `N^{s/2} (2π)^{-s} Γ(s)` and `(N d²)^{s/2} (2π)^{-s} Γ(s)`.

Every power of a positive real is written as an exponential of a multiple of its logarithm, and the
logarithms of `N/4π²` and `N d²` are expanded.
-/

@[expose] public section

open Complex

namespace MetaMathlibExt

/-- **The archimedean factors of Goldfeld's condition (C3) for a newform and its twist.** For
positive reals `N` and `d`, put `M = N / (4π²)` and `γ(s) = M^s Γ(s)²`. Then for every complex `s`,
$$d^s \gamma(s) = \bigl(N^{s/2} (2\pi)^{-s} \Gamma(s)\bigr)
  \bigl((N d^2)^{s/2} (2\pi)^{-s} \Gamma(s)\bigr).$$

Background, not proved here: Oesterlé applies this with `f` a normalised weight-two newform of
level `N` and `χ` a primitive quadratic character of conductor `d` coprime to `N`, so that the
twist `f ⊗ χ` has level `N d²`; the two factors on the right are then the archimedean factors of
`Λ(f, s)` and `Λ(f ⊗ χ, s)`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, condition (C3) of §3 and §4.1 (`M = N/4π²`). -/
theorem goldfeld_gammaFactor_eq (N d : ℝ) (hN : 0 < N) (hd : 0 < d) (s : ℂ) :
    (d : ℂ) ^ s * (((N / (4 * Real.pi ^ 2) : ℝ) : ℂ) ^ s * Gamma s ^ 2) =
      ((N : ℂ) ^ (s / 2) * (2 * Real.pi : ℂ) ^ (-s) * Gamma s) *
        (((N * d ^ 2 : ℝ) : ℂ) ^ (s / 2) * (2 * Real.pi : ℂ) ^ (-s) * Gamma s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Write every power of a positive real as an exponential.
  have hc (x : ℝ) (hx : 0 < x) (w : ℂ) : (x : ℂ) ^ w = Complex.exp (Real.log x * w) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]
  have h2 : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [h2, hc d hd, hc _ (by positivity), hc N hN, hc _ (by positivity), hc _ (by positivity)]
  have l1 : Real.log (N / (4 * Real.pi ^ 2)) = Real.log N - 2 * Real.log (2 * Real.pi) := by
    rw [Real.log_div hN.ne' (by positivity), show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring,
      Real.log_pow]
    push_cast; ring
  have l2 : Real.log (N * d ^ 2) = Real.log N + 2 * Real.log d := by
    rw [Real.log_mul hN.ne' (by positivity), Real.log_pow]
    push_cast; ring
  rw [l1, l2]
  have e : ∀ a b : ℂ, Complex.exp a * Complex.exp b = Complex.exp (a + b) :=
    fun a b => (Complex.exp_add a b).symm
  calc Complex.exp (↑(Real.log d) * s) *
        (Complex.exp (↑(Real.log N - 2 * Real.log (2 * Real.pi)) * s) * Gamma s ^ 2)
      = Complex.exp (↑(Real.log d) * s + ↑(Real.log N - 2 * Real.log (2 * Real.pi)) * s) *
          Gamma s ^ 2 := by rw [← e]; ring
    _ = Complex.exp (↑(Real.log N) * (s / 2) + ↑(Real.log (2 * Real.pi)) * -s +
          (↑(Real.log N + 2 * Real.log d) * (s / 2) + ↑(Real.log (2 * Real.pi)) * -s)) *
          Gamma s ^ 2 := by congr 2; push_cast; ring
    _ = _ := by rw [← e, ← e, ← e]; ring

end MetaMathlibExt
