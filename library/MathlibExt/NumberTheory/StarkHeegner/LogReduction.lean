/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.StarkHeegner.BakerReduction
import MathlibExt.NumberTheory.StarkHeegner.TraceSeparation
import MathlibExt.NumberTheory.StarkHeegner.TwoLogBound

/-!
# Separation for all positive coefficients of the two unit logarithms

Bounded denominators use the rational certificate. For larger denominators, a short integral
relation between the coefficients gives a trace bound; otherwise the interpolation minor applies.
-/

namespace MetaMathlibExt.StarkHeegner

open Real

private lemma bounded_log {a q : ℕ} (hq : 0 < q) (hQ : q ≤ 140000000000000) :
    -(11059200 * (max 10 (log ((a : ℝ) / 8 + q / 4))) ^ 2) ≤
      log |a * log ((5 + sqrt 21) / 2) - q * log (23 + 4 * sqrt 33)| := by
  have hsep := bounded_unit_log_separation (a : ℤ) (q : ℤ) (by exact_mod_cast hq)
    (by exact_mod_cast hQ)
  push_cast at hsep
  have hl := log_le_log (by norm_num : (0 : ℝ) < 1 / 10 ^ 18) hsep.le
  rw [log_div one_ne_zero (by norm_num), log_one, log_pow] at hl
  have h10 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
  have hM := le_max_left (10 : ℝ) (log ((a : ℝ) / 8 + q / 4))
  nlinarith only [h10, hl, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hM 2]

/-- **Separation of the two quadratic unit logarithms.** For all positive integers $a,q$, put
$B=\max(10,\log(a/8+q/4))$, $E=\log((5+\sqrt{21})/2)$ and $H=\log(23+4\sqrt{33})$. Then
$\log|aE-qH|\ge-11059200B^2$.

Source: [OpenMaths, *Two logarithms II: explicit lower bounds*
(§§1–4, Theorem 7.1)][openmaths2026twologsii]. -/
public theorem unit_log_lower_bound (a q : ℕ) (ha : 0 < a) (hq : 0 < q) :
    -(11059200 * (max 10 (log ((a : ℝ) / 8 + q / 4))) ^ 2) ≤
      log |a * log ((5 + sqrt 21) / 2) - q * log (23 + 4 * sqrt 33)| := by
  by_cases hsmall : q ≤ 140000000000000
  · exact bounded_log hq hsmall
  let B := max 10 (log ((a : ℝ) / 8 + q / 4))
  by_cases hcol : ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ (r : ℝ) ≤ 5000 * B ∧ (s : ℝ) ≤ 5000 * B ∧
      r * q = s * a
  · obtain ⟨r, s, hr, hs, hR, hS, he⟩ := hcol
    exact collision_log_bound ha hq hr hs he hR hS
  exact noncolliding_unit_log_bound a q ha (by omega) fun r s hr hs hR hS he ↦
    hcol ⟨r, s, hr, hs, hR, hS, he⟩

end MetaMathlibExt.StarkHeegner
