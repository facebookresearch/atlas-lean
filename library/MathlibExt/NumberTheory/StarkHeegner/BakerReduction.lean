/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.UnitLogs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Numerical exclusion using two logarithms

A rational approximation with a denominator above the search range suffices to separate all
linear forms in that range. We use the integer determinant, not a floating-point comparison.
-/

namespace MetaMathlibExt.StarkHeegner

private theorem determinant_ne_zero (a q : ℤ) (hq : 0 < q) (hq' : q ≤ 140000000000000) :
    853205181503120 * a - 2084640519559937 * q ≠ 0 := by
  intro he
  let z := 9400881789633 * a - 22969221850876 * q
  have h : q = 853205181503120 * z := by
    dsimp only [z]
    linarith only [he]
  have hprod : 0 < 853205181503120 * z := h ▸ hq
  have hz : 0 < z := pos_of_mul_pos_right hprod (by decide)
  have hone : (1 : ℤ) ≤ z := hz
  have hge := mul_le_mul_of_nonneg_left hone (by decide : (0 : ℤ) ≤ 853205181503120)
  linarith only [hge, h, hq']

/-- **Separation of bounded two-unit logarithmic forms.** Write $E=\log((5+\sqrt{21})/2)$ and
$H=\log(23+4\sqrt{33})$. For integers $a,q$ with $0<q\le140\cdot10^{12}$,
$|aE-qH|>10^{-18}$.

Source: [OpenMaths, *Class numbers II: class number one (and two)* (§4,
Lemma 18.5)][openmaths2026classnumbersii]. -/
public theorem bounded_unit_log_separation (a q : ℤ) (hq : 0 < q) (hq' : q ≤ 140000000000000) :
    (1 : ℝ) / 10 ^ 18 < |a * Real.log ((5 + Real.sqrt 21) / 2) -
      q * Real.log (23 + 4 * Real.sqrt 33)| := by
  let E := Real.log ((5 + Real.sqrt 21) / 2)
  let H := Real.log (23 + 4 * Real.sqrt 33)
  obtain ⟨hE, hcert⟩ : 1 < E ∧ |853205181503120 * H - 2084640519559937 * E| < 2 / 10 ^ 15 :=
    unit_log_certificate
  have hnon := determinant_ne_zero a q hq hq'
  have habs : (1 : ℝ) ≤ |853205181503120 * (a : ℝ) - 2084640519559937 * q| := by
    exact_mod_cast (show (1 : ℤ) ≤ |853205181503120 * a - 2084640519559937 * q| from
      abs_pos.mpr hnon)
  have hqr : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hqr' : (q : ℝ) ≤ 140000000000000 := by exact_mod_cast hq'
  by_contra! hsmall
  change |(a : ℝ) * E - q * H| ≤ 1 / 10 ^ 18 at hsmall
  have hid : E * (853205181503120 * (a : ℝ) - 2084640519559937 * q) =
      853205181503120 * (a * E - q * H) + q * (853205181503120 * H - 2084640519559937 * E) := by
    ring
  have hlo : 1 ≤ |E * (853205181503120 * (a : ℝ) - 2084640519559937 * q)| := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < E)]
    exact one_le_mul_of_one_le_of_one_le hE.le habs
  rw [hid] at hlo
  have htri := hlo.trans (abs_add_le _ _)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 853205181503120), abs_mul, abs_of_nonneg hqr]
    at htri
  have htail := mul_le_mul hqr' hcert.le (abs_nonneg _) (by norm_num)
  linarith only [hsmall, htri, htail]

private theorem log_le_dyadic {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : x ≤ 2 ^ n) :
    Real.log x ≤ (n : ℝ) * Real.log 2 := by
  rw [← Real.log_pow]
  exact Real.log_le_log hx hn

private theorem coarse_bound {s : ℝ}
    (h : s / 11 < Real.log 3000 + 11059200 * (max 10 (Real.log (52.5 * s))) ^ 2) :
    s < 10 ^ 12 := by
  by_contra! hs
  let u := Real.sqrt (s / 10 ^ 12)
  have hu : 1 ≤ u := Real.le_sqrt_of_sq_le (by linarith only [hs])
  have hu2 : u ^ 2 = s / 10 ^ 12 := Real.sq_sqrt (by linarith only [hs])
  have hbase := log_le_dyadic (x := 52.5 * 10 ^ 12) (by norm_num) 46 (by norm_num)
  have h3000 := log_le_dyadic (x := 3000) (by norm_num) 12 (by norm_num)
  have hl : Real.log (52.5 * s) ≤ 32 * u := by
    have he : 52.5 * s = (52.5 * 10 ^ 12) * u ^ 2 := by linarith only [hu2]
    rw [he, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num only [Nat.cast_ofNat] at hbase ⊢
    linarith only [hbase, Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by linarith : 0 < u), hu]
  have hm : max 10 (Real.log (52.5 * s)) ≤ 32 * u := max_le (by linarith only [hu]) hl
  have hn : 0 ≤ max 10 (Real.log (52.5 * s)) := (by norm_num : (0 : ℝ) ≤ 10).trans (le_max_left _ _)
  have hsq := sq_le_sq' (by linarith only [hu, hn]) hm
  norm_num only [Nat.cast_ofNat] at h3000
  nlinarith only [hs, h, hu2, hsq, h3000, Real.log_two_lt_d9]

/-- **Closing the two-logarithm inequalities.** Let $s$ be real, $a,q$ integers, and $0<q\le140s$.
Write $E=\log((5+\sqrt{21})/2)$, $H=\log(23+4\sqrt{33})$ and $L=|aE-qH|$. If
$0<L<3000e^{-s/11}$ and $\log L\ge-11059200\max(10,\log(52.5s))^2$, then $s<600$.

Source: [OpenMaths, *Class numbers II: class number one (and two)*
(§§3–4, (18.9)–(18.17))][openmaths2026classnumbersii]. -/
public theorem lt_six_hundred_of_log_bounds {s : ℝ} (a q : ℤ) (hq : 0 < q) (hqs : (q : ℝ) ≤ 140 * s)
    (L : ℝ) (hL : L = |a * Real.log ((5 + Real.sqrt 21) / 2) -
      q * Real.log (23 + 4 * Real.sqrt 33)|)
    (hpos : 0 < L) (hu : L < 3000 * Real.exp (-s / 11))
    (hl : -(11059200 * (max 10 (Real.log (52.5 * s))) ^ 2) ≤ Real.log L) : s < 600 := by
  have hlog := Real.log_lt_log hpos hu
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hs : s < 10 ^ 12 := coarse_bound (by linarith only [hl, hlog])
  have hq' : (q : ℝ) < 140000000000000 := by linarith only [hqs, hs]
  have hsep := bounded_unit_log_separation a q hq (by exact_mod_cast hq'.le)
  rw [← hL] at hsep
  by_contra! hs600
  have hnum := log_le_dyadic (x := 3000 * 10 ^ 18) (by norm_num) 72 (by norm_num)
  norm_num only [Nat.cast_ofNat] at hnum
  have hbig : 3000 * 10 ^ 18 < Real.exp (s / 11) := (Real.log_lt_iff_lt_exp (by norm_num)).mp
    (by linarith only [hnum, hs600, Real.log_two_lt_d9])
  have hexp : 3000 * Real.exp (-s / 11) < (1 : ℝ) / 10 ^ 18 := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith only [hbig]
  exact (not_lt_of_ge hsep.le) (hu.trans hexp)

end MetaMathlibExt.StarkHeegner
