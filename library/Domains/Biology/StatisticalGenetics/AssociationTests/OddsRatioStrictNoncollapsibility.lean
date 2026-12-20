/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.OddsRatioCollapsibility
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict noncollapsibility of a common odds ratio

For binary treatment `X`, binary response `Y`, and binary covariate `Z` with observed independence
`X ⊥ Z` and `q = P(Z = 1) ∈ (0, 1)`, if every stratum risk lies in `(0, 1)`, the stratum odds ratio
is a constant `ψ ≠ 1`, and `Z` is associated with the response (`r(0, 1) ≠ r(0, 0)`), then the
marginal odds ratio lies strictly between `1` and `ψ`.

The proof uses the risk transform `x ↦ ψ x / (1 - x + ψ x)`, whose two-point Jensen gap has the
exact strictly signed factor `q (1 - q) ψ (ψ - 1) (u - v)^2`.

## References

* S. Greenland, J. M. Robins and J. Pearl, *Confounding and collapsibility in causal inference*,
  Statistical Science **14** (1), 1999, pp. 29–46, §5.1, p. 39 and Table 2, crediting M. H. Gail
  (1986). https://doi.org/10.1214/ss/1009211805
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.OddsRatioCollapsibility

local notation "O" => odds

private noncomputable def tilt (ψ x : ℝ) : ℝ := ψ * x / (1 - x + ψ * x)

private theorem tilt_den_pos {ψ x : ℝ} (hψ : 0 < ψ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < 1 - x + ψ * x := add_pos (sub_pos.mpr hx1) (mul_pos hψ hx0)

private theorem tilt_lt_one {ψ x : ℝ} (hψ : 0 < ψ) (hx0 : 0 < x) (hx1 : x < 1) :
    tilt ψ x < 1 := by
  rw [tilt, div_lt_one (tilt_den_pos hψ hx0 hx1)]
  linarith

private theorem odds_tilt {ψ x : ℝ} (hψ : 0 < ψ) (hx0 : 0 < x) (hx1 : x < 1) :
    O (tilt ψ x) = ψ * O x := by
  apply (div_eq_iff (sub_ne_zero.mpr (tilt_lt_one hψ hx0 hx1).ne.symm)).mpr
  unfold tilt odds
  field_simp [(tilt_den_pos hψ hx0 hx1).ne', (sub_pos.mpr hx1).ne']
  ring

private theorem odds_mono {x y : ℝ} (hx1 : x < 1) (hy1 : y < 1) (hxy : x < y) :
    O x < O y := by
  rw [odds, odds, div_lt_div_iff₀ (sub_pos.mpr hx1) (sub_pos.mpr hy1)]
  nlinarith

private theorem cross_eq {x y ψ : ℝ} (hx1 : x < 1) (hy1 : y < 1)
    (h : O y = ψ * O x) : y * (1 - x) = ψ * x * (1 - y) := by
  unfold odds at h
  field_simp [(sub_pos.mpr hx1).ne', (sub_pos.mpr hy1).ne'] at h
  nlinarith [h]

private theorem eq_tilt {x y ψ : ℝ} (hψ : 0 < ψ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy1 : y < 1) (h : O y = ψ * O x) : y = tilt ψ x := by
  rw [tilt, eq_div_iff (tilt_den_pos hψ hx0 hx1).ne']
  have hc := cross_eq hx1 hy1 h
  nlinarith

private theorem tilt_jensen_gap {q u v ψ : ℝ} (hψ : 0 < ψ)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hm0 : 0 < q * u + (1 - q) * v) (hm1 : q * u + (1 - q) * v < 1) :
    tilt ψ (q * u + (1 - q) * v) - (q * tilt ψ u + (1 - q) * tilt ψ v) =
      q * (1 - q) * ψ * (ψ - 1) * (u - v) ^ 2 /
        ((1 - u + ψ * u) * (1 - v + ψ * v) *
          (1 - (q * u + (1 - q) * v) + ψ * (q * u + (1 - q) * v))) := by
  unfold tilt
  field_simp [(tilt_den_pos hψ hu0 hu1).ne', (tilt_den_pos hψ hv0 hv1).ne',
    (tilt_den_pos hψ hm0 hm1).ne']
  ring

private theorem two_stratum_odds (q u v U V ψ : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hU0 : 0 < U) (hU1 : U < 1) (hV0 : 0 < V) (hV1 : V < 1)
    (hU : O U = ψ * O u) (hV : O V = ψ * O v) (huv : u ≠ v) :
    (1 < ψ → 1 < O (q * U + (1 - q) * V) / O (q * u + (1 - q) * v) ∧
      O (q * U + (1 - q) * V) / O (q * u + (1 - q) * v) < ψ) ∧
    (ψ < 1 → ψ < O (q * U + (1 - q) * V) / O (q * u + (1 - q) * v) ∧
      O (q * U + (1 - q) * V) / O (q * u + (1 - q) * v) < 1) := by
  let m := q * u + (1 - q) * v
  let M := q * U + (1 - q) * V
  have hm0 : 0 < m := by dsimp only [m]; positivity
  have hM0 : 0 < M := by dsimp only [M]; positivity
  have hm1 : m < 1 := by
    dsimp only [m]
    nlinarith [mul_pos hq0 (sub_pos.mpr hu1), mul_pos (sub_pos.mpr hq1) (sub_pos.mpr hv1)]
  have hM1 : M < 1 := by
    dsimp only [M]
    nlinarith [mul_pos hq0 (sub_pos.mpr hU1), mul_pos (sub_pos.mpr hq1) (sub_pos.mpr hV1)]
  have hodds : 0 < O m := div_pos hm0 (sub_pos.mpr hm1)
  have hψpos : 0 < ψ := by
    have hUpos : 0 < O U := div_pos hU0 (sub_pos.mpr hU1)
    rw [hU] at hUpos
    exact (mul_pos_iff_of_pos_right (div_pos hu0 (sub_pos.mpr hu1))).mp hUpos
  have hu := cross_eq hu1 hU1 hU
  have hv := cross_eq hv1 hV1 hV
  have heU := eq_tilt hψpos hu0 hu1 hU1 hU
  have heV := eq_tilt hψpos hv0 hv1 hV1 hV
  have hgap := tilt_jensen_gap hψpos hu0 hu1 hv0 hv1 hm0 hm1
  have hsq : 0 < (u - v) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr huv)
  have hden : 0 < (1 - u + ψ * u) * (1 - v + ψ * v) * (1 - m + ψ * m) :=
    mul_pos (mul_pos (tilt_den_pos hψpos hu0 hu1) (tilt_den_pos hψpos hv0 hv1))
      (tilt_den_pos hψpos hm0 hm1)
  change (1 < ψ → 1 < O M / O m ∧ O M / O m < ψ) ∧
    (ψ < 1 → ψ < O M / O m ∧ O M / O m < 1)
  constructor
  · intro hψ
    have hdu : u < U := by
      nlinarith only [hu, mul_pos (mul_pos (sub_pos.mpr hψ) hu0) (sub_pos.mpr hU1)]
    have hdv : v < V := by
      nlinarith only [hv, mul_pos (mul_pos (sub_pos.mpr hψ) hv0) (sub_pos.mpr hV1)]
    have hmM : m < M := by
      dsimp only [m, M]
      nlinarith only [mul_pos hq0 (sub_pos.mpr hdu), mul_pos (sub_pos.mpr hq1) (sub_pos.mpr hdv)]
    have hJ : 0 < tilt ψ m - (q * tilt ψ u + (1 - q) * tilt ψ v) := by
      rw [hgap]
      exact div_pos (by positivity) hden
    have hMtilt : M < tilt ψ m := by dsimp only [M]; rw [heU, heV]; linarith only [hJ]
    have hupper := odds_mono hM1 (tilt_lt_one hψpos hm0 hm1) hMtilt
    rw [odds_tilt hψpos hm0 hm1] at hupper
    exact ⟨(lt_div_iff₀ hodds).mpr (by simpa using odds_mono hm1 hM1 hmM),
      (div_lt_iff₀ hodds).mpr hupper⟩
  · intro hψ
    have hdu : U < u := by
      nlinarith only [hu, mul_pos (mul_pos (sub_pos.mpr hψ) hu0) (sub_pos.mpr hU1)]
    have hdv : V < v := by
      nlinarith only [hv, mul_pos (mul_pos (sub_pos.mpr hψ) hv0) (sub_pos.mpr hV1)]
    have hMm : M < m := by
      dsimp only [m, M]
      nlinarith only [mul_pos hq0 (sub_pos.mpr hdu), mul_pos (sub_pos.mpr hq1) (sub_pos.mpr hdv)]
    have hJ : tilt ψ m - (q * tilt ψ u + (1 - q) * tilt ψ v) < 0 := by
      rw [hgap]
      exact div_neg_of_neg_of_pos (by
        have ht : ψ - 1 < 0 := sub_neg.mpr hψ
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (by positivity) ht) hsq) hden
    have htiltM : tilt ψ m < M := by dsimp only [M]; rw [heU, heV]; linarith only [hJ]
    have hlower := odds_mono (tilt_lt_one hψpos hm0 hm1) hM1 htiltM
    rw [odds_tilt hψpos hm0 hm1] at hlower
    exact ⟨(lt_div_iff₀ hodds).mpr hlower,
      (div_lt_iff₀ hodds).mpr (by simpa using odds_mono hM1 hm1 hMm)⟩

/-- **Noncollapsibility of the odds ratio** (Greenland, Robins and Pearl 1999, p. 39; Gail 1986).
Let `q : ℝ` satisfy `0 < q` and `q < 1` (representing `P(Z = 1)`), let every stratum risk
`r : Bool → Bool → ℝ` satisfy `0 < r x z` and `r x z < 1` for all `x, z : Bool`, and let
`m x = q * r x true + (1 - q) * r x false` be the marginal risk (the mixture that holds when `X` is
independent of `Z`). Suppose `ψ : ℝ` satisfies `ψ ≠ 1` and the constant stratum odds-ratio relation
`odds (r true z) = ψ * odds (r false z)` for every `z : Bool`, and suppose
`r false true ≠ r false false` (`Z` is associated with the response given treatment). Then the
marginal odds ratio `ω = odds (m true) / odds (m false)` satisfies
`(1 < ψ → 1 < ω ∧ ω < ψ) ∧ (ψ < 1 → ψ < ω ∧ ω < 1)`.

Source: Greenland, Robins and Pearl (1999), p. 39 and Table 2, crediting Gail (1986). -/
public theorem marginalOddsRatio_strictly_between (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (r : Bool → Bool → ℝ) (hr0 : ∀ x z, 0 < r x z) (hr1 : ∀ x z, r x z < 1) (ψ : ℝ)
    (hψ : ∀ z, odds (r true z) = ψ * odds (r false z)) (hψ1 : ψ ≠ 1)
    (hassoc : r false true ≠ r false false) :
    let ω := odds (q * r true true + (1 - q) * r true false) /
      odds (q * r false true + (1 - q) * r false false)
    (1 < ψ → 1 < ω ∧ ω < ψ) ∧ (ψ < 1 → ψ < ω ∧ ω < 1) := by
  have _ := hψ1
  exact two_stratum_odds q (r false true) (r false false) (r true true) (r true false) ψ
    hq0 hq1 (hr0 false true) (hr1 false true) (hr0 false false) (hr1 false false)
    (hr0 true true) (hr1 true true) (hr0 true false) (hr1 true false)
    (hψ true) (hψ false) hassoc

end Domains.Biology.StatisticalGenetics.OddsRatioCollapsibility
