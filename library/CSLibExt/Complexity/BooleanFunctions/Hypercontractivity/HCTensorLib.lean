/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.PBiasedTensorize

@[expose] public section

/-!
# Tensorization of the two-point hypercontractive inequality

`PBiasedHCLib p` is the two-point inequality
`((1-p)u + pv)² + ρ²p(1-p)(u-v)² ≤ ((1-p)|u|^(1+ρ²) + p|v|^(1+ρ²))^(2/(1+ρ²))` for all
`u, v` and `ρ ∈ [0, 1]`. It holds at `p = 1/2` (`htl_lib_half`) and fails for every
`p` with `1/2 < p < 1`: with `u = 1 + pε`, `v = 1 - (1-p)ε` and `0 < ρ < 1`, both
sides agree through order two in `ε`, but RHS minus LHS has cubic term
`ρ²(ρ²-1)p(1-p)(2p-1)ε³/3 < 0`, so sufficiently small positive `ε` violates the
inequality. This cubic-term argument is informal: it is not formalized here. The
formal refutation in this library is at `p = 9/10`
(`dtpc_pbiasedHCLib_nine_tenths_false`). At `p = 1` the inequality reduces to
equality, and for `p > 1` the displayed cubic coefficient has the opposite sign, so
this argument gives no refutation there. Assuming it at `p`, tensorization gives the
`n`-coordinate hypercontractive inequality, low-degree weight bounds and per-coordinate
hypercontractivity. The window-conditional route (assuming it on a whole window
`(1/2, q)`) is removed: no nonempty window can satisfy the hypothesis, since any
window with `q > 1/2` contains some `p` with `1/2 < p < min q 1`, refuted by the
informal cubic-term argument.

## Main definitions

* `PBiasedHCLib`: the two-point hypercontractive inequality at bias `p`.

## Main results

* `htl_hypercontractivity_fin`: hypercontractivity from the two-point inequality.
* `htl_lowDegreeWeight_fin`, `htl_perCoord_hc`, `htl_summed_hc`, `htl_capped_hc`:
  low-degree, per-coordinate, summed and capped forms.

The unbiased KKL log-gain is `vgp2_kkl_logGain_half` in
`CSLibExt.Complexity.BooleanFunctions.KKL.VarGapAtHalf`. The window-conditional KKL,
rho-optimise and sharp-threshold consequences were removed: their window hypothesis
holds on no nonempty window (by the informal cubic-term argument above; formally
refuted only at `p = 9/10`).
-/

open scoped BigOperators
open Finset
open Real Set
open StatMech StatMech.OSSS

set_option linter.style.longLine false

namespace StatMech.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two-point hypercontractive inequality at bias `p`: for every `ρ ∈ [0, 1]` and
`u, v : ℝ`, the `ρ`-noised second moment is at most the `q = 1 + ρ²` norm.
Holds at `p = 1/2` (`htl_lib_half`); fails for every `p` with `1/2 < p < 1` by the
informal cubic-term argument in the module documentation (formally refuted at
`p = 9/10` in `dtpc_pbiasedHCLib_nine_tenths_false`); at `p = 1` it is equality. -/
def PBiasedHCLib (p : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ∀ u v : ℝ,
    ((1 - p) * u + p * v) ^ 2 + ρ ^ 2 * (p * (1 - p)) * (u - v) ^ 2
      ≤ ((1 - p) * |u| ^ (1 + ρ ^ 2) + p * |v| ^ (1 + ρ ^ 2)) ^ (2 / (1 + ρ ^ 2))

theorem htl_cons_quadform_eq {p ρ u v : ℝ} :
    (1 - p) * (ptn_kbit p ρ false false * u + ptn_kbit p ρ false true * v) ^ 2
        + p * (ptn_kbit p ρ true false * u + ptn_kbit p ρ true true * v) ^ 2
      = ((1 - p) * u + p * v) ^ 2 + ρ ^ 2 * (p * (1 - p)) * (u - v) ^ 2 := by
  rw [ptn_kbit_ff, ptn_kbit_ft, ptn_kbit_tf, ptn_kbit_tt]; ring

/-- The two-point hypercontractive inequality at the unbiased parameter. -/
theorem htl_lib_half : PBiasedHCLib (1 / 2) := by
  intro ρ h0 h1 u v
  have hbts := bts_twoPointScalar h0 h1 ((u + v) / 2) ((u - v) / 2)
  have ha : (u + v) / 2 + (u - v) / 2 = u := by ring
  have hb : (u + v) / 2 - (u - v) / 2 = v := by ring
  rw [ha, hb] at hbts
  have hLHS : ((1 - (1 / 2 : ℝ)) * u + (1 / 2) * v) ^ 2
        + ρ ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2)) * (u - v) ^ 2
      = ((u + v) / 2) ^ 2 + ρ ^ 2 * ((u - v) / 2) ^ 2 := by ring
  have hRHS : ((|u| ^ (1 + ρ ^ 2) + |v| ^ (1 + ρ ^ 2)) / 2) ^ (2 / (1 + ρ ^ 2))
      = ((1 - (1 / 2 : ℝ)) * |u| ^ (1 + ρ ^ 2) + (1 / 2) * |v| ^ (1 + ρ ^ 2)) ^ (2 / (1 + ρ ^ 2)) := by
    congr 1; ring
  rw [hLHS]
  rw [hRHS] at hbts
  exact hbts

theorem htl_tensorStep {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hqeq : q = 1 + ρ ^ 2) (H : PBiasedHCLib p) (n : ℕ)
    (ih : ∀ g : (Fin n → Bool) → ℝ, ptn_qnorm p 2 (ptn_kop p ρ g) ≤ ptn_qnorm p q g)
    (f : (Fin (n + 1) → Bool) → ℝ) :
    ptn_qnorm p 2 (ptn_kop p ρ f) ≤ ptn_qnorm p q f :=
  ptn_tensorStep_of_twoPoint hp0 hp1 h0 h1 (by rw [hqeq]; positivity) (fun u v hu hv => by
    have h := H ρ h0 h1 u v
    rw [← hqeq, abs_of_nonneg hu, abs_of_nonneg hv] at h
    rw [htl_cons_quadform_eq]
    exact h) n ih f

/-- Hypercontractivity from the two-point inequality: assuming `PBiasedHCLib p`, the
noise operator maps `L^q` to `L²` with `q = 1 + ρ²`. -/
theorem htl_hypercontractivity_fin {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (hqeq : q = 1 + ρ ^ 2) (H : PBiasedHCLib p)
    (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    ptn_qnorm p 2 (ptn_kop p ρ f) ≤ ptn_qnorm p q f := by
  have hq0 : (0:ℝ) < q := by rw [hqeq]; nlinarith [sq_nonneg ρ]
  induction n with
  | zero =>
    rw [ptn_kop_fin_zero, ptn_qnorm_fin_zero (by norm_num : (0:ℝ) < 2),
        ptn_qnorm_fin_zero hq0]
  | succ m ih => exact htl_tensorStep hp0 hp1 h0 h1 hqeq H m (fun g => ih g) f

theorem htl_lowDegreeWeight_fin {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (hqeq : q = 1 + ρ ^ 2) (H : PBiasedHCLib p)
    (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (∑ S : Finset (Fin n), (ρ ^ S.card) ^ 2 * (ptn_coeff p f S) ^ 2)
      ≤ (ptn_qnorm p q f) ^ 2 := by
  have hhc := htl_hypercontractivity_fin hp0 hp1 h0 h1 hqeq H n f
  have hlhsnn : 0 ≤ ptn_qnorm p 2 (ptn_kop p ρ f) := ptn_qnorm_nonneg hp0.le hp1.le 2 _
  have hrhsnn : 0 ≤ ptn_qnorm p q f := ptn_qnorm_nonneg hp0.le hp1.le q f
  have hsq : (ptn_qnorm p 2 (ptn_kop p ρ f)) ^ 2 ≤ (ptn_qnorm p q f) ^ 2 := by
    nlinarith [hhc, hlhsnn, hrhsnn]
  rw [ptn_qnorm2_sq hp0.le hp1.le, ptn_qnormPow2_eq_expect_sq, ptn_kop_eq_noiseOp hp0 hp1,
      ptn_noiseOp_l2sq hp0 hp1] at hsq
  exact hsq

theorem htl_lowDegreeWeight {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (hqeq : q = 1 + ρ ^ 2) (H : PBiasedHCLib p)
    (f : ConfigSpace ι → ℝ) :
    (∑ S : Finset ι, (ρ ^ S.card) ^ 2 * (ptn_coeff p f S) ^ 2)
      ≤ (ptn_qnorm p q f) ^ 2 := by
  set σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with hσ
  have hfin := htl_lowDegreeWeight_fin hp0 hp1 h0 h1 hqeq H (Fintype.card ι)
    (khc_reindex σ f)
  have hL : (∑ S : Finset (Fin (Fintype.card ι)), (ρ ^ S.card) ^ 2 * (ptn_coeff p (khc_reindex σ f) S) ^ 2)
      = ∑ S : Finset ι, (ρ ^ S.card) ^ 2 * (ptn_coeff p f S) ^ 2 := by
    rw [← ptn_noiseOp_l2sq hp0 hp1, ← ptn_noiseOp_l2sq hp0 hp1,
        ← ptn_kop_eq_noiseOp hp0 hp1, ← ptn_kop_eq_noiseOp hp0 hp1,
        ptn_kop_reindex σ p ρ f]
    rw [show (fun ω => (khc_reindex σ (ptn_kop p ρ f) ω) ^ 2)
        = khc_reindex σ (fun x => (ptn_kop p ρ f x) ^ 2) from rfl, ptn_expect_reindex]
  rw [hL, ptn_qnorm_reindex σ p q f] at hfin
  exact hfin

theorem htl_perCoord_hc {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hqeq : q = 1 + ρ ^ 2) (H : PBiasedHCLib p)
    (φ : ConfigSpace ι → Bool) (e : ι) :
    (∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
        (ρ ^ (S.erase e).card) ^ 2 * (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S
          / ptn_sigma p) ^ 2)
      ≤ (OSSS.infl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) e) ^ (2 / q) := by
  set f := fun ω => if φ ω then (1 : ℝ) else 0 with hf
  have hq0 : (0:ℝ) < q := by rw [hqeq]; nlinarith [sq_nonneg ρ]
  have hldw := htl_lowDegreeWeight hp0 hp1 h0 h1 hqeq H (bph_deriv f e)
  rw [show (∑ S : Finset ι, (ρ ^ S.card) ^ 2 * (ptn_coeff p (bph_deriv f e) S) ^ 2)
      = OSSS.expect (OSSS.bernoulliWeight p) (fun x => (ptn_kop p ρ (bph_deriv f e) x) ^ 2) from by
        rw [ptn_kop_eq_noiseOp hp0 hp1, ptn_noiseOp_l2sq hp0 hp1]] at hldw
  rw [ptn_kop_deriv_l2sq hp0 hp1] at hldw
  rw [ptn_qnorm_deriv_sq hp0 hp1 (by linarith : (0:ℝ) < q)] at hldw
  exact hldw

theorem htl_summed_hc {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hqeq : q = 1 + ρ ^ 2) (H : PBiasedHCLib p)
    (φ : ConfigSpace ι → Bool) :
    (1 / (ptn_sigma p) ^ 2) * ∑ S : Finset ι, (S.card : ℝ) * ((ρ ^ (S.card - 1)) ^ 2
        * (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ ∑ e : ι, (OSSS.infl (OSSS.bernoulliWeight p)
          (fun ω => if φ ω then (1 : ℝ) else 0) e) ^ (2 / q) :=
  (ptn_sum_card_mul_sq_eq_sum_coord (ptn_sigma p) ρ
    (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0))).trans_le
    (Finset.sum_le_sum fun e _ => htl_perCoord_hc hp0 hp1 h0 h1 hqeq H φ e)

theorem htl_capped_hc [Nonempty ι] {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (hqeq : q = 1 + ρ ^ 2) (hq2 : q ≤ 2)
    (H : PBiasedHCLib p) (φ : ConfigSpace ι → Bool) :
    (1 / (ptn_sigma p) ^ 2) * ∑ S : Finset ι, (S.card : ℝ) * ((ρ ^ (S.card - 1)) ^ 2
        * (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ (maxInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)) ^ (2 / q - 1)
        * totalInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) := by
  have hq1 : 1 ≤ q := by rw [hqeq]; nlinarith [sq_nonneg ρ]
  exact le_trans (htl_summed_hc hp0 hp1 h0 h1 hqeq H φ) (ptn_cap_sum hp0 hp1 hq1 hq2 φ)

theorem htl_master_open [Nonempty ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (H : PBiasedHCLib p)
    (φ : ConfigSpace ι → Bool) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (∑ S : Finset ι, 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1)
        * (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ (maxInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)) ^ (u / (2 - u))
        * totalInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) := by
  set f := fun ω => if φ ω then (1 : ℝ) else 0 with hf
  set δ := maxInfl (OSSS.bernoulliWeight p) f with hδ
  set T := totalInfl (OSSS.bernoulliWeight p) f with hT
  set cc := fun S : Finset ι => (ptn_coeff p f S) ^ 2 with hcc
  have hu1' : (0:ℝ) ≤ 1 - u := by linarith
  set ρ := Real.sqrt (1 - u) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hρsq : ρ ^ 2 = 1 - u := Real.sq_sqrt hu1'
  set q := 2 - u with hq
  have hq1 : 1 ≤ q := by rw [hq]; linarith
  have hq2 : q ≤ 2 := by rw [hq]; linarith
  have hqpos : 0 < q := by rw [hq]; linarith
  have hqeq : q = 1 + ρ ^ 2 := by rw [hρsq, hq]; ring
  have hcap := htl_capped_hc hp0 hp1 hρ0 hρ1 hqeq hq2 H φ
  have hσ2sq : (0:ℝ) < (ptn_sigma p)^2 := pow_pos (ptn_sigma_pos hp0 hp1) 2
  have hσne : ptn_sigma p ≠ 0 := (ptn_sigma_pos hp0 hp1).ne'
  have hσ2val : (ptn_sigma p)^2 = p*(1-p) := ptn_sigma_sq hp0 hp1
  have h2u : (2 : ℝ) - u ≠ 0 := by intro h; rw [hq] at hqpos; linarith
  have hexp : 2 / q - 1 = u / (2 - u) := by
    rw [hq, div_sub_one h2u]; ring_nf
  have hpow : ∀ S : Finset ι, (ρ ^ (S.card - 1)) ^ 2 = (1 - u) ^ (S.card - 1) := by
    intro S; rw [← pow_mul, mul_comm, pow_mul, hρsq]
  have hLHS : (∑ S : Finset ι, 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1) * cc S)
      = 4 * (ptn_sigma p)^2 * ((1 / (ptn_sigma p) ^ 2)
          * ∑ S : Finset ι, (S.card : ℝ) * ((ρ ^ (S.card - 1)) ^ 2 * cc S)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [hpow S]
    field_simp
  have h4σ : 4 * (ptn_sigma p)^2 ≤ 1 := by rw [hσ2val]; nlinarith [sq_nonneg (1 - 2*p)]
  have h4σnn : (0:ℝ) ≤ 4 * (ptn_sigma p)^2 := by positivity
  have hRHSnn : 0 ≤ δ ^ (2 / q - 1) * T := by
    apply mul_nonneg (Real.rpow_nonneg ?_ _)
    · exact kkl_totalInfl_nonneg (OSSS.bernoulliWeight_isProbWeight hp0.le hp1.le) f
    · exact kkl_maxInfl_nonneg (OSSS.bernoulliWeight_isProbWeight hp0.le hp1.le) f
  calc (∑ S : Finset ι, 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1) * cc S)
      = 4 * (ptn_sigma p)^2 * ((1 / (ptn_sigma p) ^ 2)
          * ∑ S : Finset ι, (S.card : ℝ) * ((ρ ^ (S.card - 1)) ^ 2 * cc S)) := hLHS
    _ ≤ 4 * (ptn_sigma p)^2 * (δ ^ (2 / q - 1) * T) :=
        mul_le_mul_of_nonneg_left hcap h4σnn
    _ ≤ 1 * (δ ^ (2 / q - 1) * T) := mul_le_mul_of_nonneg_right h4σ hRHSnn
    _ = δ ^ (u / (2 - u)) * T := by rw [one_mul, hexp]

theorem htl_lib_rho_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u v : ℝ) :
    ((1 - p) * u + p * v) ^ 2 + (0 : ℝ) ^ 2 * (p * (1 - p)) * (u - v) ^ 2
      ≤ ((1 - p) * |u| ^ (1 + (0:ℝ) ^ 2) + p * |v| ^ (1 + (0:ℝ) ^ 2)) ^ (2 / (1 + (0:ℝ) ^ 2)) := by
  have h1p : 0 ≤ 1 - p := by linarith
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
  rw [Real.rpow_one, Real.rpow_one, show (2 : ℝ) / 1 = 2 by norm_num,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hbase : |(1 - p) * u + p * v| ≤ (1 - p) * |u| + p * |v| := by
    calc |(1 - p) * u + p * v| ≤ |(1 - p) * u| + |p * v| := abs_add_le _ _
      _ = (1 - p) * |u| + p * |v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1p, abs_of_nonneg hp0]
  calc ((1 - p) * u + p * v) ^ 2 = |(1 - p) * u + p * v| ^ 2 := (sq_abs _).symm
    _ ≤ ((1 - p) * |u| + p * |v|) ^ 2 := by
        apply pow_le_pow_left₀ (abs_nonneg _) hbase

end StatMech.Probability
