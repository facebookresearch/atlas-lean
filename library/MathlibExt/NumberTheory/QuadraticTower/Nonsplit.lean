/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Action
public import MathlibExt.NumberTheory.FrobeniusDensity

/-!
# Non-split finite places outside any prescribed finite set
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset Filter Topology FrobeniusDensity
open scoped ENNReal

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem card_res (v : PrimeAt K) : Nat.card (𝓞 K ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal :=
  (Submodule.cardQuot_apply _).symm.trans (Ideal.absNorm_apply _).symm

private theorem norm_res (v : PrimeAt K) (w : PrimeAt L) (hw : below K w = v) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ w.asIdeal.inertiaDeg (𝓞 K) := by
  have : w.asIdeal.LiesOver v.asIdeal := (over_iff _ _).mp hw
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  let _ := Fintype.ofFinite (𝓞 L ⧸ w.asIdeal)
  let _ := Ideal.Quotient.field v.asIdeal
  rw [← card_res w, ← card_res v, Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank (K := 𝓞 K ⧸ v.asIdeal) (V := 𝓞 L ⧸ w.asIdeal)

theorem norm_res_of_split [IsGalois K L] (v : PrimeAt K) (w : PrimeAt L)
    (hw : below K w = v) (h : #(fibre L v) = finrank K L) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal := by
  have : w.asIdeal.LiesOver v.asIdeal := (over_iff _ _).mp hw
  have he := fibre_product L v
  rw [h, ← mul_one (finrank K L)] at he
  have hh := Nat.eq_one_of_mul_eq_one_left (Nat.eq_of_mul_eq_mul_left (finrank_pos (R := K)
      (M := L)) (show finrank K L * (v.asIdeal.ramificationIdxIn (𝓞 L) *
        v.asIdeal.inertiaDegIn (𝓞 L)) = finrank K L * 1 by simpa using he))
  rw [norm_res v w hw, ← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal Gal(L/K), hh, pow_one]

private theorem sum_fibre (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (s : ℝ) :
    primeSum L s = ∑' v : PrimeAt K, ∑ w ∈ fibre L v, normRpow L s w.asIdeal := by
  let e : ((v : PrimeAt K) × ↥(fibre L v)) ≃ PrimeAt L :=
    { toFun := fun a => a.2.val
      invFun := fun w => ⟨below K w, w, mem_over.mpr rfl⟩
      left_inv := by rintro ⟨v, w, hw⟩; obtain rfl := mem_over.mp hw; rfl
      right_inv := fun _ => rfl }
  rw [primeSum, ← e.tsum_eq (fun w => normRpow L s w.asIdeal), tsum_sigma']
  apply tsum_congr
  intro v
  exact (fibre L v).tsum_subtype fun w => normRpow L s w.asIdeal

private theorem primeSum_le_of_split [IsGalois K L] (hd : finrank K L = 2) (S : Finset (PrimeAt K))
    (h : ∀ v ∉ S, #(fibre L v) = 2) {s : ℝ} (hs : 1 < s) :
    primeSum K s + primeSum K s ≤ primeSum L s + (S.card : ℝ≥0∞) * 2 := by
  classical
  have hS : (S.card : ℝ≥0∞) * 2 = ∑' v : PrimeAt K, if v ∈ S then (2 : ℝ≥0∞) else 0 := by
    rw [tsum_eq_sum (s := S) (fun _ hv => ite_eq_right hv), sum_ite_of_true (fun _ hv => hv)]
    simp
  rw [hS, sum_fibre K L, primeSum, ← tsum_add, ← tsum_add]
  apply tsum_le_tsum
  intro v
  dsimp only
  split_ifs with hv
  · have hp : (1 : ℝ≥0∞) ≤ Ideal.absNorm v.asIdeal := by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le
    have h1 : normRpow K s v.asIdeal ≤ 1 :=
      ENNReal.rpow_le_one_of_one_le_of_neg hp (by linarith)
    exact (add_le_add h1 h1).trans (by rw [one_add_one_eq_two]; exact le_add_self)
  · have he := h v hv
    have hnorm : ∀ w ∈ fibre L v, normRpow L s w.asIdeal = normRpow K s v.asIdeal := by
      intro w hw
      unfold normRpow
      rw [norm_res_of_split v w (mem_over.mp hw) (he.trans hd.symm)]
    rw [sum_congr rfl hnorm, sum_const, he, two_smul, add_zero]

theorem exists_nonsplit [IsGalois K L] (hd : finrank K L = 2) (S : Finset (PrimeAt K)) :
    ∃ v ∉ S, #(fibre L v) ≠ 2 := by
  by_contra! hc
  obtain ⟨a, ha⟩ := (primeSum_toReal_add_log_isBigO K).bound
  obtain ⟨b, hb⟩ := (primeSum_toReal_add_log_isBigO L).bound
  have hl : Tendsto (fun x : ℝ => x - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun x hx => sub_pos.mpr hx⟩
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.continuousAt.tendsto (x := (1 : ℝ))) (s := Set.Ioi 1)).sub_const 1
  have hdv := (Real.tendsto_log_nhdsGT_zero.comp hl).eventually_lt_atBot
    (min (-a) (-2 * a - b - #S * 2) - 1)
  obtain ⟨s, ha, hb, hlog, hs⟩ := (ha.and (hb.and (hdv.and eventually_mem_nhdsWithin))).exists
  change 1 < s at hs
  simp only [Real.norm_eq_abs, abs_one, mul_one, abs_le] at ha hb
  simp only [Function.comp_apply, lt_sub_iff_add_lt, lt_min_iff] at hlog
  have hfin : primeSum L s ≠ ∞ := by
    intro he
    rw [he, ENNReal.toReal_top] at hb
    have ht := ENNReal.toReal_nonneg (a := primeSum K s)
    linarith
  have hi := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, by finiteness⟩)
    (primeSum_le_of_split hd S hc hs)
  have hk : primeSum K s ≠ ∞ := by
    intro he
    rw [he, ENNReal.toReal_top] at ha
    linarith
  rw [ENNReal.toReal_add hk hk, ENNReal.toReal_add hfin (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at hi
  linarith

end NumberField.QuadraticTower.Internal
