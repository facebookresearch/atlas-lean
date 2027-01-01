/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.SharpeLotkaFellerRenewal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace DomainsTest.Biology.Ecology.SharpeLotkaFellerRenewal

open MeasureTheory Filter Topology Set Real
open scoped ENNReal
open WantedExt.Biology.Ecology.SharpeLotkaFellerRenewalWanted

/-- For decreasing forcing, the upper and lower sums differ by the first rectangle. -/
private lemma directlyRiemannIntegrable_of_antitoneOn {g : ℝ → ℝ}
    (hg0 : ∀ t, 0 ≤ g t) (hg : AntitoneOn g (Ici 0)) (hi : Integrable g) :
    DirectlyRiemannIntegrable g := by
  let I := ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (g t)
  have hI : I ≠ ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)).mp hi.integrableOn.2 |>.ne
  let U (h : ℝ) := ∑' n : ℕ, ENNReal.ofReal h *
    ⨆ t ∈ Icc (n * h) ((n + 1) * h), ENNReal.ofReal (g t)
  let L (h : ℝ) := ∑' n : ℕ, ENNReal.ofReal h *
    ⨅ t ∈ Icc (n * h) ((n + 1) * h), ENNReal.ofReal (g t)
  let R (h : ℝ) := ENNReal.ofReal h * ENNReal.ofReal (g 0)
  have hs (h : ℝ) (hh : 0 < h) : L h ≤ I ∧ I ≤ U h ∧ U h = R h + L h := by
    let l (n : ℕ) : ℝ := n * h
    have hl0 (n : ℕ) : 0 ≤ l n := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hl : StrictMono l := fun n m hnm => mul_lt_mul_of_pos_right (by exact_mod_cast hnm) hh
    have hsup (n : ℕ) :
        (⨆ t ∈ Icc (l n) (l (n + 1)), ENNReal.ofReal (g t)) = ENNReal.ofReal (g (l n)) := by
      have he := hl.monotone (Nat.le_succ n)
      apply le_antisymm
      · exact iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal
          (hg (hl0 n) ((hl0 n).trans ht.1) ht.1)
      · exact le_iSup_of_le (l n) (le_iSup_of_le ⟨le_rfl, he⟩ le_rfl)
    have hinf (n : ℕ) :
        (⨅ t ∈ Icc (l n) (l (n + 1)), ENNReal.ofReal (g t)) =
          ENNReal.ofReal (g (l (n + 1))) := by
      have he := hl.monotone (Nat.le_succ n)
      apply le_antisymm
      · exact iInf_le_of_le (l (n + 1)) (iInf_le_of_le ⟨he, le_rfl⟩ le_rfl)
      · exact le_iInf₂ fun t ht => ENNReal.ofReal_le_ofReal
          (hg ((hl0 n).trans ht.1) (hl0 _) ht.2)
    have hu : U h = ∑' n : ℕ, ENNReal.ofReal h * ENNReal.ofReal (g (l n)) := by
      simp only [U]
      apply tsum_congr
      intro n
      rw [← Nat.cast_succ]
      exact congrArg (ENNReal.ofReal h * ·) (hsup n)
    have hL : L h = ∑' n : ℕ, ENNReal.ofReal h * ENNReal.ofReal (g (l (n + 1))) := by
      simp only [L]
      apply tsum_congr
      intro n
      rw [← Nat.cast_succ]
      exact congrArg (ENNReal.ofReal h * ·) (hinf n)
    let S (n : ℕ) := Ico (l n) (l (n + 1))
    have hcover : (⋃ n, S n) = Ici 0 := by
      ext t
      simp only [mem_iUnion, mem_Ici]
      refine ⟨fun ⟨n, hn⟩ => (hl0 n).trans hn.1, fun ht => ?_⟩
      refine ⟨⌊t / h⌋₊, (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le)), ?_⟩
      exact (div_lt_iff₀ hh).mp (by simpa only [Nat.cast_succ] using Nat.lt_floor_add_one (t / h))
    have hdisj : Pairwise (fun n m => Disjoint (S n) (S m)) := by
      intro n m hnm
      rw [disjoint_left]
      intro t hn hm
      rcases lt_or_gt_of_ne hnm with hnm | hmn
      · exact (not_lt_of_ge ((hl.monotone (Nat.succ_le_of_lt hnm)).trans hm.1)) hn.2
      · exact (not_lt_of_ge ((hl.monotone (Nat.succ_le_of_lt hmn)).trans hn.1)) hm.2
    have hsplit : I = ∑' n, ∫⁻ t in S n, ENNReal.ofReal (g t) := by
      change (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (g t)) = _
      rw [← hcover]
      exact lintegral_iUnion (fun _ => measurableSet_Ico) hdisj _
    have hlen (n : ℕ) : volume (S n) = ENNReal.ofReal h := by
      change volume (Ico (l n) (l (n + 1))) = _
      rw [Real.volume_Ico]
      congr 1
      simp only [l, Nat.cast_succ]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hL, hsplit]
      apply tsum_le_tsum
      intro n
      change ENNReal.ofReal h * ENNReal.ofReal (g (l (n + 1))) ≤
        ∫⁻ t in S n, ENNReal.ofReal (g t)
      rw [mul_comm, ← hlen n, ← setLIntegral_const]
      exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ico).mono fun t ht =>
        ENNReal.ofReal_le_ofReal (hg ((hl0 n).trans ht.1) (hl0 _) ht.2.le))
    · rw [hu, hsplit]
      apply tsum_le_tsum
      intro n
      change (∫⁻ t in S n, ENNReal.ofReal (g t)) ≤ ENNReal.ofReal h * ENNReal.ofReal (g (l n))
      rw [mul_comm (ENNReal.ofReal h), ← hlen n, ← setLIntegral_const]
      exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ico).mono fun t ht =>
        ENNReal.ofReal_le_ofReal (hg (hl0 n) ((hl0 n).trans ht.1) ht.1))
    · rw [hu, hL, tsum_eq_zero_add' CompleteLattice.summable]
      simp [R, l]
  have hR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous R :=
      (ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).comp ENNReal.continuous_ofReal
    have ht : Tendsto R (𝓝[>] 0) (𝓝 (R 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [R, ENNReal.ofReal_zero, zero_mul] using ht
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  refine ⟨fun t _ => hg0 t, fun h hh => ?_, I, hI, ?_, ?_⟩
  · change U h ≠ ∞
    rw [(hs h hh).2.2]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ne_top_of_le_ne_top hI (hs h hh).1⟩
  · change Tendsto U (𝓝[>] 0) (𝓝 I)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun h => R h + I) (𝓝[>] 0) (𝓝 I) by simpa using hR.add tendsto_const_nhds)
      (hp.mono fun h hh => (hs h hh).2.1) (hp.mono fun h hh => ?_)
    rw [(hs h hh).2.2]
    exact add_le_add_right (hs h hh).1 _
  · change Tendsto L (𝓝[>] 0) (𝓝 I)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun h => I - R h) (𝓝[>] 0) (𝓝 I) by
        simpa only [tsub_zero, Function.comp_def] using
          ((ENNReal.continuous_sub_left hI).tendsto 0).comp hR)
      tendsto_const_nhds (hp.mono fun h hh => ?_) (hp.mono fun h hh => (hs h hh).1)
    exact tsub_le_iff_left.mpr ((hs h hh).2.1.trans_eq (hs h hh).2.2)

private noncomputable def maternity : ℝ → ℝ := (Ioc 0 1).indicator exp

private noncomputable def births : ℝ → ℝ := (Ici 0).indicator exp

private noncomputable def forcing : ℝ → ℝ :=
  (Icc 0 1).indicator (fun t => exp t * (1 - t))

private lemma cancel_exp_indicator (s : Set ℝ) (f : ℝ → ℝ) (t : ℝ) :
    exp (-t) * s.indicator (fun a => exp a * f a) t = s.indicator f t := by
  by_cases ht : t ∈ s
  · simp only [indicator_of_mem ht, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  · simp [indicator_of_notMem ht]

private lemma tilted_maternity (t : ℝ) :
    exp (-t) * maternity t = (Ioc 0 1).indicator (fun _ => 1) t := by
  simpa [maternity] using cancel_exp_indicator (Ioc 0 1) (fun _ => 1) t

private lemma tilted_births (t : ℝ) :
    exp (-t) * births t = (Ici 0).indicator (fun _ => 1) t := by
  simpa [births] using cancel_exp_indicator (Ici 0) (fun _ => 1) t

private lemma renewal_eq (t : ℝ) :
    births t = forcing t + ∫ a, births (t - a) * maternity a := by
  have hfun (a : ℝ) : births (t - a) * maternity a =
      (Ioc 0 (min 1 t)).indicator (fun _ => exp t) a := by
    have hm : a ∈ Ioc 0 (min 1 t) ↔ a ∈ Ioc (0 : ℝ) 1 ∧ t - a ∈ Ici 0 := by
      simp only [mem_Ioc, mem_Ici, le_min_iff, sub_nonneg]
      tauto
    by_cases ha : a ∈ Ioc (0 : ℝ) 1 <;> by_cases ht : t - a ∈ Ici 0 <;>
      simp [births, maternity, hm, ha, ht, ← exp_add]
  simp_rw [hfun]
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, Real.volume_real_Ioc, sub_zero]
  by_cases ht : 0 ≤ t
  · by_cases h1 : t ≤ 1
    · rw [min_eq_right h1, max_eq_left ht, births, forcing,
        indicator_of_mem (mem_Ici.mpr ht), indicator_of_mem (mem_Icc.mpr ⟨ht, h1⟩)]
      ring
    · have hf : t ∉ Icc (0 : ℝ) 1 := fun h => h1 h.2
      simp [births, forcing, hf, mem_Ici.mpr ht, min_eq_left (le_of_not_ge h1)]
  · have hf : t ∉ Icc (0 : ℝ) 1 := fun h => ht h.1
    simp [births, forcing, hf, mem_Ici, ht, min_eq_right (by linarith : t ≤ 1),
      max_eq_right (le_of_not_ge ht)]

-- The tilted law is uniform on (0, 1]. Both the tilted forcing mass and mean age are 1/2.
example : Tendsto (fun t => exp (-t) * births t) atTop (𝓝 1) := by
  let g : ℝ → ℝ := (Icc 0 1).indicator (fun t => 1 - t)
  have hg0 (t : ℝ) : 0 ≤ g t := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simpa only [g, indicator_of_mem ht] using sub_nonneg.mpr ht.2
    · simp [g, ht]
  have hgi : Integrable g :=
    ((continuous_const.sub continuous_id).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hg_eq (t : ℝ) (ht : 0 ≤ t) : g t = max (1 - t) 0 := by
    by_cases h : t ≤ 1
    · simp [g, mem_Icc.mpr ⟨ht, h⟩, max_eq_left (sub_nonneg.mpr h)]
    · have hn : t ∉ Icc (0 : ℝ) 1 := fun hx => h hx.2
      simp [g, hn, max_eq_right (by linarith : 1 - t ≤ 0)]
  have hgdri : DirectlyRiemannIntegrable g :=
    directlyRiemannIntegrable_of_antitoneOn hg0
      (fun x hx y hy hxy => by rw [hg_eq x hx, hg_eq y hy]; gcongr) hgi
  have hgm : Measurable forcing :=
    (continuous_exp.mul (continuous_const.sub continuous_id)).measurable.indicator measurableSet_Icc
  have htilt (t : ℝ) : exp (-t) * forcing t = g t := cancel_exp_indicator _ _ t
  have hrate : (∫ a, exp (-(1 * a)) * maternity a) = 1 := by
    simp_rw [one_mul, tilted_maternity]
    rw [integral_indicator_const _ measurableSet_Ioc]
    norm_num [smul_eq_mul, Real.volume_real_Ioc]
  have hmfun : (fun a => a * (exp (-(1 * a)) * maternity a)) =
      (Ioc 0 1).indicator (fun a => a) := by
    funext a
    rw [one_mul, tilted_maternity]
    by_cases ha : a ∈ Ioc (0 : ℝ) 1 <;> simp [ha]
  have hm : Integrable (fun a => a * (exp (-(1 * a)) * maternity a)) := by
    rw [hmfun]
    exact (continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc
  have hq : (∫ a, a * (exp (-(1 * a)) * maternity a)) = 1 / 2 := by
    rw [hmfun, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]
    norm_num
  have hmass : (∫ t in Ioi 0, exp (-(1 * t)) * forcing t) = 1 / 2 := by
    simp_rw [one_mul, htilt]
    have he : (Ioi (0 : ℝ)) ∩ Icc 0 1 = Ioc 0 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.le, h.2⟩⟩
    have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
      continuous_id.intervalIntegrable _ _
    have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    change (∫ t in Ioi (0 : ℝ), (Icc 0 1).indicator (fun t => 1 - t) t) = _
    rw [setIntegral_indicator measurableSet_Icc, he,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_sub hc hid,
      intervalIntegral.integral_const, integral_id]
    norm_num [smul_eq_mul]
  have h := tendsto_exp_neg_mul_births maternity
    (continuous_exp.measurable.indicator measurableSet_Ioc)
    (fun t => by by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [maternity, ht, (exp_pos t).le])
    (fun t ht => indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from
      fun h => (not_lt_of_ge ht.le) h.1) _)
    1 hrate hm births forcing renewal_eq hgm
    (fun t => by
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · rw [forcing, indicator_of_mem ht]; exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr ht.2)
      · simp [forcing, ht])
    (fun t ht => indicator_of_notMem (show t ∉ Icc (0 : ℝ) 1 from
      fun h => (not_le_of_gt ht) h.1) _)
    (by simpa only [one_mul, htilt] using hgdri)
    (continuous_exp.measurable.indicator measurableSet_Ici)
    (fun t ht => indicator_of_notMem (not_le_of_gt ht) _)
    (fun _ => ⟨1, fun t _ => by
      rw [one_mul, tilted_births]
      by_cases ht : t ∈ Ici (0 : ℝ) <;> simp [ht]⟩)
  rw [hq, hmass, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h
  simpa only [one_mul] using h

end DomainsTest.Biology.Ecology.SharpeLotkaFellerRenewal
