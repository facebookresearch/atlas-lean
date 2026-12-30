/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.Analysis.Complex.LogOnBall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Logarithmic derivatives on the boundaries of a strip containing all zeros

Remove only the zeros inside a disk. The resulting logarithmic derivative varies
by little on a fixed compact set when the radius is large. Each removed factor
contributes a nonpositive real part on the left boundary and a nonnegative one
on the right, away from its zero.
-/

open Complex Filter Metric Topology

namespace MetaMathlibExt

variable {f : ℂ → ℂ} {R : ℝ} {z w : ℂ}

private theorem remove_root (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    {a : ℂ} (ha : f a = 0) :
    ∃ (g : ℂ → ℂ) (m : ℕ), Differentiable ℂ g ∧ g a ≠ 0 ∧
      ∀ u : ℂ, u ≠ a → g u = (-a) ^ m * (f u / (u - a) ^ m) := by
  have ha0 : a ≠ 0 := by rintro rfl; exact one_ne_zero (h0.symm.trans ha)
  have han : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf.analyticAt x
  have hord : analyticOrderAt f a ≠ ⊤ :=
    han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 0)
      (Set.mem_univ a) (by rw [(hf.analyticAt 0).analyticOrderAt_eq_zero.mpr (by simp [h0])]
                           exact WithTop.zero_ne_top)
  obtain ⟨v, hv, hva, he⟩ := (hf.analyticAt a).analyticOrderAt_ne_top.mp hord
  let m := analyticOrderNatAt f a
  let q := fun u : ℂ => if u = a then v a else f u / (u - a) ^ m
  have hq : Differentiable ℂ q := by
    intro u
    by_cases h : u = a
    · subst u
      apply (hv.congr (g := q) ?_).differentiableAt
      filter_upwards [he] with y hy
      by_cases hya : y = a
      · simp [q, hya]
      · change f y = (y - a) ^ m * v y at hy
        simp [q, hya, hy, pow_ne_zero m (sub_ne_zero.mpr hya)]
    · have hd : DifferentiableAt ℂ (fun x => f x / (x - a) ^ m) u :=
        (hf u).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr h))
      apply hd.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds h] with y hy
      simp [q, hy]
  refine ⟨fun u => (-a) ^ m * q u, m, hq.const_mul _, ?_, ?_⟩
  · simpa [q] using mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr ha0)) hva
  · intro u hu
    simp [q, hu]

private theorem logDeriv_remove {g : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hf : Differentiable ℂ f) (ha : a ≠ 0) (hz : z ≠ a) (hfz : f z ≠ 0)
    (hg : ∀ u : ℂ, u ≠ a → g u = (-a) ^ m * (f u / (u - a) ^ m)) :
    (logDeriv g z).re = (logDeriv f z).re - m * ((z.re - a.re) / normSq (z - a)) := by
  have he : g =ᶠ[𝓝 z] fun u => (-a) ^ m * (f u / (u - a) ^ m) :=
    (eventually_ne_nhds hz).mono hg
  have hd := (hasDerivAt_id' z).sub_const a
  rw [(logDeriv_congr_nhds he).eq_of_nhds,
    logDeriv_const_mul _ _ (pow_ne_zero _ (neg_ne_zero.mpr ha)),
    logDeriv_fun_div (g := fun u => (u - a) ^ m) _ hfz (pow_ne_zero m (sub_ne_zero.mpr hz)) (hf z)
      (hd.differentiableAt.pow m), logDeriv_fun_pow hd.differentiableAt, logDeriv_apply _ z,
    logDeriv_apply _ z, hd.deriv, one_div]
  simp [Complex.mul_re, Complex.inv_re]

private theorem remove_finite (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (hz : f z ≠ 0) (hw : f w ≠ 0) (hl : ∀ a, f a = 0 → w.re ≤ a.re ∧ a.re ≤ z.re)
    (S : Set ℂ) (hS : S.Finite) (he : ∀ a, a ∈ S ↔ ‖a‖ < 2 * R ∧ f a = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 1 ∧ (∀ a ∈ ball 0 (2 * R), g a ≠ 0) ∧
      (∀ u, ‖u‖ = 4 * R → ‖g u‖ ≤ ‖f u‖) ∧
      (logDeriv f w).re - (logDeriv f z).re ≤ (logDeriv g w).re - (logDeriv g z).re := by
  induction S, hS using Set.Finite.induction_on generalizing f with
  | empty =>
    refine ⟨f, hf, h0, ?_, fun u _ => le_rfl, le_rfl⟩
    intro a ha hfa
    exact Set.notMem_empty a ((he a).mpr ⟨by simpa [mem_ball] using ha, hfa⟩)
  | @insert a S ha _ ih =>
    obtain ⟨haR, hfa⟩ := (he a).mp (Set.mem_insert a S)
    have ha0 : a ≠ 0 := by rintro rfl; exact one_ne_zero (h0.symm.trans hfa)
    obtain ⟨q, m, hq, hqa, hval⟩ := remove_root hf h0 hfa
    have hn : (-a) ^ m ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr ha0)
    have hq0 : q 0 = 1 := by
      rw [hval 0 ha0.symm, h0, zero_sub, one_div, mul_inv_cancel₀ hn]
    have hiff (u : ℂ) : q u = 0 ↔ u ≠ a ∧ f u = 0 := by
      by_cases h : u = a
      · simp [h, hqa]
      · simp [hval u h, hn, h, pow_ne_zero m (sub_ne_zero.mpr h)]
    have hqz : q z ≠ 0 := fun h => hz ((hiff z).mp h).2
    have hqw : q w ≠ 0 := fun h => hw ((hiff w).mp h).2
    have hset (u : ℂ) : u ∈ S ↔ ‖u‖ < 2 * R ∧ q u = 0 := by
      rw [hiff]
      by_cases h : u = a
      · simp [h, ha]
      · simpa [h] using he u
    obtain ⟨g, hg, hg0, hne, hmax, hlog⟩ :=
      ih hq hq0 hqz hqw (fun u hu => hl u ((hiff u).mp hu).2) hset
    refine ⟨g, hg, hg0, hne, ?_, le_trans ?_ hlog⟩
    · intro u hu
      have hle : ‖a‖ < ‖u - a‖ := by linarith [norm_sub_norm_le u a]
      have hua : u ≠ a := ne_of_apply_ne norm (by linarith [norm_nonneg a])
      apply (hmax u hu).trans
      rw [hval u hua, norm_mul, norm_div, norm_pow, norm_pow, norm_neg, ← mul_div_assoc,
        div_le_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hua)) _), mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) hle.le _) (norm_nonneg _)
    · rw [logDeriv_remove hf ha0 (show w ≠ a by rintro rfl; contradiction) hw hval,
        logDeriv_remove hf ha0 (show z ≠ a by rintro rfl; contradiction) hz hval]
      obtain ⟨hlw, hlz⟩ := hl a hfa
      apply sub_le_sub
      · apply le_sub_iff_add_le.mpr
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlw) (normSq_nonneg _)))
      · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (sub_nonneg.mpr hlz) (normSq_nonneg _)))

private theorem norm_deriv_of_re_le {g : ℂ → ℂ} {M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (ball 0 (2 * R))) (hg0 : g 0 = 0)
    (hb : ∀ u ∈ ball 0 (2 * R), (g u).re ≤ M) (hz : z ∈ ball 0 (R / 2)) :
    ‖deriv g z‖ ≤ 2 * M / (R / 2) := by
  have hsub : closedBall z (R / 2) ⊆ ball (0 : ℂ) R := by
    intro u hu
    rw [mem_closedBall] at hu
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle u z 0]
  have hsub' : ball (0 : ℂ) R ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  apply norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    (hg.diffContOnCl_ball (hsub.trans hsub'))
  intro u hu
  have huR := hsub (sphere_subset_closedBall hu)
  apply (borelCaratheodory_zero hM hg hb (by positivity) (hsub' huR) hg0).trans
  rw [mem_ball, dist_zero_right] at huR
  rw [div_le_iff₀ (by linarith : 0 < 2 * R - ‖u‖)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem logDeriv_near_center {g : ℂ → ℂ} {M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hg : Differentiable ℂ g) (hg0 : g 0 = 1) (hne : ∀ a ∈ ball 0 (2 * R), g a ≠ 0)
    (hb : ∀ u, ‖u‖ = 4 * R → ‖g u‖ ≤ Real.exp M) (hz : ‖z‖ < R / 2) :
    ‖logDeriv g z - logDeriv g 0‖ ≤ 16 * M / R ^ 2 * ‖z‖ := by
  have hsub : ball (0 : ℂ) (R / 2) ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  have hc : (0 : ℂ) ∈ ball 0 (R / 2) := mem_ball_self (by positivity)
  have hzc : z ∈ ball 0 (R / 2) := by simpa [mem_ball]
  obtain ⟨L, hL, h0, hval⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball
    0 (2 * R) g hg.differentiableOn hne 0 (by simp [hg0]) (hsub hc)
  have hreal (u : ℂ) (hu : u ∈ ball 0 (2 * R)) : (L u).re ≤ M := by
    rw [← Real.exp_le_exp, ← Complex.norm_exp, hval u hu]
    apply norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0 : ℂ)) (r := 4 * R))
      hg.diffContOnCl
    · rw [frontier_ball _ (by positivity)]
      exact fun t ht => hb t (by simpa [mem_sphere] using ht)
    · exact subset_closure (ball_subset_ball (by linarith : 2 * R ≤ 4 * R) hu)
  have he (u : ℂ) (hu : u ∈ ball 0 (2 * R)) : logDeriv g u = deriv L u := by
    have hd := (hL.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt.cexp
    have hd' := hd.congr_of_eventuallyEq (show g =ᶠ[𝓝 u] fun t => exp (L t) from
      by filter_upwards [isOpen_ball.mem_nhds hu] with t ht using (hval t ht).symm)
    rw [logDeriv_apply, hd'.deriv, ← hval u hu, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  have hbound (u : ℂ) (hu : u ∈ ball 0 (R / 2)) := norm_deriv_of_re_le hR hM hL h0 hreal hu
  have hmaps : Set.MapsTo (deriv L) (ball 0 (R / 2)) (closedBall (deriv L 0) (8 * M / R)) := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hbound u hu) (hbound 0 hc)).trans
    exact le_of_eq (by ring)
  have h := dist_le_div_mul_dist_of_mapsTo_ball ((hL.deriv isOpen_ball).mono hsub) hmaps hzc
  rw [dist_zero_right, dist_eq_norm] at h
  rw [he z (hsub hzc), he 0 (hsub hc)]
  convert h using 1
  ring

/-- Let `f` be entire with `f 0 = 1`. Suppose `C > 0` and, for every sufficiently large `R`,
`‖f u‖ ≤ exp (C R log R)` on the circle `‖u‖ = 4 R`. If `f` is nonzero at `w` and `z` and every
zero `a` satisfies `re w ≤ re a ≤ re z`, then `Re (f'/f)(w) ≤ Re (f'/f)(z)`. -/
public theorem logDeriv_re_le_of_zeros_between (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    {C : ℝ} (hC : 0 < C)
    (hgrowth : ∀ᶠ r : ℝ in atTop, ∀ u : ℂ, ‖u‖ = 4 * r → ‖f u‖ ≤ Real.exp (C * r * Real.log r))
    (hw : f w ≠ 0) (hz : f z ≠ 0) (hl : ∀ a, f a = 0 → w.re ≤ a.re ∧ a.re ≤ z.re) :
    (logDeriv f w).re ≤ (logDeriv f z).re := by
  have ht : Tendsto (fun r : ℝ => 16 * C * (Real.log r / r) * (‖w‖ + ‖z‖)) atTop (𝓝 0) := by
    simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul
      (16 * C)).mul_const (‖w‖ + ‖z‖)
  apply sub_nonpos.mp
  apply ge_of_tendsto ht
  filter_upwards [hgrowth, eventually_gt_atTop 1, eventually_gt_atTop (2 * ‖w‖),
    eventually_gt_atTop (2 * ‖z‖)] with r hg hr hwr hzr
  have hr' : 0 < r := by linarith
  have han : AnalyticOnNhd ℂ f (closedBall 0 (2 * r)) := fun u _ => hf.analyticAt u
  have hzero := han.preimage_zero_mem_codiscreteWithin (show f 0 ≠ 0 by simp [h0])
    (mem_closedBall_self (by positivity)) (isConnected_closedBall (by positivity))
  have hfin : Set.Finite {u : ℂ | ‖u‖ < 2 * r ∧ f u = 0} := by
    apply ((isCompact_closedBall _ _).finite_sdiff_of_mem_codiscreteWithin hzero).subset
    rintro u ⟨hu, hu'⟩
    exact ⟨by simpa [mem_closedBall] using hu.le, fun h => h hu'⟩
  obtain ⟨g, hd, h1, hne, hbound, hdiff⟩ := remove_finite hf h0 hz hw hl _ hfin (fun _ => Iff.rfl)
  have hM : 0 < C * r * Real.log r := mul_pos (mul_pos hC hr') (Real.log_pos hr)
  have hb {z : ℂ} := logDeriv_near_center (z := z) hr' hM hd h1 hne
    (fun u hu => (hbound u hu).trans (hg u hu))
  apply hdiff.trans
  calc
    _ = (logDeriv g w - logDeriv g 0).re + (logDeriv g 0 - logDeriv g z).re := by
      simp only [sub_re]
      ring
    _ ≤ ‖logDeriv g w - logDeriv g 0‖ + ‖logDeriv g 0 - logDeriv g z‖ :=
      add_le_add (re_le_norm _) (re_le_norm _)
    _ ≤ _ := by
      rw [norm_sub_rev (logDeriv g 0)]
      apply (add_le_add (hb (z := w) (by linarith)) (hb (z := z) (by linarith))).trans
      exact le_of_eq (by field_simp)

end MetaMathlibExt
