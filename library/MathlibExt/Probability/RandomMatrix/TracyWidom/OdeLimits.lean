/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic

/-!
# Limits of solutions of differential equations

## Main results

* `tendsto_of_ode_backward` : continuous dependence of a solution on the parameters and on the
  value at the right end point of an interval, with no a priori bound on the approximations.
* `exists_limit_of_ode` : bounded solutions converge along an ultrafilter to a solution of the
  limiting equation.
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.Probability.TracyWidom

noncomputable section

section Generic

variable {Θ E ι : Type*} [NormedAddCommGroup Θ] [ProperSpace Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

omit [NormedSpace ℝ E] in
-- A uniform Lipschitz constant on bounded sets.
private lemma exists_lipschitz_bound {f : Θ × ℝ × E → E} (hf : LocallyLipschitz f) (R : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ w w' : Θ × ℝ × E, ‖w‖ ≤ R → ‖w'‖ ≤ R → ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  obtain ⟨K, hK⟩ := (hf.locallyLipschitzOn).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Θ × ℝ × E) R)
  refine ⟨K + 1, by positivity, fun w w' hw hw' => ?_⟩
  have h1 := hK.dist_le_mul w (by simpa using hw) w' (by simpa using hw')
  rw [dist_eq_norm, dist_eq_norm] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- **Continuous dependence, backwards in time.** Let `E` be a proper real normed space, `Θ` a
proper normed group and `f : Θ × ℝ × E → E` a locally Lipschitz map. Let `Y` solve
`Y'(s) = f(θ₀, s, Y(s))` on `[s₀, s₁]`, and along a filter let `y_k` eventually solve
`y_k'(s) = f(θ_k(s), s, y_k(s))` on `[s₀, s₁]`, where `θ_k → θ₀` uniformly on `[s₀, s₁]`. If
`y_k(s₁) → Y(s₁)`, then `y_k(s₀) → Y(s₀)`. No bound on the `y_k` is assumed. -/
theorem tendsto_of_ode_backward {f : Θ × ℝ × E → E} (hf : LocallyLipschitz f) {ℓ : Filter ι}
    {θ₀ : Θ} {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {Y : ℝ → E}
    (hY : ∀ s ∈ Icc s₀ s₁, HasDerivAt Y (f (θ₀, s, Y s)) s) {y : ι → ℝ → E} {θ : ι → ℝ → Θ}
    (hy : ∀ᶠ k in ℓ, ∀ s ∈ Icc s₀ s₁, HasDerivAt (y k) (f (θ k s, s, y k s)) s)
    (hθ : ∀ η : ℝ, 0 < η → ∀ᶠ k in ℓ, ∀ s ∈ Icc s₀ s₁, ‖θ k s - θ₀‖ ≤ η)
    (h1 : Tendsto (fun k => y k s₁) ℓ (𝓝 (Y s₁))) :
    Tendsto (fun k => y k s₀) ℓ (𝓝 (Y s₀)) := by
  have hYc : ContinuousOn Y (Icc s₀ s₁) := fun s hs => (hY s hs).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hYc
  set R := ‖θ₀‖ + |s₀| + |s₁| + |B| + 2 with hR
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_bound hf R
  set T := s₁ - s₀ with hT
  have hT0 : 0 ≤ T := by rw [hT]; linarith
  -- the Gronwall constant
  set Gc := Real.exp (L * T) + (Real.exp (L * T) - 1) with hGc
  have hexp : 1 ≤ Real.exp (L * T) := Real.one_le_exp (by positivity)
  have hGc0 : 0 < Gc := by rw [hGc]; linarith
  rw [Metric.tendsto_nhds]
  intro r hr
  set η := min r 1 / (2 * Gc) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    have : min r 1 ≤ 1 := min_le_right _ _
    have : 1 ≤ Gc := by rw [hGc]; linarith
    linarith
  filter_upwards [hy, hθ η hη0, (Metric.tendsto_nhds.1 h1) η hη0] with k hyk hθk h1k
  -- the difference in reversed time
  set g : ℝ → E := fun x => y k (s₁ - x) - Y (s₁ - x) with hg
  have hmem : ∀ x ∈ Icc (0:ℝ) T, s₁ - x ∈ Icc s₀ s₁ := fun x hx =>
    ⟨by have := hx.2; rw [hT] at this; linarith, by linarith [hx.1]⟩
  have hgd : ∀ x ∈ Icc (0:ℝ) T, HasDerivAt g
      (-(f (θ k (s₁ - x), s₁ - x, y k (s₁ - x)) - f (θ₀, s₁ - x, Y (s₁ - x)))) x := by
    intro x hx
    have hsub : HasDerivAt (fun x => s₁ - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub s₁
    have h2 := (hyk _ (hmem x hx)).scomp x hsub
    have h3 := (hY _ (hmem x hx)).scomp x hsub
    refine (h2.sub h3).congr_deriv ?_
    simp [sub_eq_add_neg, add_comm]
  have hgc : ContinuousOn g (Icc 0 T) := fun x hx => (hgd x hx).continuousAt.continuousWithinAt
  have hg0 : ‖g 0‖ ≤ η := by
    simp only [hg, sub_zero]; rw [← dist_eq_norm]; exact h1k.le
  -- derivative bound while the difference is at most one
  have hbd : ∀ x ∈ Icc (0:ℝ) T, ‖g x‖ ≤ 1 →
      ‖-(f (θ k (s₁ - x), s₁ - x, y k (s₁ - x)) - f (θ₀, s₁ - x, Y (s₁ - x)))‖
        ≤ L * ‖g x‖ + L * η := by
    intro x hx hgx
    have hm := hmem x hx
    have hYb : ‖Y (s₁ - x)‖ ≤ |B| := (hB _ hm).trans (le_abs_self B)
    have hsb : |s₁ - x| ≤ |s₀| + |s₁| := by
      rw [abs_le]; constructor
      · have := neg_abs_le s₀; have := abs_nonneg s₁; linarith [hm.1]
      · have := le_abs_self s₁; have := abs_nonneg s₀; linarith [hm.2]
    have hyb : ‖y k (s₁ - x)‖ ≤ |B| + 1 := by
      have : y k (s₁ - x) = g x + Y (s₁ - x) := by simp [hg]
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have hθb : ‖θ k (s₁ - x)‖ ≤ ‖θ₀‖ + 1 := by
      have : θ k (s₁ - x) = (θ k (s₁ - x) - θ₀) + θ₀ := by simp
      rw [this]
      exact (norm_add_le _ _).trans (by linarith [hθk _ hm])
    have n1 := abs_nonneg s₀; have n2 := abs_nonneg s₁; have n3 := abs_nonneg B
    have n4 := norm_nonneg θ₀
    have w1 : ‖(θ k (s₁ - x), s₁ - x, y k (s₁ - x))‖ ≤ R := by
      rw [Prod.norm_mk, Prod.norm_mk, Real.norm_eq_abs, hR]
      refine max_le (by linarith) (max_le (by linarith) (by linarith))
    have w2 : ‖(θ₀, s₁ - x, Y (s₁ - x))‖ ≤ R := by
      rw [Prod.norm_mk, Prod.norm_mk, Real.norm_eq_abs, hR]
      refine max_le (by linarith) (max_le (by linarith) (by linarith))
    rw [norm_neg]
    refine (hL _ _ w1 w2).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hL0.le
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self, Prod.norm_mk, Prod.norm_mk, norm_zero]
    refine max_le ?_ (max_le (by positivity) ?_)
    · linarith [hθk _ hm, norm_nonneg (g x)]
    · simp only [hg]; linarith
  -- the Gronwall estimate up to a time before which the difference is at most one
  have hgr : ∀ t ∈ Icc (0:ℝ) T, (∀ x ∈ Ico (0:ℝ) t, ‖g x‖ ≤ 1) → ‖g t‖ ≤ η * Gc := by
    intro t ht hall
    have hsubt : ∀ x ∈ Icc (0:ℝ) t, x ∈ Icc (0:ℝ) T := fun x hx => ⟨hx.1, hx.2.trans ht.2⟩
    have h2 := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (δ := η) (K := L) (ε := L * η)
      (a := 0) (b := t) (hgc.mono fun x hx => hsubt x hx)
      (fun x hx => (hgd x (hsubt x ⟨hx.1, hx.2.le⟩)).hasDerivWithinAt) hg0
      (fun x hx => hbd x (hsubt x ⟨hx.1, hx.2.le⟩) (hall x hx)) t (right_mem_Icc.2 ht.1)
    refine h2.trans ?_
    rw [gronwallBound_of_K_ne_0 hL0.ne', sub_zero]
    have h3 : Real.exp (L * t) ≤ Real.exp (L * T) := by
      refine Real.exp_le_exp.2 ?_; have := ht.2; gcongr
    have h4 : L * η / L = η := by field_simp
    rw [h4, hGc]
    calc η * Real.exp (L * t) + η * (Real.exp (L * t) - 1)
        ≤ η * Real.exp (L * T) + η * (Real.exp (L * T) - 1) := by gcongr
      _ = _ := by ring
  have hηG : η * Gc < 1 := by
    have : η * Gc = min r 1 / 2 := by rw [hη]; field_simp
    rw [this]; have : min r 1 ≤ 1 := min_le_right _ _; linarith
  have hηr : η * Gc < r := by
    have : η * Gc = min r 1 / 2 := by rw [hη]; field_simp
    rw [this]; have : min r 1 ≤ r := min_le_left _ _; linarith
  -- the difference never reaches one
  have hone : ∀ x ∈ Icc (0:ℝ) T, ‖g x‖ < 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₀, hx₀, hgx₀⟩ := hcon
    have hcl : IsClosed (Icc (0:ℝ) T ∩ (fun x => ‖g x‖) ⁻¹' Ici 1) :=
      hgc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    obtain ⟨z, ⟨hzI, hz1⟩, hzmin⟩ := (isCompact_Icc.of_isClosed_subset hcl
      inter_subset_left).exists_isLeast ⟨x₀, hx₀, hgx₀⟩
    have h5 := hgr z hzI fun x hx => by
      by_contra hc
      push Not at hc
      exact absurd (hzmin ⟨⟨hx.1, hx.2.le.trans hzI.2⟩, hc.le⟩) (not_le.2 hx.2)
    have h6 : 1 ≤ ‖g z‖ := hz1
    linarith
  have hfin := hgr T (right_mem_Icc.2 hT0) fun x hx => (hone x ⟨hx.1, hx.2.le⟩).le
  have h7 : g T = y k s₀ - Y s₀ := by simp [hg, hT]
  rw [h7] at hfin
  rw [dist_eq_norm]
  exact hfin.trans_lt hηr

/-- **Limits of solutions along an ultrafilter.** Let `E` be a proper real normed space, `Θ` a
proper normed group and `f : Θ × ℝ × E → E` a locally Lipschitz map. Along an ultrafilter, let `y_k`
eventually solve `y_k'(s) = f(θ_k(s), s, y_k(s))` for `s > a` with `‖y_k(s)‖ ≤ M`, where `θ_k → θ₀`
uniformly on `(a, s₁]` for every `s₁`. Then `y_k(s)` converges for every `s > a` to a limit `Y(s)`,
and `Y'(s) = f(θ₀, s, Y(s))` for every `s > a`. -/
theorem exists_limit_of_ode {f : Θ × ℝ × E → E} (hf : LocallyLipschitz f) (U : Ultrafilter ι)
    {θ₀ : Θ} {a M : ℝ} {y : ι → ℝ → E} {θ : ι → ℝ → Θ}
    (hy : ∀ᶠ k in U, ∀ s, a < s → HasDerivAt (y k) (f (θ k s, s, y k s)) s)
    (hb : ∀ᶠ k in U, ∀ s, a < s → ‖y k s‖ ≤ M)
    (hθ : ∀ s₁ η : ℝ, 0 < η → ∀ᶠ k in U, ∀ s ∈ Ioc a s₁, ‖θ k s - θ₀‖ ≤ η) :
    ∃ Y : ℝ → E, (∀ s, a < s → Tendsto (fun k => y k s) U (𝓝 (Y s))) ∧
      ∀ s, a < s → HasDerivAt Y (f (θ₀, s, Y s)) s := by
  have hlim : ∀ s, a < s → ∃ z : E, Tendsto (fun k => y k s) U (𝓝 z) := by
    intro s hs
    have h1 := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_closedBall (0 : E) M)
      (U.map fun k => y k s) (by
        rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
        filter_upwards [hb] with k hk
        simpa using hk s hs)
    obtain ⟨z, -, hz⟩ := h1
    exact ⟨z, hz⟩
  classical
  choose! Y hY using hlim
  refine ⟨Y, hY, fun s hs => ?_⟩
  set r := (s - a) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hsr : a < s - r := by rw [hr]; linarith
  set R := ‖θ₀‖ + 1 + (|s| + r) + |M| with hR
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_bound hf R
  set B := ‖f 0‖ + L * R with hB
  have hR0 : 0 ≤ R := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hfB : ∀ w : Θ × ℝ × E, ‖w‖ ≤ R → ‖f w‖ ≤ B := by
    intro w hw
    have h1 := hL w 0 hw (by simpa using hR0)
    have h2 : f w = (f w - f 0) + f 0 := by simp
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [sub_zero] at h1
    have : L * ‖w‖ ≤ L * R := by gcongr
    linarith
  -- the quadratic estimate for the limit
  have key : ∀ x, |x - s| ≤ r → ‖Y x - Y s - (x - s) • f (θ₀, s, Y s)‖
      ≤ L * (3 + B) * |x - s| * |x - s| := by
    intro x hx
    rcases eq_or_ne x s with rfl | hxs
    · simp
    have hxs0 : 0 < |x - s| := abs_pos.2 (sub_ne_zero.2 hxs)
    have hxa : a < x := by have := (abs_le.1 hx).1; linarith
    set η := min 1 |x - s| with hη
    have hη0 : 0 < η := lt_min one_pos hxs0
    have ht : Tendsto (fun k => y k x - y k s - (x - s) • f (θ₀, s, y k s)) U
        (𝓝 (Y x - Y s - (x - s) • f (θ₀, s, Y s))) := by
      refine ((hY x hxa).sub (hY s hs)).sub (Tendsto.const_smul ?_ _)
      have h3 : Tendsto (fun k => (θ₀, s, y k s)) U (𝓝 (θ₀, s, Y s)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hY s hs))
      exact (hf.continuous.tendsto _).comp h3
    refine le_of_tendsto ht.norm ?_
    filter_upwards [hy, hb, hθ (s + r) η hη0] with k hyk hbk hθk
    -- points of the interval
    have hI : ∀ z ∈ uIcc s x, a < z ∧ z ≤ s + r ∧ |z - s| ≤ |x - s| := by
      intro z hz
      have h4 : |z - s| ≤ |x - s| := by
        rcases le_total s x with h | h
        · rw [uIcc_of_le h] at hz
          rw [abs_of_nonneg (by linarith [hz.1]), abs_of_nonneg (by linarith)]; linarith [hz.2]
        · rw [uIcc_of_ge h] at hz
          rw [abs_of_nonpos (by linarith [hz.2]), abs_of_nonpos (by linarith)]; linarith [hz.1]
      have h5 := abs_le.1 (h4.trans hx)
      exact ⟨by linarith [h5.1], by linarith [h5.2], h4⟩
    have hw : ∀ z ∈ uIcc s x, ‖(θ k z, z, y k z)‖ ≤ R := by
      intro z hz
      obtain ⟨h1, h2, h3⟩ := hI z hz
      have h4 : ‖θ k z‖ ≤ ‖θ₀‖ + 1 := by
        have : θ k z = (θ k z - θ₀) + θ₀ := by simp
        rw [this]
        have h5 := hθk z ⟨h1, h2⟩
        have h6 : η ≤ 1 := min_le_left _ _
        exact (norm_add_le _ _).trans (by linarith)
      have h7 : |z| ≤ |s| + r := by
        have : z = s + (z - s) := by ring
        rw [this]; exact (abs_add_le _ _).trans (by linarith)
      have h8 := (hbk z h1).trans (le_abs_self M)
      have n1 := norm_nonneg θ₀; have n2 := abs_nonneg s; have n3 := abs_nonneg M
      rw [Prod.norm_mk, Prod.norm_mk, Real.norm_eq_abs, hR]
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    have hw0 : ‖(θ₀, s, y k s)‖ ≤ R := by
      have h8 := (hbk s hs).trans (le_abs_self M)
      have n1 := norm_nonneg θ₀; have n2 := abs_nonneg s; have n3 := abs_nonneg M
      rw [Prod.norm_mk, Prod.norm_mk, Real.norm_eq_abs, hR]
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    -- the solution is Lipschitz on the interval
    have hlip : ∀ z ∈ uIcc s x, ‖y k z - y k s‖ ≤ B * |z - s| := by
      intro z hz
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := y k)
        (f' := fun z => f (θ k z, z, y k z)) (C := B) (s := uIcc s x)
        (fun z hz => (hyk z (hI z hz).1).hasDerivWithinAt) (fun z hz => hfB _ (hw z hz))
        (convex_uIcc s x) left_mem_uIcc hz
      rwa [Real.norm_eq_abs] at h1
    have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => y k z - (z - s) • f (θ₀, s, y k s))
      (f' := fun z => f (θ k z, z, y k z) - f (θ₀, s, y k s)) (C := L * (3 + B) * |x - s|)
      (s := uIcc s x) (fun z hz => ?_) (fun z hz => ?_) (convex_uIcc s x) left_mem_uIcc
      right_mem_uIcc
    · have e : (fun z => y k z - (z - s) • f (θ₀, s, y k s)) x
          - (fun z => y k z - (z - s) • f (θ₀, s, y k s)) s
          = y k x - y k s - (x - s) • f (θ₀, s, y k s) := by
        simp only [sub_self, zero_smul, sub_zero]; abel
      rw [e, Real.norm_eq_abs] at h2
      exact h2
    · have h3 : HasDerivAt (fun z : ℝ => (z - s) • f (θ₀, s, y k s)) ((1:ℝ) • f (θ₀, s, y k s)) z :=
        ((hasDerivAt_id z).sub_const s).smul_const _
      rw [one_smul] at h3
      exact ((hyk z (hI z hz).1).fun_sub h3).hasDerivWithinAt
    · refine (hL _ _ (hw z hz) hw0).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hL0.le
      obtain ⟨h1, h2, h3⟩ := hI z hz
      have h4 := (hθk z ⟨h1, h2⟩).trans (min_le_right 1 |x - s|)
      have h5 := (hlip z hz).trans (mul_le_mul_of_nonneg_left h3 hB0)
      have h6 : |x - s| ≤ (3 + B) * |x - s| := by nlinarith
      have h7 : B * |x - s| ≤ (3 + B) * |x - s| := by nlinarith
      rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_mk, Prod.norm_mk, Real.norm_eq_abs]
      exact max_le (h4.trans h6) (max_le (h3.trans h6) (h5.trans h7))
  -- the derivative
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc' : 0 < min r (c / (L * (3 + B))) := lt_min hr0 (by positivity)
  filter_upwards [Metric.ball_mem_nhds s hc'] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have h1 := key x (hx.le.trans (min_le_left _ _))
  have h2 := hx.le.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  rw [Real.norm_eq_abs]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  linarith

end Generic

end

end MathlibExt.Probability.TracyWidom
