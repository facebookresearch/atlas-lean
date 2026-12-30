/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.DiskContinuation
import MathlibExt.NumberTheory.RobinCriterion.RealAxis

/-!
# Continuation at a real boundary of convergence

Let `0 < c ≤ 1` and suppose `errorTransform` is analytic on `Re s > c`. The regularized zeta
function is nonzero at `c`. Two primitives and the real residue limit at one give an analytic
continuation of `tailMellin cutError` near `c` agreeing with it to the right.
-/

namespace MetaMathlibExt.Robin

private noncomputable def psiQuotient (s : ℂ) : ℂ :=
  (-logDeriv riemannZeta₁ s - psiCorrection s) / s

private theorem analytic_psiQuotient {s : ℂ} (hs : 0 < s.re) (hn : riemannZeta₁ s ≠ 0) :
    AnalyticAt ℂ psiQuotient s := by
  have hz := differentiable_riemannZeta₁.analyticAt s
  exact ((hz.deriv.div hz hn).neg.sub (analytic_psiCorrection s)).div analyticAt_id
    (by rintro rfl; simp at hs)

variable {c : ℝ}

private theorem continue_weighted (hc : 0 < c) (hc' : c ≤ 1)
    (h : AnalyticOnNhd ℂ errorTransform {s | c < s.re}) :
    ∃ (r : ℝ) (F : ℂ → ℂ), 0 < r ∧ AnalyticOnNhd ℂ F (Metric.ball (c : ℂ) r) ∧
      Set.EqOn F errorTransform (Metric.ball (c : ℂ) r ∩ {s | c < s.re}) := by
  have hn : riemannZeta₁ c ≠ 0 := by
    rcases hc'.eq_or_lt with rfl | hlt
    · simp
    have hh := zeta_ne_zero_real hc hlt
    rw [riemannZeta_eq_inv_sub_mul (by exact_mod_cast hlt.ne)] at hh
    exact (mul_ne_zero_iff.mp hh).2
  let g := fun z => psiQuotient z - deriv psiQuotient z
  have hg (s : ℂ) (hs : 0 < s.re) (hz : riemannZeta₁ s ≠ 0) : AnalyticAt ℂ g s :=
    (analytic_psiQuotient hs hz).sub (analytic_psiQuotient hs hz).deriv
  have hg' : AnalyticOnNhd ℂ g {s | c < s.re} :=
    fun s hs => hg s (hc.trans hs) (nonzero_of_analytic h hs)
  have he : Set.EqOn g (deriv (deriv errorTransform)) {s | c < s.re} := by
    have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    refine hg'.eqOn_of_preconnected_of_eventuallyEq h.deriv.deriv
      (convex_halfSpace_re_gt c).isPreconnected
      (show c < (2 : ℂ).re by norm_num; linarith) ?_
    filter_upwards [ho.mem_nhds (show 1 < (2 : ℂ).re by norm_num)] with z hz
    have heq : psiQuotient =ᶠ[nhds z] tailMellin cutPsi := by
      filter_upwards [ho.mem_nhds hz] with w hw
      have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
      rw [psiQuotient, cutPsi_formula hw, add_sub_cancel_right, mul_div_cancel_left₀ _ hw0]
    unfold g
    rw [heq.eq_of_nhds, heq.deriv_eq, errorTransform_second hz]
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hg c hc hn).eventually_analyticAt
  obtain ⟨G, hG, hG'⟩ := continue_primitive (w := c) (r := r) h.deriv (g := g)
    (fun _ hz => hb hz) (he.mono Set.inter_subset_right)
  obtain ⟨F, hF, hF'⟩ := continue_primitive h hG hG'
  exact ⟨r, F, hr, hF, hF'⟩

private theorem divide_at_one {G : ℂ → ℂ} (hg : AnalyticAt ℂ G 1)
    (he : ∀ᶠ z in nhds (1 : ℂ), 1 < z.re → G z = (z - 1) * tailMellin cutError z) :
    G 1 = 0 := by
  have ht : Filter.Tendsto Complex.ofReal (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
  refine tendsto_nhds_unique_of_eventuallyEq (hg.continuousAt.tendsto.comp ht) cutError_limit ?_
  filter_upwards [ht.eventually he, self_mem_nhdsWithin] with x hx hx' using hx hx'

/-- Let `0 < c ≤ 1`. If `errorTransform` is analytic for `Re s > c`, there exists a function
analytic at `c` agreeing with `tailMellin cutError` for `Re s > c` in a neighborhood of `c`.
-/
public theorem continue_cutError (hc : 0 < c) (hc' : c ≤ 1)
    (h : AnalyticOnNhd ℂ errorTransform {s | c < s.re}) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U c ∧
      ∀ᶠ z in nhds (c : ℂ), c < z.re → U z = tailMellin cutError z := by
  obtain ⟨r, F, hr, hF, hF'⟩ := continue_weighted hc hc' h
  let G := fun s => F s + primeError 2 * (2 : ℂ) ^ (1 - s)
  have hg : AnalyticAt ℂ G c :=
    (hF _ (Metric.mem_ball_self hr)).add (differentiable_endpoint.analyticAt _)
  have he : ∀ᶠ z in nhds (c : ℂ), c < z.re → G z = (z - 1) * tailMellin cutError z := by
    filter_upwards [Metric.ball_mem_nhds (c : ℂ) hr] with z hz hz'
    unfold G
    rw [hF' ⟨hz, hz'⟩, errorTransform, sub_add_cancel]
  rcases hc'.eq_or_lt with rfl | hlt
  · rw [Complex.ofReal_one] at he hg ⊢
    have h0 := divide_at_one hg he
    refine ⟨dslope G 1, hg.dslope _, ?_⟩
    filter_upwards [he] with z hz hz'
    have hn : z ≠ 1 := by rintro rfl; simp at hz'
    rw [dslope_of_ne _ hn, slope_def_field, h0, sub_zero, hz hz',
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]
  · have hn : (c : ℂ) ≠ 1 := by exact_mod_cast hlt.ne
    refine ⟨fun z => G z / (z - 1),
      hg.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hn), ?_⟩
    filter_upwards [he, compl_singleton_mem_nhds hn] with z hz hz' hz''
    rw [hz hz'', mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz')]

end MetaMathlibExt.Robin
