/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauFactors
public import MathlibExt.Analysis.Complex.RectilinearCycle

/-!
# A weighted argument principle for rectangles

Factor out the interior zeros. A divided difference absorbs the regular part of the weight
at each zero, leaving only constant multiples of the simple Cauchy kernels.
-/

open Complex MeasureTheory Set RectilinearRectangle

namespace MetaMathlibExt

private lemma integrate_poles_on_segment {a b : ℝ} {p : ℝ → ℂ} (hp : Continuous p)
    {S : Finset ℂ} {c F G : ℂ → ℂ} (hG : ∀ t ∈ uIcc a b, ContinuousAt G (p t))
    (hn : ∀ t ∈ uIcc a b, p t ∉ S)
    (h : ∀ t ∈ uIcc a b, F (p t) = G (p t) + ∑ w ∈ S, c w * (p t - w)⁻¹) :
    (∫ t in a..b, F (p t)) = (∫ t in a..b, G (p t)) +
      ∑ w ∈ S, c w * ∫ t in a..b, (p t - w)⁻¹ := by
  have h₁ : ContinuousOn (fun t ↦ G (p t)) (uIcc a b) := fun t ht ↦
    ((hG t ht).comp hp.continuousAt).continuousWithinAt
  have h₂ (w : ℂ) (hw : w ∈ S) : ContinuousOn (fun t ↦ c w * (p t - w)⁻¹) (uIcc a b) :=
    continuousOn_const.mul ((hp.continuousOn.sub continuousOn_const).inv₀ fun t ht ↦
      sub_ne_zero.mpr (show p t ≠ w from fun e ↦ hn t ht (e ▸ hw)))
  rw [intervalIntegral.integral_congr (g := fun t ↦ G (p t) + ∑ w ∈ S, c w * (p t - w)⁻¹) h,
    intervalIntegral.integral_add h₁.intervalIntegrable
      (continuousOn_finsetSum S h₂).intervalIntegrable,
    intervalIntegral.integral_finsetSum (fun w hw ↦ (h₂ w hw).intervalIntegrable)]
  simp_rw [intervalIntegral.integral_const_mul]

private lemma boundary_poles {A B U V : ℝ}
    {S : Finset ℂ} {c F G : ℂ → ℂ}
    (hS : ∀ w ∈ S, A < w.re ∧ w.re < B ∧ U < w.im ∧ w.im < V)
    (hG : AnalyticOnNhd ℂ G (ofBounds A B U V).carrier)
    (h : ∀ z ∈ (ofBounds A B U V).carrier, z ∉ S → F z = G z + ∑ w ∈ S, c w * (z - w)⁻¹) :
    (ofBounds A B U V).boundaryIntegral F = (2 * Real.pi : ℂ) * I * ∑ w ∈ S, c w := by
  have side {a b : ℝ} (p : ℝ → ℂ) (hp : Continuous p)
      (hm : ∀ t ∈ uIcc a b, p t ∈ (ofBounds A B U V).carrier)
      (hn : ∀ t ∈ uIcc a b, p t ∉ S) :=
    integrate_poles_on_segment hp (fun t ht ↦ (hG _ (hm t ht)).continuousAt) hn
      (c := c) (F := F) (fun t ht ↦ h _ (hm t ht) (hn t ht))
  have hor (y : ℝ) (hy : y = U ∨ y = V) := side (a := A) (b := B)
    (fun t ↦ t + y * I) (by fun_prop) (by
      intro t ht
      simp only [carrier, Rectangle, mem_reProdIm, ofBounds_first_re, ofBounds_second_re,
        ofBounds_first_im, ofBounds_second_im]
      simpa using And.intro ht (show y ∈ uIcc U V from hy.elim
        (fun e ↦ e.symm ▸ left_mem_uIcc) (fun e ↦ e.symm ▸ right_mem_uIcc))) (by
      intro t _ hw
      have hi : U < y ∧ y < V := by simpa using (hS _ hw).2.2
      rcases hy with rfl | rfl <;> exact (lt_irrefl _) (by tauto))
  have ver (x : ℝ) (hx : x = A ∨ x = B) := side (a := U) (b := V)
    (fun t ↦ x + t * I) (by fun_prop) (by
      intro t ht
      simp only [carrier, Rectangle, mem_reProdIm, ofBounds_first_re, ofBounds_second_re,
        ofBounds_first_im, ofBounds_second_im]
      simpa using And.intro (show x ∈ uIcc A B from hx.elim
        (fun e ↦ e.symm ▸ left_mem_uIcc) (fun e ↦ e.symm ▸ right_mem_uIcc)) ht) (by
      intro t _ hw
      have hi : A < x ∧ x < B := by simpa using And.intro (hS _ hw).1 (hS _ hw).2.1
      rcases hx with rfl | rfl <;> exact (lt_irrefl _) (by tauto))
  have hzero := (ofBounds A B U V).boundaryIntegral_eq_zero hG.differentiableOn
  have hpole (w : ℂ) (hw : w ∈ S) := boundaryIntegral_ofBounds_inv_sub_eq_two_pi_mul_I
    (hS w hw).1 (hS w hw).2.1 (hS w hw).2.2.1 (hS w hw).2.2.2
  calc
    _ = (ofBounds A B U V).boundaryIntegral G +
        ∑ w ∈ S, c w * (ofBounds A B U V).boundaryIntegral (fun z ↦ (z - w)⁻¹) := by
      simp only [boundaryIntegral, ofBounds_first_re, ofBounds_second_re, ofBounds_first_im,
        ofBounds_second_im, smul_eq_mul]
      rw [hor U (.inl rfl), hor V (.inr rfl), ver B (.inr rfl), ver A (.inl rfl)]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_left_comm I]
      ring
    _ = _ := by
      rw [hzero, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w hw ↦ by rw [hpole w hw, mul_comm]

/-- Let `f` and `W` be analytic in a neighborhood of a closed rectangle with corners `A+iU`
and `B+iV`. Suppose `S` enumerates its zeros of `f`, all satisfying `A < re z < B` and
`U < im z < V`. The
counterclockwise boundary integral of `W f'/f` is `2πi` times the sum of the values of `W`
at these zeros, counted with multiplicity. -/
public theorem boundaryIntegral_mul_logDeriv {A B U V : ℝ}
    {S : Finset ℂ} {f W : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ofBounds A B U V).carrier)
    (hW : AnalyticOnNhd ℂ W (ofBounds A B U V).carrier)
    (hS : ∀ z, z ∈ S ↔ z ∈ (ofBounds A B U V).carrier ∧ f z = 0)
    (hint : ∀ w ∈ S, A < w.re ∧ w.re < B ∧ U < w.im ∧ w.im < V) :
    (ofBounds A B U V).boundaryIntegral (fun z ↦ W z * logDeriv f z) =
      (2 * Real.pi : ℂ) * I * ∑ w ∈ S, (analyticOrderNatAt f w : ℂ) * W w := by
  have hcorner : (ofBounds A B U V).first ∈ (ofBounds A B U V).carrier :=
    ⟨left_mem_uIcc, left_mem_uIcc⟩
  have hfin (w : ℂ) (hw : w ∈ S) : analyticOrderAt f w ≠ ⊤ := by
    intro h
    have he := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_carrier _).isPreconnected ((hS w).mp hw).1 (analyticOrderAt_eq_top.mp h) hcorner
    have hlt := (hint _ ((hS _).mpr ⟨hcorner, he⟩)).1
    simp at hlt
  obtain ⟨g, hg, hn, he, hl⟩ := exists_analytic_factor_of_finset hf S fun w hw ↦
    ⟨((hS w).mp hw).1, ((hS w).mp hw).2, hfin w hw⟩
  have hgn (z : ℂ) (hz : z ∈ (ofBounds A B U V).carrier) : g z ≠ 0 := by
    intro h
    exact hn z ((hS z).mpr ⟨hz, by rw [he z hz, h, mul_zero]⟩) h
  let m (w : ℂ) := (analyticOrderNatAt f w : ℂ)
  let G (z : ℂ) := W z * logDeriv g z + ∑ w ∈ S, m w * dslope W w z
  have hG : AnalyticOnNhd ℂ G (ofBounds A B U V).carrier := fun z hz ↦
    ((hW z hz).fun_mul ((hg z hz).deriv.fun_div (hg z hz) (hgn z hz))).fun_add
      (S.analyticAt_fun_sum (f := fun w z ↦ m w * dslope W w z) fun w _ ↦
        analyticAt_const.fun_mul ((hW z hz).dslope w))
  apply boundary_poles hint hG
  intro z hz hzs
  have hne : f z ≠ 0 := fun h ↦ hzs ((hS z).mpr ⟨hz, h⟩)
  unfold G
  rw [hl z hz hne, mul_add, Finset.mul_sum, add_comm, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  have hzw : z ≠ w := fun e ↦ hzs (e ▸ hw)
  rw [dslope_of_ne W hzw, slope_def_field]
  unfold m
  ring

end MetaMathlibExt
