/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.Degree29Reduction

/-!
# Ramanujan’s sum from the period ratio and its derivatives

At the complementary degree-29 point, the two argument derivatives and their second derivatives
determine the multiplier and its derivative. These give the coefficients in the series for `1/π`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103
open Set Filter Legendre14 MathlibExt.Analysis.Ramanujan Selector
open scoped Topology
noncomputable section

private theorem period_differentiable {x : ℝ} (h : x ∈ Ioo 0 1) : DifferentiableAt ℝ F x :=
  (F_hasDerivAt (abs_lt_one_of_mem h)).differentiableAt

private theorem quadratic_jets {A B : ℝ → ℝ} {u : ℝ}
    (hA : AnalyticAt ℝ A u) (hB : AnalyticAt ℝ B u)
    (aI : A u ∈ Ioo 0 1) (bI : B u ∈ Ioo 0 1)
    (hperiod : (fun t => ratio (B t)) =ᶠ[𝓝 u] (fun t => ratio (A t) / 29)) :
    (fun t => (F (A t) / F (B t))^2 * (29 * deriv B t * (A t * (1-A t)))) =ᶠ[𝓝 u]
      (fun t => deriv A t * (B t * (1-B t))) := by
  have haI := hA.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds aI)
  have hbI := hB.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds bI)
  filter_upwards [hA.eventually_analyticAt,hB.eventually_analyticAt,haI,hbI,
    eventually_eventually_nhds.mpr hperiod] with t ha hb haI hbI hloc
  have hm := multiplier_square_of_period_relation haI hbI ha.differentiableAt.hasDerivAt
    hb.differentiableAt.hasDerivAt hloc
  have hn : F (B t) ≠ 0 := by linarith [one_le_period hbI]
  rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hn)]
  linear_combination hm

private theorem prod_one_sub_hasDerivAt {f : ℝ → ℝ} {p u : ℝ} (h : HasDerivAt f p u) :
    HasDerivAt (fun t => f t*(1-f t)) (p*(1-2*f u)) u := by
  convert h.mul (h.const_sub 1) using 1
  ring

/- If the analytic periods satisfy the degree-29 relation and their arguments have the specified
values and first two derivatives at the complementary point, the scaled 1103 series sums to `1/π`.
-/
theorem hasSum_ramanujan1103_of_period_jets {A B : ℝ → ℝ} {u : ℝ}
    (hA : AnalyticAt ℝ A u) (hB : AnalyticAt ℝ B u)
    (a : A u = alpha) (b : B u = beta) (hcm : ratio alpha = Real.sqrt 29)
    (da : HasDerivAt A (1 / 9801) u) (db : HasDerivAt B (1 / 9801) u)
    (dda : HasDerivAt (deriv A) (-176059520 / 96059601 + 67432 / 94743 * Real.sqrt 29) u)
    (ddb : HasDerivAt (deriv B) (-176059520 / 96059601 - 67432 / 94743 * Real.sqrt 29) u)
    (hperiod : (fun t => ratio (B t)) =ᶠ[𝓝 u] (fun t => ratio (A t) / 29)) :
    HasSum (fun n : ℕ => (2*Real.sqrt 2/9801) * ramanujan1103Term n) Real.pi⁻¹ := by
  let M := fun t => F (A t) / F (B t)
  have ha := alpha_in_interval
  have aI : A u ∈ Ioo 0 1 := a ▸ ⟨ha.1, ha.2.trans (by norm_num)⟩
  have bI : B u ∈ Ioo 0 1 := b ▸ (show beta ∈ Ioo (0:ℝ) 1 from
    ⟨by unfold beta; linarith [ha.2], by unfold beta; linarith [ha.1]⟩)
  have hFb : F (B u) ≠ 0 := by linarith [one_le_period bI]
  have g : DifferentiableAt ℝ M u := ((period_differentiable aI).comp u hA.differentiableAt).div
    ((period_differentiable bI).comp u hB.differentiableAt) hFb
  have m : M u = 1/Real.sqrt 29 := by
    change F (A u) / F (B u) = _
    rw [a,b, ← hcm]; simp [ratio,beta]
  have hl := ((g.hasDerivAt.pow 2).mul ((ddb.const_mul 29).mul (prod_one_sub_hasDerivAt da)))
  have hr := dda.mul (prod_one_sub_hasDerivAt db)
  have he := (hl.congr_of_eventuallyEq (quadratic_jets hA hB aI bI hperiod).symm).unique hr
  dsimp only [Pi.mul_apply, Pi.pow_apply] at he
  rw [da.deriv,db.deriv,m,a,b] at he
  let s := Real.sqrt 29
  have hs0 : s ≠ 0 := by dsimp [s]; positivity
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 29 by norm_num)
  have hm' : deriv M u = -8824/29 := by
    dsimp [alpha,beta] at he
    field_simp at he
    ring_nf at he
    have hc : (Real.sqrt 29)^3 = 29*Real.sqrt 29 := by rw [pow_succ,hs]
    have hd : (Real.sqrt 29)^4 = 29^2 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,hs]
    have h5 : (Real.sqrt 29)^5 = 29^2*Real.sqrt 29 := by rw [pow_succ,hd]
    norm_num [hs,hc,hd,h5] at he
    apply (mul_left_cancel₀ (show Real.sqrt 29 ≠ 0 by positivity))
    linarith only [he]
  refine hasSum_ramanujan1103_of_degree29 a b m da db (hm' ▸ g.hasDerivAt) ?_
  have hnear := hB.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds bI)
  filter_upwards [hnear] with t ht
  have hne : F (B t) ≠ 0 := by linarith [one_le_period ht]
  have hid : F = quarterF := F_eq_ordinaryHypergeometric
  change quarterF (A t) = M t * quarterF (B t)
  rw [← hid]; dsimp [M]; field_simp

end
end Ramanujan1103

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
