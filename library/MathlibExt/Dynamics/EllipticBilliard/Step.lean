/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EllipticBilliard.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The lifted half-step of an elliptic billiard

For fixed initial phase, write the tangent equation as
`r cos d + s sin d = 1` with `r > 1`. The positive root of the quadratic in
`tan (d / 2)` defines a differentiable step in the interval `(0, π)`.
The slope signs give uniqueness at each end. Continuity and forward motion
then imply strict monotonicity of the terminal phase.
-/

open Real

namespace MathlibExt.Dynamics.EllipticBilliard

private noncomputable def halfTan (r s : ℝ) : ℝ :=
  (s + √(s ^ 2 + (r ^ 2 - 1))) / (r + 1)

private lemma radicand_pos {r : ℝ} (hr : 1 < r) (s : ℝ) :
    0 < s ^ 2 + (r ^ 2 - 1) := by
  nlinarith [sq_nonneg s, sq_nonneg (r - 1)]

private lemma halfTan_pos {r : ℝ} (hr : 1 < r) (s : ℝ) : 0 < halfTan r s := by
  have hs : -s < √(s ^ 2 + (r ^ 2 - 1)) :=
    lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg (r - 1)])
  exact div_pos (by linarith) (by linarith)

private lemma halfTan_quadratic {r : ℝ} (hr : 1 < r) (s : ℝ) :
    (r + 1) * halfTan r s ^ 2 - 2 * s * halfTan r s = r - 1 := by
  have h0 : r + 1 ≠ 0 := by linarith
  have he : halfTan r s * (r + 1) - s = √(s ^ 2 + (r ^ 2 - 1)) := by
    rw [halfTan, div_mul_cancel₀ _ h0, add_sub_cancel_left]
  have hs : (halfTan r s * (r + 1) - s) ^ 2 = s ^ 2 + (r ^ 2 - 1) := by
    rw [he, sq_sqrt (radicand_pos hr s).le]
  apply mul_left_cancel₀ h0
  linear_combination hs

private lemma angle_equation {r s w : ℝ} (hw : (r + 1) * w ^ 2 - 2 * s * w = r - 1) :
    r * cos (2 * arctan w) + s * sin (2 * arctan w) = 1 := by
  have hs : sin (arctan w) = w * cos (arctan w) := by
    rw [sin_arctan, cos_arctan, mul_one_div]
  have he := sin_sq_add_cos_sq (arctan w)
  rw [hs] at he
  rw [two_mul, cos_add, sin_add, hs]
  linear_combination he - cos (arctan w) ^ 2 * hw

private lemma halfTan_diff {r s : ℝ → ℝ} (hr : ∀ t, 1 < r t)
    (dr : Differentiable ℝ r) (ds : Differentiable ℝ s) :
    Differentiable ℝ (fun t => halfTan (r t) (s t)) := by
  have h : Differentiable ℝ (fun t => √(s t ^ 2 + (r t ^ 2 - 1))) :=
    ((ds.pow 2).add ((dr.pow 2).sub_const 1)).sqrt fun t => (radicand_pos (hr t) (s t)).ne'
  exact (ds.add h).div (dr.add_const 1) fun t => by
    change r t + 1 ≠ 0
    linarith [hr t]

variable {p q t u v : ℝ}

private lemma link_not_later (hp : 1 < p) (hq : 1 < q)
    (hu : Link p q t u) (hv : Link p q t v) (hlt : u < v) : False := by
  have hs : 0 < sin (v - u) :=
    sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith only [hu.1, hv.2.1])
  have he := pairing_add_right p q t u (v - u)
  rw [show u + (v - u) = v by ring, hv.2.2, hu.2.2, one_mul] at he
  linarith only [he, cos_le_one (v - u), mul_neg_of_neg_of_pos (hu.slope_neg hp hq) hs]

private lemma link_unique (hp : 1 < p) (hq : 1 < q)
    (hu : Link p q t u) (hv : Link p q t v) : u = v :=
  le_antisymm (le_of_not_gt (link_not_later hp hq hv hu))
    (le_of_not_gt (link_not_later hp hq hu hv))

private lemma link_mono (hp : 1 < p) (hq : 1 < q) {F : ℝ → ℝ} (hc : Continuous F)
    (hF : ∀ a, Link p q a (F a)) : StrictMono F := by
  intro a b hab
  by_contra! hle
  have hb : b ≤ F a := (hF b).1.le.trans hle
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hb hc.continuousOn
    (show F a ∈ Set.Icc (F b) (F (F a)) from ⟨hle, (hF (F a)).1.le⟩)
  have h := hF z
  rw [he] at h
  have hs : 0 < sin (z - a) :=
    sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hab.trans_le hz.1))
      (by linarith only [h.1, (hF a).2.1])
  have heq := pairing_sub_left p q z (F a) (z - a)
  rw [sub_sub_cancel, (hF a).2.2, h.2.2, one_mul] at heq
  linarith only [heq, cos_le_one (z - a), mul_pos (h.slope_pos hp hq) hs]

/-- For both axis ratios above one, the forward link is the graph of a differentiable,
strictly increasing map of the real line that commutes with translation by `π`. -/
public theorem exists_step (hp : 1 < p) (hq : 1 < q) :
    ∃ F : ℝ → ℝ, Differentiable ℝ F ∧ StrictMono F ∧ (∀ t, F (t + π) = F t + π) ∧
      (∀ t u, Link p q t u ↔ u = F t) := by
  let r := fun t => pairing p q t t
  let s := fun t => slope p q t t
  have hr : ∀ t, 1 < r t := pairing_self_gt_one hp hq
  let F := fun t => t + 2 * arctan (halfTan (r t) (s t))
  have hF : ∀ t, Link p q t (F t) := by
    intro t
    refine ⟨lt_add_of_pos_right _ (mul_pos two_pos (arctan_pos.mpr (halfTan_pos (hr t) _))),
      ?_, ?_⟩
    · unfold F
      linarith only [arctan_lt_pi_div_two (halfTan (r t) (s t))]
    · unfold F
      rw [pairing_add_right]
      exact angle_equation (halfTan_quadratic (hr t) (s t))
  have dr : Differentiable ℝ r := by
    unfold r pairing
    fun_prop
  have ds : Differentiable ℝ s := by
    unfold s slope
    fun_prop
  have df : Differentiable ℝ F :=
    differentiable_id.add ((differentiable_const (2 : ℝ)).mul (halfTan_diff hr dr ds).arctan)
  refine ⟨F, df, link_mono hp hq df.continuous hF, ?_, ?_⟩
  · intro t
    apply link_unique hp hq (hF (t + π))
    refine ⟨by linarith only [(hF t).1], by linarith only [(hF t).2.1], ?_⟩
    rw [← (hF t).2.2]
    unfold pairing
    rw [cos_add_pi, cos_add_pi, sin_add_pi, sin_add_pi]
    ring
  · exact fun t u => ⟨fun h => link_unique hp hq h (hF t), fun h => h.symm ▸ hF t⟩

end MathlibExt.Dynamics.EllipticBilliard
