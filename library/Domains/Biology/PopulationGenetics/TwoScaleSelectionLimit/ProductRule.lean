/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Derivatives

/-!
# Products of local generator tests

The second-order term uses the rate of the product of two increments. When extending
this rate to a product of observations, the third-order term has zero rate by the
absolute cube estimates.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- A continuous state observable bounded by one in absolute value for which the Bochner
integral of the absolute cubed increment under `μ` is little-o of elapsed time from the
right at each `s ≥ 0`. For a probability law this integral is an expectation. -/
public structure SmallCube (μ : Measure CPath) (F : State → ℝ) : Prop where
  /-- Continuity on states. -/
  cont : Continuous F
  /-- Unit bound. -/
  bound : ∀ x, |F x| ≤ 1
  /-- Vanishing cubic quotient. -/
  limit : ∀ s : ℝ, 0 ≤ s → Tendsto (fun t : ℝ =>
    (∫ p, |F (p t.toNNReal) - F (p s.toNNReal)| ^ 3 ∂μ) / (t - s)) (𝓝[>] s) (𝓝 0)

variable {μ : Measure CPath} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 (borel CPath)}
    {F G H B D V : State → ℝ}

private lemma cube_int (hf : Continuous F) (s t : ℝ) :
    Integrable (fun p : CPath => |F (p t.toNNReal) - F (p s.toNNReal)| ^ 3) μ := by
  exact pair_integrable (G := fun x y => |F y - F x| ^ 3)
    (by unfold Function.uncurry; fun_prop) _ _

/-- Under a probability law, products preserve the unit bound and negligible cubic quotient. -/
public lemma SmallCube.mul (hf : SmallCube μ F) (hg : SmallCube μ G) :
    SmallCube μ (fun x => F x * G x) := by
  have hc : Continuous (fun x => F x * G x) := hf.cont.mul hg.cont
  refine ⟨hc, fun x => ?_, fun s hs => ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf.bound x)).trans (hg.bound x)
  have hl := ((hf.limit s hs).add (hg.limit s hs)).const_mul 4
  simp only [add_zero, mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (integral_nonneg fun _ => by positivity) (sub_nonneg.mpr (le_of_lt ht))
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← add_div, ← mul_div_assoc, ← integral_add (cube_int hf.cont s t) (cube_int hg.cont s t),
    ← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono (cube_int hc s t)
    (((cube_int hf.cont s t).fun_add (cube_int hg.cont s t)).const_mul 4) ?_)
    (sub_nonneg.mpr (le_of_lt ht))
  intro p
  let x := p s.toNNReal
  let y := p t.toNNReal
  have h₁ : |(F y - F x) * G y| ≤ |F y - F x| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hg.bound _)
  have h₂ : |F x * (G y - G x)| ≤ |G y - G x| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf.bound _)
  have h₃ : |F y * G y - F x * G x| ≤ |F y - F x| + |G y - G x| := by
    rw [show F y * G y - F x * G x = (F y - F x) * G y + F x * (G y - G x) by ring]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  exact (pow_le_pow_left₀ (abs_nonneg _) h₃ 3).trans (by
    simpa only [show (2 : ℝ) ^ (3 - 1 : ℕ) = 4 by norm_num] using
      add_pow_le (abs_nonneg (F y - F x)) (abs_nonneg (G y - G x)) 3)

private lemma triple_abs (a b c : ℝ) : |a * b * c| ≤ |a| ^ 3 + |b| ^ 3 + |c| ^ 3 := by
  let r := max (max |a| |b|) |c|
  have ha : |a| ≤ r := le_max_of_le_left (le_max_left _ _)
  have hb : |b| ≤ r := le_max_of_le_left (le_max_right _ _)
  have hc : |c| ≤ r := le_max_right _ _
  have hr := (abs_nonneg a).trans ha
  rw [abs_mul, abs_mul]
  refine le_trans (b := r ^ 3) ?_ ?_
  · rw [pow_succ, sq]
    exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hr) hc (abs_nonneg _) (by positivity)
  · unfold r
    rcases max_choice (max |a| |b|) |c| with h | h
    · rw [h]
      rcases max_choice |a| |b| with h' | h' <;> rw [h'] <;>
        linarith [show 0 ≤ |a| ^ 3 by positivity, show 0 ≤ |b| ^ 3 by positivity,
          show 0 ≤ |c| ^ 3 by positivity]
    · rw [h]
      exact le_add_of_nonneg_left (by positivity)

/-- Under a probability law, for three continuous state tests bounded by one in absolute
value with negligible cubic quotients, the product of their increments has zero rate
against all bounded past multipliers for any filtration. -/
public theorem triple_rule (ℱ : Filtration ℝ≥0 (borel CPath))
    (hf : SmallCube μ F) (hg : SmallCube μ G) (hh : SmallCube μ H) :
    RightRule μ ℱ (fun x y => (F y - F x) * (G y - G x) * (H y - H x)) (fun _ => 0) := by
  have hF := hf.cont
  have hG := hg.cont
  have hH := hh.cont
  refine ⟨by unfold Function.uncurry; fun_prop, continuous_const, fun s hs W _ K hk => ?_⟩
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  simp only [mul_zero, integral_zero]
  have hlim := (((hf.limit s hs).add (hg.limit s hs)).add (hh.limit s hs)).const_mul |K|
  simp only [add_zero, mul_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t - s := sub_pos.mpr ht
  have hi := (cube_int (μ := μ) hF s t).fun_add (cube_int hG s t)
  simp only [slope_def_field, sub_self, mul_zero, integral_zero, sub_zero, norm_div,
    Real.norm_eq_abs, abs_of_pos ht', ← add_div, ← mul_div_assoc]
  rw [← integral_add (cube_int hF s t) (cube_int hG s t), ← integral_add hi (cube_int hH s t),
    ← integral_const_mul]
  refine div_le_div_of_nonneg_right ?_ ht'.le
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((hi.fun_add (cube_int hH s t))).const_mul |K|) ?_
  refine Eventually.of_forall fun p => ?_
  rw [norm_mul]
  exact mul_le_mul ((hk p).trans (le_abs_self K))
    (by rw [Real.norm_eq_abs]; exact triple_abs _ _ _) (norm_nonneg _) (abs_nonneg _)

variable (ha : StronglyAdapted ℱ (fun t (p : CPath) => p t))
include ha

/-- For adapted coordinates under a probability law and continuous tests `F, G`, local rules
for both increments and their product give the rule for the increment of the product. -/
public theorem product_rule (hf : Continuous F) (hg : Continuous G)
    (h₁ : RightRule μ ℱ (fun x y => F y - F x) B)
    (h₂ : RightRule μ ℱ (fun x y => G y - G x) D)
    (h₃ : RightRule μ ℱ (fun x y => (F y - F x) * (G y - G x)) V) :
    RightRule μ ℱ (fun x y => F y * G y - F x * G x)
      (fun x => G x * B x + F x * D x + V x) := by
  convert ((h₁.left ha hg).add (h₂.left ha hf)).add h₃ using 1
  funext x y
  ring

/-- For adapted coordinates under a probability law, let `F, G, H` be continuous tests
bounded by one in absolute value with negligible cubic quotients. If the products of
increments for `(F,G)` and `(F,H)` have local rates `B` and `D`, respectively, then the
product of increments for `(F,G * H)` has local rate `H * B + G * D`. -/
public theorem cross_product_rule (hf : SmallCube μ F) (hg : SmallCube μ G) (hh : SmallCube μ H)
    (h₁ : RightRule μ ℱ (fun x y => (F y - F x) * (G y - G x)) B)
    (h₂ : RightRule μ ℱ (fun x y => (F y - F x) * (H y - H x)) D) :
    RightRule μ ℱ (fun x y => (F y - F x) * (G y * H y - G x * H x))
      (fun x => H x * B x + G x * D x) := by
  convert ((h₁.left ha hh.cont).add (h₂.left ha hg.cont)).add (triple_rule ℱ hf hg hh) using 1
  · funext x y; ring
  · funext x; ring

end Domains.Biology.PopulationGenetics.TwoScaleSelection
