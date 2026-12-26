/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.JetNorm
import MathlibExt.Analysis.SobolevMorrey.WeakChain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # Composition estimates on a common bounded range -/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

open MeasureTheory L2Slices Set Filter WithLp
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {n : ℕ} {Ω : Set (E n)} {M A B D : ℝ} {F : ℝ → ℝ}
  {u v : E n → ℝ} {Du Dv : Fin n → E n → ℝ}
local notation "ν" => volume.restrict Ω

/-- A `C¹` function with absolute value and derivative bounded by `A ≥ 0` on `[-M,M]`. -/
public structure Control (F : ℝ → ℝ) (M A : ℝ) : Prop where
  /-- Continuous differentiability on the whole line. -/
  smooth : ContDiff ℝ 1 F
  /-- The bound is nonnegative. -/
  nonneg : 0 ≤ A
  /-- Bound on values. -/
  value : ∀ x, |x| ≤ M → |F x| ≤ A
  /-- Bound on the derivative. -/
  slope : ∀ x, |x| ≤ M → |deriv F x| ≤ A

/-- A `C¹` function has a common bound on its values and derivative on `[-M,M]`. -/
public lemma exists_control (hF : ContDiff ℝ 1 F) (M : ℝ) : ∃ A, Control F M A := by
  obtain ⟨a, ha⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    (hF.continuous_deriv (by simp)).continuousOn
  refine ⟨max 0 (max a b), hF, le_max_left _ _, fun x hx => ?_, fun x hx => ?_⟩
  · exact (ha x (abs_le.mp hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hb x (abs_le.mp hx)).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- By `Convex.norm_image_sub_le_of_norm_deriv_le`, the derivative bound in `Control`
is a Lipschitz constant on `[-M,M]`. -/
public lemma Control.diff (h : Control F M A) {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |F x - F y| ≤ A * |x - y| := by
  exact (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => h.smooth.differentiable (by simp) z) (fun z hz => h.slope z (abs_le.mpr hz))
    (abs_le.mp hy) (abs_le.mp hx)

/-- On an open set of finite measure, suppose `u` has weak gradient `Du` and `|u| ≤ M`,
`|Du i| ≤ D` almost everywhere for all `i`, with `D ≥ 0`. For `F` controlled by `A` on
`[-M,M]`, `F(u)` has weak gradient `F'(u) Du` bounded componentwise by `A D`. -/
public theorem Control.chain [IsFiniteMeasure ν] (h : Control F M A) (ho : IsOpen Ω)
    (hu : IsWeakGradient Ω u Du) (hv : ∀ᵐ x ∂ν, |u x| ≤ M) (hD : 0 ≤ D)
    (hd : ∀ i, ∀ᵐ x ∂ν, |Du i x| ≤ D) :
    IsWeakGradient Ω (fun x => F (u x)) (fun i x => deriv F (u x) * Du i x) ∧
      ∀ i, ∀ᵐ x ∂ν, |deriv F (u x) * Du i x| ≤ A * D := by
  have hb (i : Fin n) : ∀ᵐ x ∂ν, |deriv F (u x) * Du i x| ≤ A * D := by
    filter_upwards [hv, hd i] with x hx hi
    rw [abs_mul]
    exact mul_le_mul (h.slope _ hx) hi (abs_nonneg _) h.nonneg
  have hm := hu.1.aestronglyMeasurable
  refine ⟨⟨MemLp.of_bound (h.smooth.continuous.comp_aestronglyMeasurable hm) A
    (hv.mono fun _ hx => h.value _ hx), fun i => ⟨?_, ?_⟩⟩, hb⟩
  · exact MemLp.of_bound (((h.smooth.continuous_deriv (by simp)).comp_aestronglyMeasurable hm).mul
      (hu.2 i).1.aestronglyMeasurable) (A * D) (hb i)
  · exact (hu.2 i).2.comp_bounded ho (hu.1.integrable (by norm_num))
      ((hu.2 i).1.integrable (by norm_num)) (abs_nonneg M) hD
      (hv.mono fun _ hx => hx.trans (le_abs_self _)) (hd i) h.smooth

private lemma derivative_diff (h : Control F M A) (h' : Control (deriv F) M B)
    {x y a b : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (hb : |b| ≤ D) :
    |deriv F x * a - deriv F y * b| ≤ A * |a - b| + B * D * |x - y| := by
  rw [show deriv F x * a - deriv F y * b =
    deriv F x * (a - b) + (deriv F x - deriv F y) * b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_right_comm B D]
  exact add_le_add (mul_le_mul_of_nonneg_right (h.slope _ hx) (abs_nonneg _))
    (mul_le_mul (h'.diff hx hy) hb (abs_nonneg _) (mul_nonneg h'.nonneg (abs_nonneg _)))

/-- By `Lp.coeFn_sub`, the difference of two packed square-integrable fields represents
their pointwise difference almost everywhere. -/
public lemma coe_pack_sub {f g : E n → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∀ᵐ x ∂ν, (pack ν f - pack ν g) x = f x - g x := by
  rw [pack_eq hf, pack_eq hg]
  exact (Lp.coeFn_sub _ _).trans (hf.coeFn_toLp.sub hg.coeFn_toLp)

/-- Suppose `F` and `F'` are controlled by `A` and `B` respectively on `[-M,M]`. For
two square-integrable fields in that range with square-integrable weak gradients, each
component of the second gradient bounded almost everywhere by `D ≥ 0`, the difference
of the composed jets is bounded by `(n+1)(A+B D)` times the original jet difference.
The domain is open of finite measure and the first gradient is also essentially bounded. -/
public theorem Control.jet_diff_le [IsFiniteMeasure ν] (h : Control F M A)
    (h' : Control (deriv F) M B) (ho : IsOpen Ω) (hu : IsWeakGradient Ω u Du)
    (hv : IsWeakGradient Ω v Dv) (hu' : ∀ᵐ x ∂ν, |u x| ≤ M) (hv' : ∀ᵐ x ∂ν, |v x| ≤ M)
    {C : ℝ} (hC : 0 ≤ C) (hDu : ∀ i, ∀ᵐ x ∂ν, |Du i x| ≤ C)
    (hD : 0 ≤ D) (hDv : ∀ i, ∀ᵐ x ∂ν, |Dv i x| ≤ D) :
    ‖jet Ω (fun x => F (u x)) (fun i x => deriv F (u x) * Du i x) -
      jet Ω (fun x => F (v x)) (fun i x => deriv F (v x) * Dv i x)‖ ≤
        (n + 1 : ℝ) * ((A + B * D) * ‖jet Ω u Du - jet Ω v Dv‖) := by
  have hfu := (h.chain ho hu hu' hC hDu).1
  have hfv := (h.chain ho hv hv' hD hDv).1
  let z := jet Ω u Du - jet Ω v Dv
  have hz : ‖pack ν u - pack ν v‖ ≤ ‖z‖ := WithLp.norm_fst_le _ z
  have hb := mul_nonneg h'.nonneg hD
  apply norm_le_coords
  · refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := A) (g := pack ν u - pack ν v) ?_).trans
      (mul_le_mul (le_add_of_nonneg_right hb) hz (norm_nonneg _) (add_nonneg h.nonneg hb))
    filter_upwards [coe_pack_sub hfu.1 hfv.1, coe_pack_sub hu.1 hv.1, hu', hv'] with x hx hy h₁ h₂
    change ‖(pack ν (fun x => F (u x)) - pack ν (fun x => F (v x))) x‖ ≤ _
    rw [hx, hy]
    exact h.diff h₁ h₂
  · intro i
    have hi : ‖pack ν (Du i) - pack ν (Dv i)‖ ≤ ‖z‖ :=
      (PiLp.norm_apply_le z.snd i).trans (WithLp.norm_snd_le _ z)
    refine (norm_le_pair (g := pack ν (Du i) - pack ν (Dv i)) (h := pack ν u - pack ν v)
      h.nonneg hb ?_).trans ?_
    · filter_upwards [coe_pack_sub (hfu.2 i).1 (hfv.2 i).1,
        coe_pack_sub (hu.2 i).1 (hv.2 i).1, coe_pack_sub hu.1 hv.1, hu', hv', hDv i]
        with x hx hy hz' h₁ h₂ h₃
      change |(pack ν (fun x => deriv F (u x) * Du i x) -
        pack ν (fun x => deriv F (v x) * Dv i x)) x| ≤ _
      rw [hx, hy, hz']
      exact derivative_diff h h' h₁ h₂ h₃
    · rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hi h.nonneg) (mul_le_mul_of_nonneg_left hz hb)

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
