/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SobolevMorrey.LocalAverage
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! # Chain and product rules for a bounded weak multiplier

First pass the classical chain rule to the limit. For the product, mollify just the
bounded factor: the other factor and its derivative occur only as integrable weights.
-/

namespace MathlibExt.Analysis.PDE.EllipticRegularityWanted

open MeasureTheory Set Filter
open scoped ContDiff Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ} {Ω : Set (E n)} {i : Fin n} {u v w z ψ : E n → ℝ} {M D : ℝ}

local notation "ν" => volume.restrict Ω

private lemma pair_limit {a : ℕ → E n → ℝ} (hw : IntegrableOn w Ω)
    (ha : ∀ j, Continuous (a j)) (hb : ∀ j x, |a j x| ≤ M)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun j => a j x) atTop (𝓝 (u x))) :
    Tendsto (fun j => ∫ x in Ω, a j x * w x) atTop (𝓝 (∫ x in Ω, u x * w x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => M * ‖w x‖)
    (fun j => (ha j).aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (hw.integrable.norm.const_mul M) (fun j => Eventually.of_forall fun x => ?_)
    (ht.mono fun x hx => hx.mul tendsto_const_nhds)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb j x) (norm_nonneg _)

private lemma classical_parts (hψ : IsTestFunctionOn Ω ψ) (hu : ContDiff ℝ 1 u)
    (hd : EqOn (partialDeriv i u) v (tsupport ψ)) :
    (∫ x in Ω, u x * partialDeriv i ψ x) = -∫ x in Ω, v x * ψ x := by
  let e := EuclideanSpace.single i (1 : ℝ)
  have hp : Continuous (partialDeriv i ψ) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : HasCompactSupport (partialDeriv i ψ) := hψ.2.1.fderiv_apply ℝ e
  have hdu : Continuous (partialDeriv i u) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := u) (g := ψ) (v := e)
    ((hdu.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((hu.continuous.mul hp).integrable_of_hasCompactSupport hc.mul_left)
    ((hu.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    (fun x _ => hu.differentiable (by simp) x) (fun x _ => hψ.1.differentiable (by simp) x)
  have hz (x : E n) (hx : x ∉ Ω) : u x * partialDeriv i ψ x = 0 := by
    have hn : x ∉ tsupport (fderiv ℝ ψ) := fun h => hx (hψ.2.2 (tsupport_fderiv_subset ℝ h))
    simp [partialDeriv, image_eq_zero_of_notMem_tsupport hn]
  have hz' (x : E n) (hx : x ∉ Ω) : v x * ψ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψ.2.2 h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz']
  refine he.trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  change partialDeriv i u x * ψ x = _
  by_cases hx : x ∈ tsupport ψ
  · rw [hd hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma chain_parts {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hψ : IsTestFunctionOn Ω ψ)
    (hu : ContDiff ℝ ∞ u) (hd : EqOn (partialDeriv i u) v (tsupport ψ)) :
    (∫ x in Ω, F (u x) * partialDeriv i ψ x) =
      -∫ x in Ω, deriv F (u x) * v x * ψ x := by
  apply classical_parts (u := F ∘ u) (v := fun x => deriv F (u x) * v x) hψ
    (hF.comp (hu.of_le (by simp)))
  intro x hx
  have he := (hF.differentiable (by simp) (u x)).hasDerivAt.comp_hasFDerivAt x
    (hu.differentiable (by simp) x).hasFDerivAt
  change partialDeriv i (F ∘ u) x = deriv F (u x) * v x
  rw [← hd hx, partialDeriv, he.fderiv]
  rfl

/-- On an open set, if `u` and its weak partial `v` are integrable and essentially bounded
by `M ≥ 0` and `D ≥ 0`, then for `F ∈ C¹(ℝ)` the weak partial of `F ∘ u` is `F'(u) v`. -/
public theorem IsWeakPartialDerivOn.comp_bounded (hw : IsWeakPartialDerivOn Ω i u v)
    (hΩ : IsOpen Ω) (hu : IntegrableOn u Ω) (hv : IntegrableOn v Ω) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h₁ : ∀ᵐ x ∂ν, |u x| ≤ M) (h₂ : ∀ᵐ x ∂ν, |v x| ≤ D) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    IsWeakPartialDerivOn Ω i (fun x => F (u x)) (fun x => deriv F (u x) * v x) := by
  intro ψ hψ
  obtain ⟨a, b, hab, hl⟩ := hw.smooth_approx hΩ hψ.2.1 hψ.2.2 hu hv hM hD h₁ h₂
  have hd := hF.continuous_deriv (by decide)
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hd.continuousOn
  have ha (j x) : a j x ∈ Icc (-M) M := abs_le.mp ((hab j).2.2.1 x)
  have hi : IntegrableOn (partialDeriv i ψ) Ω :=
    (((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hψ.2.1.fderiv_apply ℝ _)).restrict
  have hp : IntegrableOn ψ Ω := (hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1).restrict
  have left := pair_limit (a := fun j x => F (a j x)) (u := fun x => F (u x)) hi
    (fun j => hF.continuous.comp (hab j).1.continuous) (fun j x => hA _ (ha j x))
    (hl.mono fun _ h => (hF.continuous.tendsto _).comp h.1)
  have right := pair_limit (a := fun j x => deriv F (a j x) * b j x)
    (u := fun x => deriv F (u x) * v x) (M := B * D) hp
    (fun j => (hd.comp (hab j).1.continuous).mul (hab j).2.1.continuous)
    (fun j x => by
      rw [abs_mul]
      exact mul_le_mul (hB _ (ha j x)) ((hab j).2.2.2.1 x) (abs_nonneg _)
        ((norm_nonneg _).trans (hB _ (ha j x))))
    (hl.mono fun _ h => ((hd.tendsto _).comp h.1).mul h.2)
  exact tendsto_nhds_unique (left.congr fun j => chain_parts hF hψ (hab j).1
    (hab j).2.2.2.2) right.neg

private lemma product_parts (hw : IsWeakPartialDerivOn Ω i w z) (hψ : IsTestFunctionOn Ω ψ)
    (hu : ContDiff ℝ ∞ u) (hd : EqOn (partialDeriv i u) v (tsupport ψ))
    (hv : Continuous v) (hi : IntegrableOn w Ω) :
    (∫ x in Ω, u x * (w x * partialDeriv i ψ x)) + (∫ x in Ω, v x * (w x * ψ x)) =
      -∫ x in Ω, u x * (z x * ψ x) := by
  have he := hw (fun x => u x * ψ x) ⟨hu.mul hψ.1, hψ.2.1.mul_left,
    tsupport_mul_subset_right.trans hψ.2.2⟩
  have hp : Continuous (partialDeriv i ψ) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : HasCompactSupport (partialDeriv i ψ) := hψ.2.1.fderiv_apply ℝ _
  have h₁ : Integrable (fun x => u x * (w x * partialDeriv i ψ x)) ν := by
    simp_rw [mul_left_comm (u _)]
    exact hi.integrable.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (hu.continuous.mul hp) hc.mul_left
  have h₂ : Integrable (fun x => v x * (w x * ψ x)) ν := by
    simp_rw [mul_left_comm (v _)]
    exact hi.integrable.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (hv.mul hψ.1.continuous) hψ.2.1.mul_left
  rw [← integral_add h₁ h₂, show (fun x => u x * (z x * ψ x)) = fun x => z x * (u x * ψ x)
    from funext fun x => mul_left_comm _ _ _, ← he]
  apply integral_congr_ae
  filter_upwards with x
  have he' := (hu.differentiable (by simp) x).hasFDerivAt.fun_mul
    (hψ.1.differentiable (by simp) x).hasFDerivAt
  have heq : partialDeriv i (fun y => u y * ψ y) x =
      u x * partialDeriv i ψ x + ψ x * partialDeriv i u x := by
    unfold partialDeriv
    rw [he'.fderiv]
    rfl
  rw [heq]
  by_cases hx : x ∈ tsupport ψ
  · rw [hd hx]; ring
  · rw [image_eq_zero_of_notMem_tsupport hx]; ring

/-- On an open set, if `u` and its weak partial `v` are integrable and essentially bounded
by `M ≥ 0` and `D ≥ 0`, and `w` and its weak partial `z` are integrable, then `u w` has
weak partial `v w + u z`. -/
public theorem IsWeakPartialDerivOn.mul_bounded (hw : IsWeakPartialDerivOn Ω i u v)
    (hz : IsWeakPartialDerivOn Ω i w z) (hΩ : IsOpen Ω) (hu : IntegrableOn u Ω)
    (hv : IntegrableOn v Ω) (hi : IntegrableOn w Ω) (hj : IntegrableOn z Ω)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (h₁ : ∀ᵐ x ∂ν, |u x| ≤ M) (h₂ : ∀ᵐ x ∂ν, |v x| ≤ D) :
    IsWeakPartialDerivOn Ω i (fun x => u x * w x) (fun x => v x * w x + u x * z x) := by
  intro ψ hψ
  obtain ⟨a, b, hab, hl⟩ := hw.smooth_approx hΩ hψ.2.1 hψ.2.2 hu hv hM hD h₁ h₂
  have hwψ : IntegrableOn (fun x => w x * ψ x) Ω :=
    hi.integrable.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hψ.1.continuous hψ.2.1
  have hzψ : IntegrableOn (fun x => z x * ψ x) Ω :=
    hj.integrable.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hψ.1.continuous hψ.2.1
  have hwD : IntegrableOn (fun x => w x * partialDeriv i ψ x) Ω :=
    hi.integrable.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const) (hψ.2.1.fderiv_apply ℝ _)
  have ha j := (hab j).1.continuous
  have hb j := (hab j).2.1.continuous
  have la := pair_limit hwD ha (fun j => (hab j).2.2.1) (hl.mono fun _ h => h.1)
  have lb := pair_limit hwψ hb (fun j => (hab j).2.2.2.1) (hl.mono fun _ h => h.2)
  have lc := pair_limit hzψ ha (fun j => (hab j).2.2.1) (hl.mono fun _ h => h.1)
  have he := tendsto_nhds_unique ((la.add lb).congr fun j =>
    product_parts hz hψ (hab j).1 (hab j).2.2.2.2 (hb j) hi) lc.neg
  have h₃ := hwψ.integrable.bdd_mul hv.aestronglyMeasurable (c := D) h₂
  have h₄ := hzψ.integrable.bdd_mul hu.aestronglyMeasurable (c := M) h₁
  simp only [add_mul, mul_assoc, integral_add h₃ h₄]
  linarith

end MathlibExt.Analysis.PDE.EllipticRegularityWanted
