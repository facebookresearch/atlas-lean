/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence

/-!
# Hurwitz stability relative to admissible initial states

The decay estimate for a Hurwitz equilibrium applies to forward solutions. Uniqueness on
closed time intervals transfers that estimate to integral curves on finite segments as well.
-/

namespace Domains.Biology.Ecology.ConsumerResourceInvasion

open Filter Topology Set
open scoped Manifold
open MathlibExt.Analysis.ODE

variable {J : Type*} [Fintype J]

-- Uniqueness on a closed time interval needs only one Lipschitz bound on the two compact
-- trajectory images, not a globally Lipschitz field.
set_option backward.isDefEq.respectTransparency false in
private lemma trajectory_eq {f : (J → ℝ) → J → ℝ} (hf : ContDiff ℝ 1 f) {T : ℝ}
    {u x : ℝ → J → ℝ} (hu : IsMIntegralCurveOn (I := 𝓘(ℝ, J → ℝ)) u f (Icc 0 T))
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t) (h₀ : u 0 = x 0) : EqOn u x (Icc 0 T) := by
  let S := u '' Icc 0 T ∪ x '' Icc 0 T
  have cx : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht.1).continuousAt.continuousWithinAt
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hu.continuousOn).union
    (isCompact_Icc.image_of_continuousOn cx)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hf.locallyLipschitz.locallyLipschitzOn
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => S)
    (fun _ _ => hK) hu.continuousOn _ _ cx _ _ h₀
  · intro t ht
    have hd : HasDerivWithinAt u (f (u t)) (Icc 0 T) t :=
      (hu t (Ico_subset_Icc_self ht)).hasFDerivWithinAt
    exact hd.mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  · exact fun t ht => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht))
  · exact fun t ht => (hx t ht.1).hasDerivWithinAt
  · exact fun t ht => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht))

set_option backward.isDefEq.respectTransparency false in
/-- **Local asymptotic stability from a Hurwitz Jacobian.** Let $p$ be an equilibrium of a $C^1$
vector field on a finite real coordinate space. If all eigenvalues of $Df(p)$ have negative real
part, then $p$ is locally asymptotically stable relative to any set of initial states containing
$p$. The set restricts only the initial states; no forward invariance is required.

Source: Derived from
`MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt`
by uniqueness of integral curves on finite time intervals. -/
public theorem IsLocallyAsymptoticallyStableOn.of_isHurwitz [DecidableEq J]
    {f : (J → ℝ) → J → ℝ} {p : J → ℝ} {A : Set (J → ℝ)}
    (hp : p ∈ A) (he : f p = 0) (hf : ContDiff ℝ 1 f)
    (hJ : (fderiv ℝ f p).toLinearMap.toMatrix'.IsHurwitz) :
    IsLocallyAsymptoticallyStableOn f A p := by
  have deriv : HasFDerivAt f
      (LinearMap.toContinuousLinearMap (fderiv ℝ f p).toLinearMap.toMatrix'.toLin') p := by
    rw [Matrix.toLin'_toMatrix']
    exact (hf.differentiable one_ne_zero p).hasFDerivAt
  obtain ⟨δ, C, α, hδ, hC, hα, hsol⟩ := LinearizedStability.exists_solution_and_decay_of_contDiffAt
    he deriv hJ hf.contDiffAt
  refine ⟨hp, he, ?_, δ, hδ, ?_⟩
  · intro ε hε
    refine ⟨min δ (ε / C), lt_min hδ (div_pos hε hC), ?_⟩
    intro T _ u hu _ h₀ t ht
    obtain ⟨⟨x, hx₀, hx⟩, decay⟩ := hsol (u 0) (h₀.trans_le (min_le_left _ _))
    rw [trajectory_eq hf hu hx hx₀.symm ht]
    have hrad := (lt_div_iff₀ hC).mp (h₀.trans_le (min_le_right _ _))
    have hExp : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    calc ‖x t - p‖ ≤ C * Real.exp (-(α * t)) * ‖u 0 - p‖ := decay x hx hx₀ t ht.1
      _ ≤ C * 1 * ‖u 0 - p‖ := by gcongr
      _ < ε := by linarith
  · intro y _ hy
    obtain ⟨⟨x, hx₀, hx⟩, decay⟩ := hsol y hy
    refine ⟨⟨x, hx₀, fun t ht => (hx t ht).hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt⟩,
      ?_⟩
    intro u hu₀ hu
    have heq : u =ᶠ[atTop] x := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact trajectory_eq hf (hu.mono Icc_subset_Ici_self) hx (hu₀.trans hx₀.symm) ⟨ht, le_rfl⟩
    apply Tendsto.congr' heq.symm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht => decay x hx hx₀ t ht)
    simpa using (hExp.const_mul C).mul_const ‖y - p‖

end Domains.Biology.Ecology.ConsumerResourceInvasion
