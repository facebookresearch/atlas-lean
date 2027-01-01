/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

/-!
# Hurwitz stability for a field smooth only near the equilibrium

Rational vector fields need not be smooth on the entire ambient space. The local
linearization estimate gives a forward solution near the equilibrium. To control every
finite integral curve, uniqueness is needed only until a possible first exit.
-/

public section

namespace Domains.Biology.Dynamics.GlioblastomaImmune.TrajectoryBound

open Domains.Biology.Ecology.ConsumerResourceInvasion (IsLocallyAsymptoticallyStableOn)
open MathlibExt.Analysis.ODE.LinearizedStability
open Set Filter Topology
open scoped Manifold

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ι → ℝ} {p : ι → ℝ}

private lemma eq_until_exit {r : ℝ} {K : NNReal} (hK : LipschitzOnWith K F (Metric.ball p r))
    {T : ℝ} {u x : ℝ → ι → ℝ} (hu : IsMIntegralCurveOn (I := 𝓘(ℝ, ι → ℝ)) u F (Icc 0 T))
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) (he : u 0 = x 0)
    (hb : ∀ t, 0 ≤ t → ‖x t - p‖ < r) : EqOn u x (Icc 0 T) := by
  have agree (s : ℝ) (hs : s ≤ T) (hi : ∀ t ∈ Ico 0 s, ‖u t - p‖ < r) : EqOn u x (Icc 0 s) := by
    have hseg := hu.mono (Icc_subset_Icc_right hs)
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => Metric.ball p r)
      (fun _ _ => hK) hseg.continuousOn _ _ _ _ _ he
    · intro t ht
      have h : HasDerivWithinAt u (F (u t)) (Icc 0 s) t :=
        (hseg t (Ico_subset_Icc_self ht)).hasFDerivWithinAt
      exact h.mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
    · intro t ht
      rw [Metric.mem_ball, dist_eq_norm]
      exact hi t ht
    · exact fun t ht => (hx t ht.1).continuousAt.continuousWithinAt
    · exact fun t ht => (hx t ht.1).hasDerivWithinAt
    · intro t ht
      rw [Metric.mem_ball, dist_eq_norm]
      exact hb t ht.1
  apply agree T le_rfl
  intro t ht
  by_contra! hbad
  let S := {s ∈ Icc 0 T | r ≤ ‖u s - p‖}
  have hc : IsClosed S :=
    (hu.continuousOn.sub continuousOn_const).norm.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hcomp := isCompact_Icc.of_isClosed_subset hc (show S ⊆ Icc 0 T from fun _ h => h.1)
  obtain ⟨s, ⟨hs, hge⟩, hmin⟩ := hcomp.exists_isLeast ⟨t, Ico_subset_Icc_self ht, hbad⟩
  have hbefore (v) (hv : v ∈ Ico 0 s) : ‖u v - p‖ < r :=
    lt_of_not_ge fun h => hv.2.not_ge (hmin ⟨⟨hv.1, hv.2.le.trans hs.2⟩, h⟩)
  rw [agree s hs.2 hbefore (right_mem_Icc.mpr hs.1)] at hge
  exact (hb s hs.1).not_ge hge

/-- For a vector field on a finite real coordinate space, a zero `p` at which the field is
`C¹` with Hurwitz Jacobian is locally asymptotically stable in the whole space. This includes
stability on finite time intervals, existence from nearby starts on the entire forward
half-line, and convergence of every such forward solution. -/
theorem stable_of_hurwitz_at [DecidableEq ι] (he : F p = 0) (hf : ContDiffAt ℝ 1 F p)
    (hJ : (fderiv ℝ F p).toLinearMap.toMatrix'.IsHurwitz) :
    IsLocallyAsymptoticallyStableOn F univ p := by
  have hd : HasFDerivAt F
      (LinearMap.toContinuousLinearMap (fderiv ℝ F p).toLinearMap.toMatrix'.toLin') p := by
    rw [Matrix.toLin'_toMatrix']
    exact (hf.differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨δ, C, c, hδ, hC, hc, sol⟩ := exists_solution_and_decay_of_contDiffAt he hd hJ hf
  obtain ⟨K, U, hU, hK⟩ := hf.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have near {y : ι → ℝ} (hy : ‖y - p‖ < min δ (r / C)) :
      ∃ x : ℝ → ι → ℝ, x 0 = y ∧ (∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) ∧
        (∀ t, 0 ≤ t → ‖x t - p‖ ≤ C * ‖y - p‖) ∧ Tendsto x atTop (𝓝 p) := by
    obtain ⟨⟨x, h0, hx⟩, bound⟩ := sol y (lt_min_iff.mp hy).1
    have h := bound x hx h0
    refine ⟨x, h0, hx, ?_, ?_⟩
    · intro t ht
      have hExp : Real.exp (-(c * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le ht))
      exact (h t ht).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le hExp)
        (norm_nonneg _))
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop 0).mono fun t ht => h t ht)
      simpa using (hExp.const_mul C).mul_const ‖y - p‖
  have hrad := lt_min hδ (div_pos hr hC)
  refine ⟨mem_univ _, he, ?_, _, hrad, ?_⟩
  · intro ε hε
    refine ⟨_, lt_min hrad (div_pos hε hC), ?_⟩
    intro T _ u hu _ h₀ t ht
    obtain ⟨hy, hε'⟩ := lt_min_iff.mp h₀
    obtain ⟨x, heq, hx, hb, _⟩ := near hy
    have hstay (s) (hs : 0 ≤ s) : ‖x s - p‖ < r :=
      (hb s hs).trans_lt ((lt_div_iff₀' hC).mp (lt_min_iff.mp hy).2)
    rw [eq_until_exit (hK.mono hball) hu hx heq.symm hstay ht]
    exact (hb t ht.1).trans_lt ((lt_div_iff₀' hC).mp hε')
  · intro y _ hy
    obtain ⟨x, heq, hx, hb, hlim⟩ := near hy
    refine ⟨⟨x, heq, fun t ht =>
      (hx t ht).hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt⟩, ?_⟩
    intro u h₀ hu
    have hstay (s) (hs : 0 ≤ s) : ‖x s - p‖ < r :=
      (hb s hs).trans_lt ((lt_div_iff₀' hC).mp (lt_min_iff.mp hy).2)
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (eq_until_exit (hK.mono hball) (hu.mono Icc_subset_Ici_self) hx
      (h₀.trans heq.symm) hstay (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)).symm

end Domains.Biology.Dynamics.GlioblastomaImmune.TrajectoryBound
