/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.QualitativeEquivalence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Tests for qualitative equivalence, robustness and robust bifurcations on a single point -/

open Set Filter MathlibExt.Dynamics
open scoped Topology

namespace MathlibExtTest.Dynamics.QualitativeEquivalence

-- If a solution of `g` takes only the value `p` on an interval with two points, then `g p = 0`.
private lemma field_eq_zero_of_const {g : (Fin 1 → ℝ) → Fin 1 → ℝ} {p : Fin 1 → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) {γ : ℝ → Fin 1 → ℝ} (hγ : ∀ t ∈ I, γ t = p)
    (hγc : IsIntegralCurveOn γ (fun _ => g) I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a < b) : g p = 0 := by
  have hconst : HasDerivWithinAt γ 0 I a :=
    (hasDerivWithinAt_const a I p).congr (fun t ht => hγ t ht) (hγ a ha)
  have hder : HasDerivWithinAt γ (g p) I a := by
    have := hγc a ha
    rwa [hγ a ha] at this
  have hint : (interior I).Nonempty :=
    ⟨(a + b) / 2, interior_maximal (Ioo_subset_Icc_self.trans (hI.out ha hb)) isOpen_Ioo
      ⟨by linarith, by linarith⟩⟩
  exact (uniqueDiffWithinAt_convex (convex_iff_ordConnected.2 hI) hint
    (subset_closure ha)).eq_deriv I hder hconst

-- If `g p ≠ 0`, the identity of `{p}` carries the solutions of `g` in `{p}` onto solutions of any
-- field `h`.
private lemma carriesSolutions_singleton {g h : (Fin 1 → ℝ) → Fin 1 → ℝ} {p : Fin 1 → ℝ}
    (hg : g p ≠ 0) : CarriesSolutions g h (id : ({p} : Set (Fin 1 → ℝ)) → ({p} : Set _)) := by
  rw [carriesSolutions_iff]
  intro I γ hγ hI hγc
  have hsub : I.Subsingleton := by
    intro a ha b hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hab
    · exact hg (field_eq_zero_of_const hI (fun t ht => hγ t ht) hγc ha hb hab)
    · exact hg (field_eq_zero_of_const hI (fun t ht => hγ t ht) hγc hb ha hab)
  refine ⟨id, γ, strictMonoOn_id, by rwa [image_id], ?_, fun _ _ => rfl⟩
  rw [image_id]
  exact fun _ _ => HasFDerivWithinAt.of_subsingleton hsub

-- If `h p = 0`, the identity of `{p}` carries the solutions of any field `g` in `{p}` onto
-- solutions of `h`.
private lemma carriesSolutions_singleton_of_eq_zero {g h : (Fin 1 → ℝ) → Fin 1 → ℝ}
    {p : Fin 1 → ℝ} (hh : h p = 0) :
    CarriesSolutions g h (id : ({p} : Set (Fin 1 → ℝ)) → ({p} : Set _)) := by
  rw [carriesSolutions_iff]
  intro I γ hγ hI _
  refine ⟨id, fun _ => p, strictMonoOn_id, by rwa [image_id], fun t _ => ?_, fun t ht => hγ t ht⟩
  change HasDerivWithinAt (fun _ => p) (h p) _ t
  rw [hh]
  exact hasDerivWithinAt_const _ _ _

-- If `g p = 0` and `h p ≠ 0`, then `g` in `{p}` is not qualitatively equivalent to `h` in `{p}`.
private lemma not_qualitativelyEquivalent_singleton {g h : (Fin 1 → ℝ) → Fin 1 → ℝ}
    {p : Fin 1 → ℝ} (hg : g p = 0) (hh : h p ≠ 0) : ¬ QualitativelyEquivalent g {p} h {p} := by
  rw [qualitativelyEquivalent_iff]
  rintro ⟨Φ, h₁, -⟩
  obtain ⟨τ, δ, hτ, hJ, hδ, hΦ⟩ := carriesSolutions_iff.1 h₁ (Icc 0 1) (fun _ => p)
    (fun _ _ => rfl) ordConnected_Icc
    (fun t _ => by
      change HasDerivWithinAt (fun _ => p) (g p) (Icc 0 1) t
      rw [hg]
      exact hasDerivWithinAt_const t _ p)
  have hδp : ∀ s ∈ τ '' Icc 0 1, δ s = p := by
    rintro s ⟨t, ht, rfl⟩
    rw [← hΦ t ht]
    exact (Φ ⟨p, rfl⟩).2
  exact hh (field_eq_zero_of_const hJ hδp hδ (mem_image_of_mem τ (left_mem_Icc.2 zero_le_one))
    (mem_image_of_mem τ (right_mem_Icc.2 zero_le_one))
    (hτ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one))

-- The zero field on `Fin 1 → ℝ` is not robust on `{p}`.
private lemma not_isRobust_zero (p : Fin 1 → ℝ) : ¬ IsRobust (fun _ => 0) {p} := by
  intro h
  obtain ⟨μ₀, hμ₀, hQE⟩ := isRobust_iff.1 h (fun _ μ => μ • (fun _ => 1 : Fin 1 → ℝ))
    (contDiff_snd.smul contDiff_const).contDiffOn (fun _ => zero_smul ℝ _)
  refine not_qualitativelyEquivalent_singleton rfl ?_
    (hQE (μ₀ / 2) ⟨by positivity, by linarith⟩).symm
  intro h0
  have h1 := congrFun h0 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, zero_add, Pi.zero_apply] at h1
  linarith

-- A field on `Fin 1 → ℝ` that does not vanish at `p` is robust on `{p}`.
example {g : (Fin 1 → ℝ) → Fin 1 → ℝ} {p : Fin 1 → ℝ} (hg : g p ≠ 0) : IsRobust g {p} := by
  rw [isRobust_iff]
  intro F hF hF0
  have hcont : ContinuousWithinAt (fun μ => F p μ) (Ici 0) 0 := by
    have h1 : ContinuousWithinAt (Function.uncurry F) (univ ×ˢ Ici 0) (p, 0) :=
      hF.continuousOn.continuousWithinAt ⟨mem_univ _, le_refl (0 : ℝ)⟩
    exact h1.comp (continuousWithinAt_const.prodMk continuousWithinAt_id)
      (fun μ hμ => ⟨mem_univ _, hμ⟩)
  have ht : Tendsto (fun μ => F p μ) (𝓝[Ici 0] 0) (𝓝 0) := by
    simpa [hF0] using hcont.tendsto
  have hpos : 0 < ‖g p‖ := norm_pos_iff.2 hg
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.1 ht _ hpos
  refine ⟨δ, hδ, fun μ hμ => qualitativelyEquivalent_iff.2 ⟨Homeomorph.refl _,
    carriesSolutions_singleton ?_, carriesSolutions_singleton hg⟩⟩
  intro hzero
  have hlt := hball (le_of_lt hμ.1) (by rw [Real.dist_eq, sub_zero, abs_of_pos hμ.1]; exact hμ.2)
  rw [dist_zero_right, eq_neg_of_add_eq_zero_right hzero, norm_neg] at hlt
  exact lt_irrefl _ hlt

-- The zero field on `Fin 1 → ℝ` is not robust on `{p}`.
example (p : Fin 1 → ℝ) : ¬ IsRobust (fun _ => 0) {p} :=
  not_isRobust_zero p

-- On `Fin 1 → ℝ`, the zero field in `{p}` is not qualitatively equivalent to a nonzero constant
-- field in `{p}`.
example {p v : Fin 1 → ℝ} (hv : v ≠ 0) :
    ¬ QualitativelyEquivalent (fun _ => 0) {p} (fun _ => v) {p} :=
  not_qualitativelyEquivalent_singleton rfl hv

-- The family `f(y, β) = β` on `Fin 1 → ℝ`, with one parameter, undergoes a robust bifurcation at
-- `β = 0` in `{p}`, for every point `p`.
example (p : Fin 1 → ℝ) :
    IsRobustBifurcation (fun (_ : Fin 1 → ℝ) (β : Fin 1 → ℝ) => β) 0 {p} := by
  refine isRobustBifurcation_iff.2 ⟨not_isRobust_zero p, fun ε hε F hF hF0 => ?_⟩
  set a := ε / 2 with ha
  have ha0 : 0 < a := by positivity
  -- The coordinate of the perturbation at `p`, along constant parameters `b`.
  let φ : ℝ × ℝ → ℝ := fun w => F p (fun _ => w.1) w.2 0
  have hφ : ContinuousOn φ (Icc (-a) a ×ˢ Icc 0 1) := by
    have hmap : Continuous fun w : ℝ × ℝ => (p, ((fun _ => w.1 : Fin 1 → ℝ), w.2)) := by
      fun_prop
    refine (continuous_apply 0).comp_continuousOn (hF.continuousOn.comp hmap.continuousOn ?_)
    intro w hw
    exact ⟨mem_univ _, mem_univ _, hw.2.1⟩
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hφ) a ha0
  refine ⟨min δ 1, lt_min hδ one_pos, fun μ hμ => ?_⟩
  have hμ1 : μ ∈ Icc (0 : ℝ) 1 := ⟨hμ.1.le, (hμ.2.trans_le (min_le_right _ _)).le⟩
  have hsmall : ∀ b ∈ Icc (-a) a, |φ (b, μ)| < a := by
    intro b hb
    have h := hu (b, μ) ⟨hb, hμ1⟩ (b, 0) ⟨hb, le_rfl, zero_le_one⟩ (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hμ.1]
      exact max_lt hδ (hμ.2.trans_le (min_le_left _ _)))
    have h0 : φ (b, 0) = 0 := by simp [φ, hF0]
    rwa [h0, Real.dist_eq, sub_zero] at h
  have hc : ContinuousOn (fun b => b + φ (b, μ)) (Icc (-a) a) := by
    refine continuousOn_id.add (hφ.comp (continuousOn_id.prodMk continuousOn_const) ?_)
    intro b hb
    exact ⟨hb, hμ1⟩
  have hlo := (abs_lt.1 (hsmall (-a) ⟨le_rfl, by linarith⟩)).2
  have hhi := (abs_lt.1 (hsmall a ⟨by linarith, le_rfl⟩)).1
  obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc (by linarith) hc
    ⟨show -a + φ (-a, μ) ≤ 0 by linarith, show 0 ≤ a + φ (a, μ) by linarith⟩
  refine ⟨fun _ => b, ?_, qualitativelyEquivalent_iff.2 ⟨Homeomorph.refl _,
    carriesSolutions_singleton_of_eq_zero rfl, carriesSolutions_singleton_of_eq_zero ?_⟩⟩
  · refine lt_of_le_of_lt ((dist_pi_le_iff ha0.le).2 fun _ => ?_) (by linarith)
    simpa [Real.dist_eq] using abs_le.2 hb
  · funext i
    obtain rfl := Subsingleton.elim i 0
    simpa [φ] using hb0

end MathlibExtTest.Dynamics.QualitativeEquivalence
