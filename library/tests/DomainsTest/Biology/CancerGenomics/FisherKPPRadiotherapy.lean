/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FisherKPPRadiotherapy
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
Tests for the Fisher–KPP radiotherapy model: values of the linear–quadratic kill rate, the unit ball
as a bounded smooth domain, admissible diffusivities (constant and grey/white matter), the
spatially homogeneous logistic weak solution and the constant solutions, an explicit adjoint state,
the log-entropy condition (which excludes data vanishing on a set of positive measure), the
admissible-dose criterion (8.3) in both directions, the switching-function bounds at their
equality case, the threshold theorem for a constant weight, and the minimality clause of optimal
doses (tumour-free initial data, and a total dose above the cap times the cylinder volume).
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.FisherKPPRadiotherapy

open MeasureTheory Set Function Metric
open scoped ENNReal Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

/-! ### Linear–quadratic kill rate -/

example : survivalFraction (3 / 10) (3 / 100) 0 = 1 := by simp [survivalFraction]

/-- A 2 Gy fraction with `μ = 0.3`, `ν = μ / 10 = 0.03`: the effect is `0.6 + 0.12 = 0.72`. -/
example (x : E 2) :
    radiotherapyKill (3 / 10) (3 / 100) (Icc 0 1) (fun _ _ => 2) (1 / 2) x =
      1 - Real.exp (-(18 / 25)) := by
  simp only [radiotherapyKill, survivalFraction]
  rw [indicator_of_mem (by norm_num)]
  norm_num

/-- No kill outside the therapy times, whatever the dose. -/
example (dose : ℝ → E 2 → ℝ) (x : E 2) :
    radiotherapyKill (3 / 10) (3 / 100) (Icc 0 1) dose 2 x = 0 := by
  simp only [radiotherapyKill]
  rw [indicator_of_notMem (by norm_num)]

/-- A positive dose kills: the kill rate is strictly positive. -/
example (x : E 2) : 0 < radiotherapyKill (3 / 10) (3 / 100) (Icc 0 1) (fun _ _ => 2) (1 / 2) x := by
  simp only [radiotherapyKill, survivalFraction]
  rw [indicator_of_mem (by norm_num)]
  have : Real.exp (-(3 / 10 * 2 + 3 / 100 * 2 ^ 2)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  linarith

example : survivalFraction 1 0 2 < survivalFraction 1 0 1 :=
  (survivalFraction_strictAntiOn one_pos le_rfl).1 (by norm_num : (1 : ℝ) ∈ Ici 0)
    (by norm_num : (2 : ℝ) ∈ Ici 0) (by norm_num)

example (x : E 2) :
    radiotherapyKill (3 / 10) (3 / 100) (Icc 0 1) (fun _ _ => 2) (1 / 2) x ≤
      1 - survivalFraction (3 / 10) (3 / 100) 5 :=
  ((radiotherapyKill_mem_Icc (Dmax := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1).2

/-! ### The unit ball is a bounded smooth domain -/

/-- The open unit ball of `ℝ^d` is a bounded domain with smooth boundary, defined by
`ρ(x) = ‖x‖² − 1`. -/
theorem isSmoothBoundedDomain_ball (d : ℕ) : IsSmoothBoundedDomain (ball (0 : E d) 1) where
  isBounded := isBounded_ball
  isConnected := (convex_ball 0 1).isConnected ⟨0, mem_ball_self one_pos⟩
  hasSmoothBoundary := by
    refine Manifold.HasSmoothBoundary.intro isOpen_ball fun p hp => ⟨univ, fun x => ‖x‖ ^ 2 - 1, ?_⟩
    have hp1 : ‖p‖ = 1 := by simpa using frontier_ball_subset_sphere hp
    have hcd : ContDiff ℝ (⊤ : ℕ∞) fun x : E d => ‖x‖ ^ 2 - 1 :=
      (contDiff_norm_sq ℝ).sub contDiff_const
    exact
      { isOpen := isOpen_univ
        mem := mem_univ p
        contMDiffOn := (contMDiff_iff_contDiff.2 hcd).contMDiffOn
        apply_eq_zero := by simp [hp1]
        mfderiv_ne_zero := by
          rw [mfderiv_eq_fderiv, ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const 1).fderiv]
          intro h
          have h2 := congrArg (fun L => L p) h
          change (2 • innerSL ℝ p) p = (0 : ℝ) at h2
          simp [hp1] at h2
        mem_iff := fun x _ => by
          rw [mem_ball_zero_iff, sub_neg, sq_lt_one_iff₀ (norm_nonneg x)] }

private lemma volume_ball_ne_top (d : ℕ) : volume (ball (0 : E d) 1) ≠ ∞ :=
  measure_ball_lt_top.ne

private lemma volume_ball_ne_zero (d : ℕ) : volume (ball (0 : E d) 1) ≠ 0 :=
  (measure_ball_pos volume 0 one_pos).ne'

/-! ### Admissible diffusivities -/

example (Ω : Set (E 2)) : IsAdmissibleDiffusivity Ω (fun _ => 1) 1 :=
  ⟨one_pos, memLp_top_const 1, ae_of_all _ fun _ => le_rfl⟩

open scoped Classical in
/-- Grey/white matter diffusivity: `D = D_w` on the white-matter set `S`, `D = D_g` elsewhere,
admissible with `d₀ = min D_g D_w`. -/
example (Ω S : Set (E 3)) (hS : MeasurableSet S) {Dg Dw : ℝ} (hg : 0 < Dg) (hw : 0 < Dw) :
    IsAdmissibleDiffusivity Ω (fun x => if x ∈ S then Dw else Dg) (min Dg Dw) := by
  refine ⟨lt_min hg hw, ?_, ae_of_all _ fun x => ?_⟩
  · refine memLp_top_of_bound
      (Measurable.ite hS measurable_const measurable_const).aestronglyMeasurable (max Dg Dw)
      (ae_of_all _ fun x => ?_)
    split_ifs <;> simp [abs_of_pos, hg, hw]
  · split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _

/-! ### Weak solutions: logistic, constant, and an adjoint state -/

/-- The logistic profile `c e^{ρ t} / (1 − c + c e^{ρ t})`. -/
private noncomputable def logistic (ρ c t : ℝ) : ℝ :=
  c * Real.exp (ρ * t) / (1 - c + c * Real.exp (ρ * t))

private lemma logistic_den_pos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ρ t : ℝ) :
    0 < 1 - c + c * Real.exp (ρ * t) := by
  rcases eq_or_lt_of_le hc1 with rfl | h
  · simpa using Real.exp_pos (ρ * t)
  · nlinarith [mul_nonneg hc0 (Real.exp_pos (ρ * t)).le]

private lemma hasDerivAt_logistic {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ρ t : ℝ) :
    HasDerivAt (logistic ρ c) (ρ * logistic ρ c t * (1 - logistic ρ c t)) t := by
  have hden := logistic_den_pos hc0 hc1 ρ t
  have he : HasDerivAt (fun s => Real.exp (ρ * s)) (Real.exp (ρ * t) * ρ) t := by
    simpa using ((hasDerivAt_id t).const_mul ρ).exp
  have h := (he.const_mul c).div ((he.const_mul c).const_add (1 - c)) hden.ne'
  have hfun : logistic ρ c = fun s => c * Real.exp (ρ * s) / (1 - c + c * Real.exp (ρ * s)) := rfl
  rw [hfun]
  convert h using 1
  beta_reduce
  field_simp

/-- The spatially homogeneous logistic curve `u(t) = e^t / (1 + e^t)`, started at `u₀ = 1/2`,
is a weak solution of the Fisher–KPP model with constant growth rate `a ≡ 1` on the unit disc, for
any diffusivity. -/
example (D : E 2 → ℝ) :
    IsFisherKPPWeakSolution (ball (0 : E 2) 1) D (fun _ _ => 1) (fun _ => 1 / 2) 1
      (fun t _ => logistic 1 (1 / 2) t) := by
  have hc : Continuous (logistic 1 (1 / 2)) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_logistic (by norm_num) (by norm_num) 1 t).continuousAt
  refine isNeumannWeakSolution_of_spaceHomogeneous measurableSet_ball (volume_ball_ne_top 2)
    one_pos (f' := fun t => 1 * logistic 1 (1 / 2) t * (1 - logistic 1 (1 / 2) t))
    (fun t => hasDerivAt_logistic (by norm_num) (by norm_num) 1 t)
    ((continuous_const.mul hc).mul (continuous_const.sub hc)) (fun t _ x _ => rfl)
    (fun x _ => ?_)
  norm_num [logistic]

/-- The logistic witness is not constant: it grows. -/
example : 1 / 2 < logistic 1 (1 / 2) 1 := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  rw [logistic, lt_div_iff₀ (logistic_den_pos (by norm_num) (by norm_num) 1 1)]
  nlinarith

/-- With no tumour at the start, `u ≡ 0` solves the model under every dose, with tumour burden
`0`. -/
example (D : E 2 → ℝ) (ρ : ℝ) (R : ℝ → E 2 → ℝ) :
    IsFisherKPPWeakSolution (ball (0 : E 2) 1) D (fun t x => ρ - R t x) (fun _ => 0) 1
      (fun _ _ => 0) ∧ tumourBurden (ball (0 : E 2) 1) 1 (fun _ _ => 0) = 0 :=
  ⟨isFisherKPPWeakSolution_const measurableSet_ball (volume_ball_ne_top 2) D _ one_pos
    (Or.inl rfl), by simp [tumourBurden]⟩

/-- `u ≡ 1` (full carrying capacity) is a weak solution for a growth rate of either sign. -/
example (D : E 3 → ℝ) :
    IsFisherKPPWeakSolution (ball (0 : E 3) 1) D (fun t _ => Real.sin t) (fun _ => 1) 2
      (fun _ _ => 1) :=
  isFisherKPPWeakSolution_const measurableSet_ball (volume_ball_ne_top 3) D _ two_pos (Or.inr rfl)

/-- An explicit adjoint state: for the state `u ≡ 1/2` the coefficient `(ρ − R)(1 − 2u)` vanishes,
and `Φ(x, t) = T − t` solves `Φ_t + ∇·(D ∇Φ) = −1`, `Φ(·, T) = 0`. -/
example (D : E 2 → ℝ) (ρ T : ℝ) (hT : 0 < T) (R : ℝ → E 2 → ℝ) :
    IsAdjointState (ball (0 : E 2) 1) D ρ R (fun _ _ => 1 / 2) T (fun t _ => T - t) := by
  have h := isNeumannWeakSolution_of_spaceHomogeneous (D := D)
    (F := fun t x w => (ρ - R (T - t) x) * (1 - 2 * (1 / 2 : ℝ)) * w + 1) (u₀ := fun _ => 0)
    measurableSet_ball (volume_ball_ne_top 2) hT (f := fun t => T - (T - t)) (f' := fun _ => 1)
    (fun t => by simpa using ((hasDerivAt_id t).const_sub T).const_sub T) continuous_const
    (fun t _ x _ => by ring) (fun x _ => by ring)
  exact h

/-! ### Log-entropy, admissible doses and the threshold theorem -/

example : LogEntropyFinite (ball (0 : E 2) 1) (fun _ => 1 / 2) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : E 2) 1)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top 2)
  exact ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => by norm_num, integrable_const _⟩

/-- Data of finite log-entropy is admissible `L²` data: the condition includes measurability, so
`u₀ ∈ L²(Ω)` follows from `0 < u₀ < 1` on a domain of finite measure. -/
example (v : E 2 → ℝ) (hv : LogEntropyFinite (ball (0 : E 2) 1) v) :
    MemLp v 2 (volume.restrict (ball (0 : E 2) 1)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : E 2) 1)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top 2)
  refine MemLp.of_bound hv.1 1 (hv.2.1.mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_pos hx.1]
  exact hx.2.le

/-- Data vanishing on a set of positive measure has infinite log-entropy (`|ln 0| = ∞`), even
though Lean's `Real.log 0 = 0`. -/
example : ¬ LogEntropyFinite (ball (0 : E 2) 1) (fun _ => 0) := by
  rintro ⟨-, h, -⟩
  have h0 : ∀ᵐ x ∂(volume.restrict (ball (0 : E 2) 1)), False := h.mono fun x hx => lt_irrefl _ hx.1
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h0
  exact volume_ball_ne_zero 2 h0

/-- A total dose equal to the cap times the volume of the cylinder is admissible. -/
example : ∃ R, IsAdmissibleDose (ball (0 : E 2) 1) 1 1 (volume.real (ball (0 : E 2) 1)) R :=
  (exists_isAdmissibleDose_iff (volume_ball_ne_zero 2) (volume_ball_ne_top 2) one_pos one_pos
    (ENNReal.toReal_pos (volume_ball_ne_zero 2) (volume_ball_ne_top 2))).2
    (by simp [measureReal_def])

/-- A total dose above the cap times the volume of the cylinder is not admissible. -/
example :
    ¬ ∃ R, IsAdmissibleDose (ball (0 : E 2) 1) 1 1 (2 * volume.real (ball (0 : E 2) 1)) R := by
  have hpos : 0 < volume.real (ball (0 : E 2) 1) :=
    ENNReal.toReal_pos (volume_ball_ne_zero 2) (volume_ball_ne_top 2)
  rw [exists_isAdmissibleDose_iff (volume_ball_ne_zero 2) (volume_ball_ne_top 2) one_pos one_pos
    (by positivity)]
  intro h
  simp only [div_one, one_mul] at h
  linarith

example {T M Γ : ℝ} {R : ℝ → E 2 → ℝ} (hR : IsAdmissibleDose (ball (0 : E 2) 1) T M Γ R) :
    ∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ ball (0 : E 2) 1)), |2 - R p.1 p.2| ≤ 2 + M :=
  (growthRate_bounds zero_le_two hR).1

/-- The switching-function bound `−Φ/4 ≤ Φ u (u − 1)` is attained at `u = 1/2`. -/
example (x : E 2) :
    switchingFunction (fun _ _ => 2) (fun _ _ => 1 / 2) 0 x = -2 / 4 ∧
      -2 / 4 ≤ switchingFunction (fun _ _ => 2) (fun _ _ => 1 / 2) 0 x := by
  refine ⟨by norm_num [switchingFunction], ?_⟩
  exact (switchingFunction_bounds (Φ := fun _ _ => (2 : ℝ)) (u := fun _ _ => 1 / 2) (t := 0)
    (x := x) (by norm_num) (by norm_num) (by norm_num)).1

/-- The threshold theorem applies to a minimizer of the zero functional, so its hypotheses hold. -/
example {R : ℝ → E 2 → ℝ}
    (hR : IsAdmissibleDose (ball (0 : E 2) 1) 1 1 (volume.real (ball (0 : E 2) 1)) R) :
    ∃ κ : ℝ, (∀ᵐ p ∂(volume.restrict (Ioo 0 1 ×ˢ ball (0 : E 2) 1)), (0 : ℝ) < κ → R p.1 p.2 = 1) ∧
      (∀ᵐ p ∂(volume.restrict (Ioo 0 1 ×ˢ ball (0 : E 2) 1)), κ < 0 → R p.1 p.2 = 0) ∧
      (volume.restrict (Ioo 0 1 ×ˢ ball (0 : E 2) 1) {_p : ℝ × E 2 | (0 : ℝ) = κ} = 0 →
        ∀ᵐ p ∂(volume.restrict (Ioo 0 1 ×ˢ ball (0 : E 2) 1)), R p.1 p.2 = 0 ∨ R p.1 p.2 = 1) :=
  exists_threshold_of_minimizes (g := fun _ _ => 0) (volume_ball_ne_top 2) hR
    (memLp_top_const 0) (fun R' _ => by simp)

/-! ### Optimal doses -/

/-- The minimality clause of `IsOptimalDose`: for tumour-free initial data `u₀ ≡ 0`, the zero
state is a weak solution for the optimal dose itself (`isFisherKPPWeakSolution_const`), so an
optimal state has tumour burden at most `0`. -/
example (D : E 2 → ℝ) (ρ T M Γ : ℝ) (hT : 0 < T) (R u : ℝ → E 2 → ℝ)
    (h : IsOptimalDose (ball (0 : E 2) 1) D ρ (fun _ => 0) T M Γ R u) :
    tumourBurden (ball (0 : E 2) 1) T u ≤ 0 := by
  have h0 := h.2.2 R (fun _ _ => 0) h.1
    (isFisherKPPWeakSolution_const measurableSet_ball (volume_ball_ne_top 2) D _ hT (Or.inl rfl))
  simpa [tumourBurden] using h0

/-- No pair is optimal when the total dose exceeds the cap times the volume of the cylinder,
`Γ > M T |Ω|`: an optimal dose is admissible, and by (8.3) no dose is then admissible. -/
example (D : E 2 → ℝ) (ρ T M Γ : ℝ) (u₀ : E 2 → ℝ) (hT : 0 < T) (hM : 0 < M)
    (hΓ : M * T * volume.real (ball (0 : E 2) 1) < Γ) (R u : ℝ → E 2 → ℝ) :
    ¬ IsOptimalDose (ball (0 : E 2) 1) D ρ u₀ T M Γ R u := by
  intro h
  have hpos : 0 < volume.real (ball (0 : E 2) 1) :=
    ENNReal.toReal_pos (volume_ball_ne_zero 2) (volume_ball_ne_top 2)
  have hcap : 0 < M * T * volume.real (ball (0 : E 2) 1) := mul_pos (mul_pos hM hT) hpos
  have hle := (exists_isAdmissibleDose_iff (volume_ball_ne_zero 2) (volume_ball_ne_top 2) hT hM
    (hcap.trans hΓ)).1 ⟨R, h.1⟩
  rw [div_le_iff₀ hM] at hle
  nlinarith

end DomainsTest.Biology.CancerGenomics.FisherKPPRadiotherapy
