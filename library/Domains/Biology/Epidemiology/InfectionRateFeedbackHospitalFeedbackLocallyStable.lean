/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.InfectionRateFeedback
public import Domains.Biology.Epidemiology.InfectionRateFeedbackShiftedExpDelayExistsRootRePos

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.TubeBootstrap

/-!
# Local stability of hospital-based feedback

We prove local asymptotic stability at a nonzero equilibrium under the hospital and ICU
feedback conditions in Galante, Ravazzi, Garetto and Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section V, Theorem 3.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted

open Real Set Filter
open scoped Topology Matrix
open Domains.Biology.Epidemiology.InfectionRateFeedback

open ContinuousLinearMap (proj)
open MathlibExt.Analysis.ODE.LinearizedStability

private abbrev Compartments (ι : Type*) := ι ⊕ (ι ⊕ ι)

private def pack {ι E : Type*} (I H T : ι → E) : Compartments ι → E :=
  Sum.elim I (Sum.elim H T)

private def occupancyIndex {ι : Type*} (icu : Bool) (i : ι) : Compartments ι :=
  if icu then .inr (.inr i) else .inr (.inl i)

private noncomputable def occupancy {ι K : Type*} [Fintype ι] [NontriviallyNormedField K]
    (icu : Bool) : (Compartments ι → K) →L[K] K :=
  ∑ i : ι, proj (occupancyIndex icu i)

private noncomputable def weighted {ι K : Type*} [Fintype ι] [NontriviallyNormedField K]
    (r : ι → K) : (Compartments ι → K) →L[K] K :=
  ∑ i : ι, r i • proj (.inl i)

@[simp] private theorem occupancy_apply {ι K : Type*} [Fintype ι] [NontriviallyNormedField K]
    (icu : Bool) (x : Compartments ι → K) :
    occupancy icu x = ∑ i, x (occupancyIndex icu i) := by
  simp [occupancy]

@[simp] private theorem weighted_apply {ι K : Type*} [Fintype ι] [NontriviallyNormedField K]
    (r : ι → K) (x : Compartments ι → K) :
    weighted r x = ∑ i, r i * x (.inl i) := by
  simp [weighted]

-- The infection block is a rank-one update of the recovery term.
private noncomputable def linearization {ι K : Type*} [Fintype ι] [NontriviallyNormedField K]
    (icu : Bool) (γ φ τ a k : K) (r pIH pHT Is : ι → K) :
    (Compartments ι → K) →L[K] (Compartments ι → K) :=
  ContinuousLinearMap.pi (pack
    (fun i => Is i • (a • weighted r - k • occupancy icu) - γ • proj (.inl i))
    (fun i => (γ * pIH i) • proj (.inl i) - φ • proj (.inr (.inl i)))
    (fun i => (φ * pHT i) • proj (.inr (.inl i)) - τ • proj (.inr (.inr i))))

private theorem linearization_apply {ι K : Type*} [Fintype ι] [NontriviallyNormedField K]
    (icu : Bool) (γ φ τ a k : K) (r pIH pHT Is : ι → K) (v : Compartments ι → K) :
    linearization icu γ φ τ a k r pIH pHT Is v = pack
      (fun i => Is i * (a * weighted r v - k * occupancy icu v) - γ * v (.inl i))
      (fun i => γ * pIH i * v (.inl i) - φ * v (.inr (.inl i)))
      (fun i => φ * pHT i * v (.inr (.inl i)) - τ * v (.inr (.inr i))) := by
  ext j
  rcases j with i | i | i <;> simp [linearization, pack]

private theorem linearization_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (icu : Bool) (γ φ τ a k : ℝ) (r pIH pHT Is : ι → ℝ) :
    (LinearMap.toMatrix' (linearization icu γ φ τ a k r pIH pHT Is).toLinearMap).map
        (algebraMap ℝ ℂ) =
      LinearMap.toMatrix' (linearization icu (γ : ℂ) φ τ a k
        (fun i => (r i : ℂ)) (fun i => (pIH i : ℂ)) (fun i => (pHT i : ℂ))
        (fun i => (Is i : ℂ))).toLinearMap := by
  ext j l
  have hcast (u : ℝ) : algebraMap ℝ ℂ u = (u : ℂ) := rfl
  simp only [Matrix.map_apply, hcast, LinearMap.toMatrix'_apply,
    ContinuousLinearMap.coe_coe, linearization_apply, weighted_apply, occupancy_apply]
  have hsingle (j : Compartments ι) :
      (↑((Pi.single l (1 : ℝ) : Compartments ι → ℝ) j) : ℂ) =
        (Pi.single l (1 : ℂ) : Compartments ι → ℂ) j := by
    simp only [Pi.single_apply]
    split <;> simp
  rcases j with i | i | i <;>
    simp only [pack, Sum.elim_inl, Sum.elim_inr, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_sum, hsingle]

private theorem linearization_hurwitz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {icu : Bool} {γ φ τ k : ℝ} {r pIH pHT Is Hs Ts : ι → ℝ}
    (hγ : 0 < γ) (hφ : 0 < φ) (hτ : 0 < τ) (hk : 0 < k)
    (hI : weightedInfected r Is ≠ 0) (hH : 0 < ∑ i, Hs i) (hT : 0 < ∑ i, Ts i)
    (hHs : ∀ i, γ * pIH i * Is i = φ * Hs i)
    (hTs : ∀ i, φ * pHT i * Hs i = τ * Ts i)
    (hgain : icu = true → (∑ i, Ts i) * k < φ + τ) :
    (LinearMap.toMatrix' (linearization icu γ φ τ (γ / weightedInfected r Is) k
      r pIH pHT Is).toLinearMap).IsHurwitz := by
  intro z hz
  by_contra! hzre
  rw [linearization_map] at hz
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  rw [Matrix.toLin'_toMatrix'] at hv
  have hmode := hv.apply_eq_smul
  change linearization _ _ _ _ _ _ _ _ _ _ v = _ at hmode
  rw [linearization_apply] at hmode
  let w : ℂ := (weightedInfected r Is : ℝ)
  let V := weighted (fun i => (r i : ℂ)) v
  let Q := occupancy icu v
  let b := ((γ : ℂ) / w * V - (k : ℂ) * Q) / (z + γ)
  have hw : w ≠ 0 := by
    dsimp only [w]
    exact_mod_cast hI
  have hadd (u : ℝ) (hu : 0 < u) : z + (u : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at he
    linarith
  have hbEq : (z + γ) * b = (γ : ℂ) / w * V - (k : ℂ) * Q := by
    dsimp only [b]
    field_simp [hadd γ hγ]
  have hvi (i : ι) : v (.inl i) = b * (Is i : ℂ) := by
    have he := congrFun hmode (.inl i)
    change (Is i : ℂ) * (↑(γ / weightedInfected r Is) * V - (k : ℂ) * Q) -
      (γ : ℂ) * v (.inl i) = z * v (.inl i) at he
    push_cast at he
    change (Is i : ℂ) * ((γ : ℂ) / w * V - (k : ℂ) * Q) -
      (γ : ℂ) * v (.inl i) = z * v (.inl i) at he
    apply mul_left_cancel₀ (hadd γ hγ)
    linear_combination -he - (Is i : ℂ) * hbEq
  have hvh (i : ι) : (z + φ) * v (.inr (.inl i)) = (φ : ℂ) * b * (Hs i : ℂ) := by
    have he := congrFun hmode (.inr (.inl i))
    change (γ : ℂ) * (pIH i : ℂ) * v (.inl i) - (φ : ℂ) * v (.inr (.inl i)) =
      z * v (.inr (.inl i)) at he
    have heq : (γ : ℂ) * (pIH i : ℂ) * (Is i : ℂ) = (φ : ℂ) * (Hs i : ℂ) := by
      exact_mod_cast hHs i
    rw [hvi] at he
    linear_combination -he + b * heq
  have hvt (i : ι) : (z + τ) * v (.inr (.inr i)) =
      (φ : ℂ) * (pHT i : ℂ) * v (.inr (.inl i)) := by
    have he := congrFun hmode (.inr (.inr i))
    change (φ : ℂ) * (pHT i : ℂ) * v (.inr (.inl i)) - (τ : ℂ) * v (.inr (.inr i)) =
      z * v (.inr (.inr i)) at he
    linear_combination -he
  have hvt' (i : ι) : (z + φ) * (z + τ) * v (.inr (.inr i)) =
      (φ : ℂ) * (τ : ℂ) * b * (Ts i : ℂ) := by
    have heq : (φ : ℂ) * (pHT i : ℂ) * (Hs i : ℂ) = (τ : ℂ) * (Ts i : ℂ) := by
      exact_mod_cast hTs i
    linear_combination (z + φ) * hvt i + (φ : ℂ) * (pHT i : ℂ) * hvh i +
      (φ : ℂ) * b * heq
  have hb : b ≠ 0 := by
    intro h0
    apply hv.2
    funext j
    rcases j with i | i | i
    · simp [hvi, h0]
    · exact (mul_eq_zero.mp (by simpa [h0] using hvh i)).resolve_left (hadd φ hφ)
    · exact (mul_eq_zero.mp (by simpa [h0] using hvt' i)).resolve_left
        (mul_ne_zero (hadd φ hφ) (hadd τ hτ))
  have hV : V = b * w := by
    simp only [V, weighted_apply, hvi, w, weightedInfected, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hRate : (γ : ℂ) / w * V = (γ : ℂ) * b := by
    rw [hV]
    field_simp [hw]
  rw [hRate] at hbEq
  have hloop : z * b = -(k : ℂ) * Q := by linear_combination hbEq
  cases icu
  · have hsum : (z + φ) * Q = (φ : ℂ) * b * (∑ i, Hs i : ℝ) := by
      simp only [Q, occupancy_apply, occupancyIndex, Bool.false_eq_true, ite_false,
        Complex.ofReal_sum, Finset.mul_sum, hvh]
    have hroot : z ^ 2 + (φ : ℂ) * z + ((φ * k * ∑ i, Hs i : ℝ) : ℂ) = 0 := by
      apply (mul_eq_zero.mp (?_ : b * _ = 0)).resolve_left hb
      push_cast at hsum ⊢
      linear_combination (z + φ) * hloop - (k : ℂ) * hsum
    have hquad := (Polynomial.isHurwitz_monicQuadratic_iff φ (φ * k * ∑ i, Hs i)).2
      ⟨hφ, by positivity⟩
    exact (not_lt_of_ge hzre) (hquad z (by simpa using hroot))
  · have hsum : (z + φ) * (z + τ) * Q = (φ : ℂ) * (τ : ℂ) * b * (∑ i, Ts i : ℝ) := by
      simp only [Q, occupancy_apply, occupancyIndex, ite_true, Complex.ofReal_sum,
        Finset.mul_sum, hvt']
    have hroot : z * (z + φ) * (z + τ) + ((φ * τ * ((∑ i, Ts i) * k) : ℝ) : ℂ) = 0 := by
      apply (mul_eq_zero.mp (?_ : b * _ = 0)).resolve_left hb
      push_cast at hsum ⊢
      linear_combination (z + φ) * (z + τ) * hloop - (k : ℂ) * hsum
    have hbound : φ * τ * ((∑ i, Ts i) * k) < (φ + τ) * (φ * τ) := by
      rw [mul_comm (φ + τ)]
      exact mul_lt_mul_of_pos_left (hgain rfl) (mul_pos hφ hτ)
    exact (not_lt_of_ge hzre) ((icuCharPoly_roots_iff hφ hτ (by positivity)).2 hbound z hroot)

-- Compare a solution given by right derivatives with the decaying trajectory of a
-- Lipschitz extension. A tube about that trajectory keeps both fields equal.
private theorem stable_of_right_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ι → ℝ} {xs : ι → ℝ} {A : Matrix ι ι ℝ}
    (hF : F xs = 0) (hC : ContDiffAt ℝ 1 F xs)
    (hD : HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) xs)
    (hA : A.IsHurwitz) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x : ℝ → ι → ℝ, ContinuousOn x (Ici 0) →
      (∀ t ≥ 0, HasDerivWithinAt x (F (x t)) (Ici t) t) → ‖x 0 - xs‖ ≤ η →
      (∀ t ≥ 0, ‖x t - xs‖ ≤ ε) ∧ Tendsto x atTop (𝓝 xs) := by
  obtain ⟨ρ, hρ, K, G, hG, hFG⟩ := exists_lipschitzWith_eqOn_closedBall hC
  have hGe : G xs = 0 := (hFG (Metric.mem_closedBall_self hρ.le)).symm.trans hF
  have heq : G =ᶠ[𝓝 xs] F := by
    filter_upwards [Metric.closedBall_mem_nhds xs hρ] with y hy using (hFG hy).symm
  obtain ⟨δ, C, α, hδ, hCp, hα, hdec⟩ :=
    globalSolution_decay_of_hasFDerivAt hGe (hD.congr_of_eventuallyEq heq) hA
  let η := min (δ / 2) (min (ρ / (2 * C)) (ε / C))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η ≤ δ / 2 := min_le_left _ _
  have hηρ : η ≤ ρ / (2 * C) := (min_le_right _ _).trans (min_le_left _ _)
  have hηε : η ≤ ε / C := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, fun x hx hxd hx0 => ?_⟩
  obtain ⟨y, ⟨hy0, hyd⟩, -⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => G) 0 (x 0) K (hG.continuous.comp continuous_snd) (fun _ => hG)
  have hsmall : ‖y 0 - xs‖ < δ := by rw [hy0]; linarith
  have hbound (t : ℝ) (ht : 0 ≤ t) :
      ‖y t - xs‖ ≤ C * exp (-(α * t)) * η := by
    refine (hdec y (fun s _ => hyd s) hsmall t ht).trans ?_
    rw [hy0]
    gcongr
  have huniform (t : ℝ) (ht : 0 ≤ t) : ‖y t - xs‖ ≤ C * η := by
    have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα.le ht))
    calc
      ‖y t - xs‖ ≤ C * exp (-(α * t)) * η := hbound t ht
      _ ≤ C * 1 * η := by gcongr
      _ = C * η := by rw [mul_one]
  have hyρ (t : ℝ) (ht : 0 ≤ t) : dist (y t) xs ≤ ρ / 2 := by
    rw [dist_eq_norm]
    have hh := (le_div_iff₀ (mul_pos (by norm_num) hCp)).mp hηρ
    linarith [huniform t ht]
  have hxy (t : ℝ) (ht : 0 ≤ t) : x t = y t := by
    have hboot := MathlibExt.Analysis.ODE.TubeBootstrap.tube_bootstrap
      (v := fun _ => G) (f := y) (g := x) (g' := fun s => F (x s))
      (K := K) (ε := 0) (δ := 0) (margin := ρ / 2) (T := t) le_rfl (by positivity)
      (by simpa [gronwallBound_ε0_δ0] using (show 0 < ρ / 2 by positivity))
      (fun _ _ => hG.lipschitzOnWith)
      (continuous_iff_continuousAt.mpr (fun s => (hyd s).continuousAt)).continuousOn
      (fun s _ => (hyd s).hasDerivWithinAt)
      (hx.mono Icc_subset_Ici_self)
      (fun s hs hxs => by
        have hmem : x s ∈ Metric.closedBall xs ρ := by
          rw [Metric.mem_closedBall] at hxs ⊢
          linarith [dist_triangle (x s) (y s) xs, hyρ s hs.1]
        exact ⟨hxd s hs.1, by rw [hFG hmem, dist_self]⟩)
      (by rw [hy0, dist_self])
    apply dist_eq_zero.mp
    rw [dist_comm]
    exact le_antisymm ((hboot t ⟨ht, le_rfl⟩).2.trans (by simp [gronwallBound_ε0_δ0]))
      dist_nonneg
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [hxy t ht]
    exact (huniform t ht).trans (by
      simpa [mul_comm] using (le_div_iff₀ hCp).mp hηε)
  · apply Metric.tendsto_atTop.mpr
    intro e he
    have hlim : Tendsto (fun t : ℝ => C * exp (-(α * t)) * η) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα))).mul
          (tendsto_const_nhds (x := η))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds he))
    refine ⟨max N 0, fun t ht => ?_⟩
    have ht0 := (le_max_right N 0).trans ht
    rw [hxy t ht0, dist_eq_norm]
    exact (hbound t ht0).trans_lt (hN t ((le_max_left N 0).trans ht))

private theorem controller_range {ρ : ℝ → ℝ} {capacity maximum x c : ℝ}
    (hc : 0 < c) (hρ : ContDiffOn ℝ 1 ρ (Icc 0 capacity))
    (hD : ∀ y ∈ Ioo 0 capacity, c ≤ deriv ρ y)
    (hzero : ρ 0 = 1) (hcap : ρ capacity = maximum) (hx : x ∈ Ioo 0 capacity) :
    ρ x ∈ Ioo 1 maximum := by
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) capacity) hρ.continuousOn
    (by rw [interior_Icc]; exact fun y hy => hc.trans_le (hD y hy))
  have hcapacity := hx.1.le.trans hx.2.le
  have hmem := Ioo_subset_Icc_self hx
  exact ⟨hzero ▸ hmono ⟨le_rfl, hcapacity⟩ hmem hx.1,
    hcap ▸ hmono hmem ⟨hcapacity, le_rfl⟩ hx.2⟩

/-- **Local asymptotic stability of hospital-based feedback (Theorem 3).** Let `σ, γ, φ, τ > 0`,
let the type fractions `f` and activities `r` be nonnegative with `E[r] > 0` and `E[r²] > 0`,
and let `p^{IH}, p^{HT}` take values in `[0, 1]`. Let `ρ_H` be `C¹` on `[0, H_max]` and `ρ_T`
`C¹` on `[0, T_max]`, with `ρ_H 0 = ρ_T 0 = 1`, `ρ_H H_max = ρ_T T_max = ρ_max`, and derivatives
at least some `c > 0` on `(0, H_max)` and `(0, T_max)` (Assumption 1). Let
`(I⋆, H⋆, T⋆)` be an equilibrium of the hospital-controlled model with `Ĩ⋆ ≠ 0` whose totals
satisfy `0 < ∑ H⋆ᵢ < H_max` and `0 < ∑ T⋆ᵢ < T_max`, and suppose either
`ρ_H(∑ H⋆ᵢ) > ρ_T(∑ T⋆ᵢ)`, or `ρ_T(∑ T⋆ᵢ) > ρ_H(∑ H⋆ᵢ)` and
`(∑ T⋆ᵢ) ρ_T'(∑ T⋆ᵢ) γ / R₀ < φ + τ` with `R₀ = basicReproductionNumber σ γ f r`. Then for every
`ε > 0` there is `η > 0` such that every solution whose initial states are within `η` of the
equilibrium in every component stays within `ε` of it in every component for all `t ≥ 0` and
converges to it.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section V, Assumption 1,
Proposition 3 and Theorem 3, Eqs. (13)–(15). -/
public theorem hospitalFeedback_locallyStable {ι : Type*} [Fintype ι] {σ γ φ τ Hmax Tmax ρmax c : ℝ}
    {f r pIH pHT : ι → ℝ} {ρH ρT : ℝ → ℝ} {Is Hs Ts : ι → ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hφ : 0 < φ) (hτ : 0 < τ) (hf : ∀ i, 0 ≤ f i) (hr : ∀ i, 0 ≤ r i)
    (hm : 0 < meanActivity f r) (hm2 : 0 < secondActivityMoment f r)
    (hpIH : ∀ i, pIH i ∈ Icc 0 1) (hpHT : ∀ i, pHT i ∈ Icc 0 1)
    (hρHc : ContDiffOn ℝ 1 ρH (Icc 0 Hmax)) (hρTc : ContDiffOn ℝ 1 ρT (Icc 0 Tmax))
    (hρH0 : ρH 0 = 1) (hρT0 : ρT 0 = 1) (hρHm : ρH Hmax = ρmax) (hρTm : ρT Tmax = ρmax)
    (hc : 0 < c) (hρH' : ∀ x ∈ Ioo 0 Hmax, c ≤ deriv ρH x)
    (hρT' : ∀ x ∈ Ioo 0 Tmax, c ≤ deriv ρT x)
    (heq : IsHospitalEquilibrium σ γ φ τ f r pIH pHT ρH ρT Hmax Tmax ρmax Is Hs Ts)
    (hIs : weightedInfected r Is ≠ 0) (hH : ∑ i, Hs i ∈ Ioo 0 Hmax)
    (hT : ∑ i, Ts i ∈ Ioo 0 Tmax)
    (hcond : ρT (∑ i, Ts i) < ρH (∑ i, Hs i) ∨ (ρH (∑ i, Hs i) < ρT (∑ i, Ts i) ∧
      (∑ i, Ts i) * deriv ρT (∑ i, Ts i) * γ / basicReproductionNumber σ γ f r < φ + τ)) :
    ∀ ε > 0, ∃ η > 0, ∀ I H T : ℝ → ι → ℝ,
      IsHospitalSolution σ γ φ τ f r pIH pHT ρH ρT Hmax Tmax ρmax I H T →
      (∀ i, |I 0 i - Is i| ≤ η ∧ |H 0 i - Hs i| ≤ η ∧ |T 0 i - Ts i| ≤ η) →
      (∀ t, 0 ≤ t → ∀ i, |I t i - Is i| ≤ ε ∧ |H t i - Hs i| ≤ ε ∧ |T t i - Ts i| ≤ ε) ∧
        ∀ i, Tendsto (fun t => I t i) atTop (𝓝 (Is i)) ∧
          Tendsto (fun t => H t i) atTop (𝓝 (Hs i)) ∧ Tendsto (fun t => T t i) atTop (𝓝 (Ts i))
    := by
  classical
  let xs := pack Is Hs Ts
  let R := basicReproductionNumber σ γ f r
  let w := weightedInfected r Is
  let restriction : (Compartments ι → ℝ) → ℝ := fun x =>
    hospitalRestriction ρH ρT Hmax Tmax ρmax (occupancy false x) (occupancy true x)
  have hoccH (x : Compartments ι → ℝ) : occupancy false x = ∑ i, x (.inr (.inl i)) := by
    simp [occupancyIndex]
  have hoccT (x : Compartments ι → ℝ) : occupancy true x = ∑ i, x (.inr (.inr i)) := by
    simp [occupancyIndex]
  have hoccHs : occupancy false xs = ∑ i, Hs i := by rw [hoccH]; rfl
  have hoccTs : occupancy true xs = ∑ i, Ts i := by rw [hoccT]; rfl
  have hR : 0 < R := by unfold R basicReproductionNumber; positivity
  have hρHrange := controller_range hc hρHc hρH' hρH0 hρHm hH
  have hρTrange := controller_range hc hρTc hρT' hρT0 hρTm hT
  have hρrange : restriction xs ∈ Ioo 1 ρmax := by
    dsimp only [restriction]
    rw [hoccHs, hoccTs, hospitalRestriction,
      ite_eq_right (not_or_intro (not_lt_of_ge hH.2.le) (not_lt_of_ge hT.2.le))]
    exact ⟨lt_max_of_lt_left hρHrange.1, max_lt hρHrange.2 hρTrange.2⟩
  have hρne := (zero_lt_one.trans hρrange.1).ne'
  have hρsne :
      hospitalRestriction ρH ρT Hmax Tmax ρmax (∑ i, Hs i) (∑ i, Ts i) ≠ 0 := by
    simpa only [restriction, hoccHs, hoccTs] using hρne
  obtain ⟨hReq, hshape⟩ := heq.restriction_eq hγ.ne' hm.ne' hm2.ne' hρsne hIs
  have hw : 0 < w := by
    by_contra! hw
    have hsum : 0 ≤ ∑ i, f i * r i * pIH i * pHT i := by
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hf i) (hr i)) (hpIH i).1) (hpHT i).1
    apply (not_le_of_gt hT.1)
    rw [heq.icuTotal_eq hγ.ne' hφ.ne' hτ.ne' hm.ne' hm2.ne' hρsne hIs]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hw)
        hsum) hm2.le
  have hRs : restriction xs = R := by simpa only [restriction, hoccHs, hoccTs] using hReq
  have hHbal (i : ι) : γ * pIH i * Is i = φ * Hs i := sub_eq_zero.mp (heq.hospital i)
  have hTbal (i : ι) : φ * pHT i * Hs i = τ * Ts i := sub_eq_zero.mp (heq.icu i)
  have hctrlH : ContDiffAt ℝ 1 ρH (occupancy false xs) := by
    rw [hoccHs]
    exact hρHc.contDiffAt (mem_of_superset (Ioo_mem_nhds hH.1 hH.2) Ioo_subset_Icc_self)
  have hctrlT : ContDiffAt ℝ 1 ρT (occupancy true xs) := by
    rw [hoccTs]
    exact hρTc.contDiffAt (mem_of_superset (Ioo_mem_nhds hT.1 hT.2) Ioo_subset_Icc_self)
  have hcompH : ContinuousAt (fun x => ρH (occupancy false x)) xs :=
    hctrlH.continuousAt.comp (occupancy false).continuous.continuousAt
  have hcompT : ContinuousAt (fun x => ρT (occupancy true x)) xs :=
    hctrlT.continuousAt.comp (occupancy true).continuous.continuousAt
  have hcapH : ∀ᶠ x in 𝓝 xs, occupancy false x < Hmax :=
    (occupancy false).continuous.continuousAt.eventually_lt continuousAt_const
      (by simpa only [hoccHs] using hH.2)
  have hcapT : ∀ᶠ x in 𝓝 xs, occupancy true x < Tmax :=
    (occupancy true).continuous.continuousAt.eventually_lt continuousAt_const
      (by simpa only [hoccTs] using hT.2)
  obtain ⟨icu, ρ, hC, hρ', hrestrict, hgain⟩ :
      ∃ (icu : Bool) (ρ : ℝ → ℝ), ContDiffAt ℝ 1 ρ (occupancy icu xs) ∧
        0 < deriv ρ (occupancy icu xs) ∧
        restriction =ᶠ[𝓝 xs] (fun x => ρ (occupancy icu x)) ∧
        (icu = true → (∑ i, Ts i) * deriv ρ (occupancy icu xs) * γ / R < φ + τ) := by
    rcases hcond with h | ⟨h, hgain⟩
    · refine ⟨false, ρH, hctrlH, ?_, ?_, by simp⟩
      · rw [hoccHs]
        exact hc.trans_le (hρH' _ hH)
      · have hcmp := hcompT.eventually_lt hcompH (by simpa only [hoccHs, hoccTs] using h)
        filter_upwards [hcapH, hcapT, hcmp] with x hxH hxT hx
        dsimp only [restriction, hospitalRestriction]
        rw [ite_eq_right (not_or_intro (not_lt_of_ge hxH.le) (not_lt_of_ge hxT.le)),
          max_eq_left hx.le]
    · refine ⟨true, ρT, hctrlT, ?_, ?_, fun _ => ?_⟩
      · rw [hoccTs]
        exact hc.trans_le (hρT' _ hT)
      · have hcmp := hcompH.eventually_lt hcompT (by simpa only [hoccHs, hoccTs] using h)
        filter_upwards [hcapH, hcapT, hcmp] with x hxH hxT hx
        dsimp only [restriction, hospitalRestriction]
        rw [ite_eq_right (not_or_intro (not_lt_of_ge hxH.le) (not_lt_of_ge hxT.le)),
          max_eq_right hx.le]
      · simpa only [hoccTs, R] using hgain
  have hρR : ρ (occupancy icu xs) = R := hrestrict.eq_of_nhds.symm.trans hRs
  let k := deriv ρ (occupancy icu xs) * γ / R
  have hk : 0 < k := by dsimp [k]; positivity
  let L := linearization icu γ φ τ (γ / w) k r pIH pHT Is
  have hA : (LinearMap.toMatrix' L.toLinearMap).IsHurwitz := by
    refine linearization_hurwitz hγ hφ hτ hk hw.ne' hH.1 hT.1 hHbal hTbal fun hb => ?_
    dsimp only [k]
    simpa only [mul_div_assoc, mul_assoc] using hgain hb
  let F : (Compartments ι → ℝ) → Compartments ι → ℝ := fun x =>
    pack
      (infectionField σ γ f r (restriction x) (fun i => x (.inl i)))
      (hospitalField γ φ pIH (fun i => x (.inl i)) (fun i => x (.inr (.inl i))))
      (icuField φ τ pHT (fun i => x (.inr (.inl i))) (fun i => x (.inr (.inr i))))
  have hFe : F xs = 0 := by
    funext j
    rcases j with i | i | i
    · change infectionField σ γ f r (restriction xs) Is i = 0
      rw [hRs]
      change infectionField σ γ f r (basicReproductionNumber σ γ f r) Is i = 0
      rw [← hReq]
      exact heq.infection i
    · exact heq.hospital i
    · exact heq.icu i
  let W := (γ / w) • weighted r
  let rate := fun x : Compartments ι → ℝ => R / ρ (occupancy icu x) * W x
  let G : (Compartments ι → ℝ) → Compartments ι → ℝ := fun x =>
    pack
      (fun i => Is i * rate x - γ * x (.inl i))
      (fun i => γ * pIH i * x (.inl i) - φ * x (.inr (.inl i)))
      (fun i => φ * pHT i * x (.inr (.inl i)) - τ * x (.inr (.inr i)))
  have hρRne : ρ (occupancy icu xs) ≠ 0 := hρR.trans_ne hR.ne'
  have hden := hC.continuousAt.comp (occupancy icu).continuous.continuousAt
  have hG_eq : F =ᶠ[𝓝 xs] G := by
    have hne : ∀ᶠ x in 𝓝 xs, ρ (occupancy icu x) ≠ 0 :=
      hden.eventually_ne hρRne
    filter_upwards [hrestrict, hne] with x hxe hxne
    funext j
    rcases j with i | i | i
    · simp only [F, G, pack, Sum.elim_inl, infectionField, hxe, rate, W,
        smul_apply, smul_eq_mul, weighted_apply, weightedInfected]
      rw [hshape i]
      dsimp only [R, w, basicReproductionNumber]
      field_simp [hm.ne', hm2.ne', hγ.ne', hIs, hxne]
    · rfl
    · rfl
  have hRateC : ContDiffAt ℝ 1 rate xs := by
    have ho := (occupancy (ι := ι) (K := ℝ) icu).contDiff (n := 1)
    exact (contDiffAt_const.div (hC.comp xs ho.contDiffAt) hρRne).mul W.contDiff.contDiffAt
  have hFC : ContDiffAt ℝ 1 F xs := by
    apply ContDiffAt.congr_of_eventuallyEq _ hG_eq
    apply contDiffAt_pi.mpr
    intro j
    rcases j with i | i | i
    · change ContDiffAt ℝ 1 (fun x => Is i * rate x - γ * x (.inl i)) xs
      fun_prop
    · change ContDiffAt ℝ 1 (fun x : Compartments ι → ℝ =>
        γ * pIH i * x (.inl i) - φ * x (.inr (.inl i))) xs
      fun_prop
    · change ContDiffAt ℝ 1 (fun x : Compartments ι → ℝ =>
        φ * pHT i * x (.inr (.inl i)) - τ * x (.inr (.inr i))) xs
      fun_prop
  have hW : W xs = γ := by
    change γ / w * weighted r xs = γ
    rw [show weighted r xs = w by simp [w, weightedInfected, xs, pack]]
    exact div_mul_cancel₀ γ hIs
  have hρD : HasDerivAt ρ (deriv ρ (occupancy icu xs)) (occupancy icu xs) :=
    (hC.differentiableAt (by norm_num)).hasDerivAt
  have hrecip : HasDerivAt (fun u => R / ρ u)
      (- (deriv ρ (occupancy icu xs)) / R) (occupancy icu xs) := by
    convert (hasDerivAt_const (occupancy icu xs) R).fun_div hρD hρRne using 1
    rw [hρR]
    field_simp
    ring
  have hRateD : HasFDerivAt rate (W - k • occupancy icu) xs := by
    have hOccD : HasFDerivAt (⇑(occupancy icu)) (occupancy icu) xs :=
      (occupancy (ι := ι) (K := ℝ) icu).hasFDerivAt
    have h := (hrecip.comp_hasFDerivAt xs hOccD).mul W.hasFDerivAt
    convert h using 1
    · rfl
    · ext v
      change W v - k * occupancy icu v =
        (R / ρ (occupancy icu xs)) * W v +
          W xs * (-deriv ρ (occupancy icu xs) / R * occupancy icu v)
      rw [hρR, div_self hR.ne', one_mul, hW]
      dsimp only [k]
      ring
  have hFD : HasFDerivAt F L xs := by
    apply HasFDerivAt.congr_of_eventuallyEq _ hG_eq
    apply hasFDerivAt_pi''
    intro j
    rcases j with i | i | i
    · exact (hRateD.const_mul (Is i)).sub ((hasFDerivAt_apply (.inl i) xs).const_mul γ)
    · exact ((hasFDerivAt_apply (.inl i) xs).const_mul (γ * pIH i)).sub
        ((hasFDerivAt_apply (.inr (.inl i)) xs).const_mul φ)
    · exact ((hasFDerivAt_apply (.inr (.inl i)) xs).const_mul (φ * pHT i)).sub
        ((hasFDerivAt_apply (.inr (.inr i)) xs).const_mul τ)
  have hJ : HasFDerivAt F
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (LinearMap.toMatrix' L.toLinearMap))) xs := by
    rw [Matrix.toLin'_toMatrix']
    exact hFD
  intro ε hε
  obtain ⟨η, hη, hstab⟩ := stable_of_right_deriv hFe hFC hJ hA hε
  refine ⟨η, hη, fun I H T hsol h0 => ?_⟩
  let x := fun t => pack (I t) (H t) (T t)
  have hx : ContinuousOn x (Ici 0) := continuousOn_pi.mpr fun j => by
    rcases j with i | i | i
    · exact (hsol.continuousOn i).1
    · exact (hsol.continuousOn i).2.1
    · exact (hsol.continuousOn i).2.2
  have hxd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt x (F (x t)) (Ici t) t := by
    apply hasDerivWithinAt_pi.mpr
    intro j
    rcases j with i | i | i
    · simpa only [F, restriction, hoccH, hoccT, x, pack, Sum.elim_inl, Sum.elim_inr]
        using hsol.infection t ht i
    · exact hsol.hospital t ht i
    · exact hsol.icu t ht i
  have hx0 : ‖x 0 - xs‖ ≤ η := (pi_norm_le_iff_of_nonneg hη.le).mpr fun j => by
    rcases j with i | i | i
    · simpa only [Pi.sub_apply, Real.norm_eq_abs, x, xs, pack, Sum.elim_inl, Sum.elim_inr]
        using (h0 i).1
    · simpa only [Pi.sub_apply, Real.norm_eq_abs, x, xs, pack, Sum.elim_inl, Sum.elim_inr]
        using (h0 i).2.1
    · simpa only [Pi.sub_apply, Real.norm_eq_abs, x, xs, pack, Sum.elim_inl, Sum.elim_inr]
        using (h0 i).2.2
  obtain ⟨hclose, hlim⟩ := hstab x hx hxd hx0
  refine ⟨fun t ht i => ?_, fun i => ?_⟩
  · have h := (pi_norm_le_iff_of_nonneg hε.le).mp (hclose t ht)
    exact ⟨by simpa only [Pi.sub_apply, Real.norm_eq_abs, x, xs, pack, Sum.elim_inl, Sum.elim_inr]
          using h (.inl i),
      by simpa only [Pi.sub_apply, Real.norm_eq_abs, x, xs, pack, Sum.elim_inl, Sum.elim_inr]
          using h (.inr (.inl i)),
      by simpa only [Pi.sub_apply, Real.norm_eq_abs, x, xs, pack, Sum.elim_inl, Sum.elim_inr]
          using h (.inr (.inr i))⟩
  · have h := tendsto_pi_nhds.mp hlim
    exact ⟨h (.inl i), h (.inr (.inl i)), h (.inr (.inr i))⟩

end WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted
