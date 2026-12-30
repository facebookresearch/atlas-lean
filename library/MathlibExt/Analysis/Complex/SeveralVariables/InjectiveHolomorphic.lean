/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.SeveralVariables.Analytic

/-!
# Injective holomorphic maps in several variables

An injective holomorphic map from an open subset of a finite-dimensional complex normed space to a
space of the same dimension has injective derivative at every point.
-/

public section

open Filter Metric Set
open MathlibExt.SeveralComplexVariables
open scoped Topology

namespace MathlibExt.Analysis.Complex.SeveralVariables

/-! ### Zeros of a function of two variables -/

/-- The zeros of a holomorphic function of one variable that is not identically zero persist under
small changes of a parameter. -/
private theorem exists_zero_near {G : ℂ × ℂ → ℂ} {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hG : DifferentiableOn ℂ G O) {z₁ t₁ : ℂ} (hmem : (z₁, t₁) ∈ O) (h₀ : G (z₁, t₁) = 0)
    (hne : ∃ᶠ z in 𝓝 z₁, G (z, t₁) ≠ 0) {V : Set ℂ} (hV : V ∈ 𝓝 z₁) :
    ∀ᶠ t in 𝓝 t₁, ∃ z ∈ V, (z, t) ∈ O ∧ G (z, t) = 0 := by
  have hslice (t : ℂ) : IsOpen {z | (z, t) ∈ O} := hO.preimage (by fun_prop)
  have hdiff (t : ℂ) : DifferentiableOn ℂ (fun z ↦ G (z, t)) {z | (z, t) ∈ O} :=
    hG.comp (by fun_prop) fun z hz ↦ hz
  -- A small closed disc on which `G (·, t₁)` has no other zero.
  have hev : ∀ᶠ z in 𝓝[≠] z₁, G (z, t₁) ≠ 0 :=
    (((hdiff t₁).analyticOnNhd (hslice t₁) z₁ hmem).eventually_eq_zero_or_eventually_ne_zero
      ).resolve_left fun h ↦ hne (h.mono fun _ h ↦ not_not.2 h)
  have hV' : ∀ᶠ z in 𝓝 z₁, z ∈ V := hV
  have hev' : ∀ᶠ z in 𝓝 z₁, z ∈ V ∧ (z, t₁) ∈ O ∧ (z ≠ z₁ → G (z, t₁) ≠ 0) := by
    filter_upwards [hV', (hslice t₁).mem_nhds hmem, eventually_nhdsWithin_iff.1 hev]
      with z h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev'
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere z₁ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hρ.le) (f := fun z ↦ ‖G (z, t₁)‖)
    (((hdiff t₁).continuousOn.mono fun z hz ↦ (hball (sphere_subset_closedBall hz)).2.1).norm)
  have hm : 0 < ‖G (w, t₁)‖ :=
    norm_pos_iff.2 ((hball (sphere_subset_closedBall hw)).2.2 (ne_of_mem_sphere hw hρ.ne'))
  set m := ‖G (w, t₁)‖ with hm_def
  -- For nearby parameters the function changes by less than `m / 8` on that disc.
  have hnear : ∀ᶠ t in 𝓝 t₁, ∀ z ∈ closedBall z₁ ρ,
      (z, t) ∈ O ∧ ‖G (z, t) - G (z, t₁)‖ < m / 8 := by
    refine (isCompact_closedBall z₁ ρ).eventually_forall_of_forall_eventually
      (P := fun t z ↦ (z, t) ∈ O ∧ ‖G (z, t) - G (z, t₁)‖ < m / 8) fun z hz ↦ ?_
    have hzO : (z, t₁) ∈ O := (hball hz).2.1
    have hc₁ : ContinuousAt (fun p : ℂ × ℂ ↦ G (p.2, p.1)) (t₁, z) :=
      ContinuousAt.comp (f := fun p : ℂ × ℂ ↦ (p.2, p.1)) (g := G)
        (hG.continuousOn.continuousAt (hO.mem_nhds hzO)) (by fun_prop)
    have hc₂ : ContinuousAt (fun p : ℂ × ℂ ↦ G (p.2, t₁)) (t₁, z) :=
      ContinuousAt.comp (f := fun p : ℂ × ℂ ↦ (p.2, t₁)) (g := G)
        (hG.continuousOn.continuousAt (hO.mem_nhds hzO)) (by fun_prop)
    have hc₃ : ContinuousAt (fun p : ℂ × ℂ ↦ ‖G (p.2, p.1) - G (p.2, t₁)‖) (t₁, z) :=
      (hc₁.sub hc₂).norm
    have hc₄ : ContinuousAt (fun p : ℂ × ℂ ↦ (p.2, p.1)) (t₁, z) := by fun_prop
    refine (hc₄.eventually (hO.mem_nhds hzO)).and
      (hc₃.eventually (gt_mem_nhds (by simpa using by positivity)))
  filter_upwards [hnear] with t ht
  have hsub : closedBall z₁ ρ ⊆ {z | (z, t) ∈ O} := fun z hz ↦ (ht z hz).1
  have hz₁ : z₁ ∈ closedBall z₁ ρ := mem_closedBall_self hρ.le
  have h₁ : ‖G (z₁, t)‖ < m / 8 := by simpa [h₀] using (ht z₁ hz₁).2
  have hsph (z : ℂ) (hz : z ∈ sphere z₁ ρ) : m / 2 ≤ ‖G (z, t) - G (z₁, t)‖ := by
    have h₂ := (ht z (sphere_subset_closedBall hz)).2
    have h₃ : m ≤ ‖G (z, t₁)‖ := hmin hz
    have h₄ : ‖G (z, t₁)‖ ≤ ‖G (z, t) - G (z, t₁)‖ + ‖G (z, t) - G (z₁, t)‖ + ‖G (z₁, t)‖ := by
      calc ‖G (z, t₁)‖ = ‖-(G (z, t) - G (z, t₁)) + (G (z, t) - G (z₁, t)) + G (z₁, t)‖ := by
            congr 1; ring
        _ ≤ _ := (norm_add₃_le).trans_eq (by rw [norm_neg])
    linarith
  have hcl : DiffContOnCl ℂ (fun z ↦ G (z, t)) (ball z₁ ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z₁ hρ.ne']
    exact (hdiff t).mono hsub
  have hfreq : ∃ᶠ z in 𝓝 z₁, G (z, t) ≠ G (z₁, t) := by
    -- Otherwise the function would be constant on the disc.
    by_contra hcon
    have hcon' : ∀ᶠ z in 𝓝 z₁, G (z, t) = G (z₁, t) := by
      simpa [Filter.not_frequently] using hcon
    have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (f := fun z ↦ G (z, t)) (g := fun _ ↦ G (z₁, t))
      (((hdiff t).analyticOnNhd (hslice t)).mono hsub) analyticOnNhd_const
      (convex_closedBall z₁ ρ).isPreconnected hz₁ hcon'
    have h₂ := hsph w hw
    have h₃ : G (w, t) = G (z₁, t) := heq (sphere_subset_closedBall hw)
    rw [h₃, sub_self, norm_zero] at h₂
    linarith
  obtain ⟨z, hz, hz'⟩ := hcl.ball_subset_image_closedBall hρ hsph hfreq
    (show (0 : ℂ) ∈ ball (G (z₁, t)) (m / 2 / 2) by
      rw [mem_ball_comm, mem_ball_zero_iff]
      linarith)
  exact ⟨z, (hball hz).1, hsub hz, hz'⟩

/-- The partial derivative in the first variable. -/
private noncomputable def partialFst (G : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ := fderiv ℂ G p (1, 0)

private theorem analyticOnNhd_iterate_partialFst {G : ℂ × ℂ → ℂ} {O : Set (ℂ × ℂ)}
    (hG : AnalyticOnNhd ℂ G O) (k : ℕ) : AnalyticOnNhd ℂ (partialFst^[k] G) O := by
  induction k with
  | zero => exact hG
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun p hp ↦ ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).analyticAt _).comp
      (ih.fderiv p hp)

private theorem iteratedDeriv_eq_iterate_partialFst {G : ℂ × ℂ → ℂ} {O : Set (ℂ × ℂ)}
    (hO : IsOpen O) (hG : AnalyticOnNhd ℂ G O) (k : ℕ) {z t : ℂ} (h : (z, t) ∈ O) :
    iteratedDeriv k (fun s ↦ G (s, t)) z = (partialFst^[k] G) (z, t) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hev : iteratedDeriv k (fun s ↦ G (s, t)) =ᶠ[𝓝 z] fun s ↦ (partialFst^[k] G) (s, t) := by
      filter_upwards [(hO.preimage (show Continuous fun s : ℂ ↦ (s, t) by fun_prop)).mem_nhds h]
        with s hs using ih hs
    rw [hev.deriv_eq]
    have h₁ : HasFDerivAt (partialFst^[k] G) (fderiv ℂ (partialFst^[k] G) (z, t)) (z, t) :=
      (analyticOnNhd_iterate_partialFst hG k _ h).differentiableAt.hasFDerivAt
    have h₂ : HasDerivAt (fun s : ℂ ↦ (s, t)) ((1 : ℂ), (0 : ℂ)) z :=
      (hasDerivAt_id z).prodMk (hasDerivAt_const z t)
    exact (h₁.comp_hasDerivAt z h₂).deriv

/-- A holomorphic function of two variables that vanishes at the origin, but not identically on the
first axis, vanishes on the graph of a holomorphic function near some point arbitrarily close to the
origin. -/
private theorem exists_zero_graph {G : ℂ × ℂ → ℂ} {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hG : AnalyticOnNhd ℂ G O) (hmem : (0, 0) ∈ O) (h₀ : G (0, 0) = 0)
    (hne : ∃ᶠ z in 𝓝 (0 : ℂ), G (z, 0) ≠ 0) :
    ∃ (t₁ : ℂ) (h : ℂ → ℂ), ∀ᶠ t in 𝓝 t₁, DifferentiableAt ℂ h t ∧ (h t, t) ∈ O ∧
      G (h t, t) = 0 := by
  have hslice (t : ℂ) : IsOpen {z | (z, t) ∈ O} := hO.preimage (by fun_prop)
  have hsliceAn (t : ℂ) : AnalyticOnNhd ℂ (fun z ↦ G (z, t)) {z | (z, t) ∈ O} := by
    refine DifferentiableOn.analyticOnNhd (hG.differentiableOn.comp ?_ fun z hz ↦ hz) (hslice t)
    fun_prop
  -- A bidisc in which no slice vanishes identically.
  obtain ⟨ε, hε, δ, hδ, hsub, hslice'⟩ : ∃ ε > 0, ∃ δ > 0, (∀ z ∈ ball (0 : ℂ) ε,
      ∀ t ∈ ball (0 : ℂ) δ, (z, t) ∈ O) ∧ ∀ z ∈ ball (0 : ℂ) ε, ∀ t ∈ ball (0 : ℂ) δ,
        analyticOrderAt (fun s ↦ G (s, t)) z ≠ ⊤ := by
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO _ hmem
    rw [← ball_prod_same] at hεO
    obtain ⟨w, hw, hwε'⟩ := (hne.and_eventually (ball_mem_nhds (0 : ℂ) hε)).exists
    have hwε : w ∈ ball (0 : ℂ) ε := hwε'
    have hwO : (w, (0 : ℂ)) ∈ O := hεO ⟨hwε, mem_ball_self hε⟩
    have hcont : ContinuousAt (fun t : ℂ ↦ G (w, t)) 0 :=
      ContinuousAt.comp (f := fun t : ℂ ↦ (w, t)) (g := G) (hG _ hwO).continuousAt (by fun_prop)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.eventually_ne hw)
    refine ⟨ε, hε, min ε δ, lt_min hε hδ,
      fun z hz t ht ↦ hεO ⟨hz, ball_subset_ball (min_le_left _ _) ht⟩, fun z hz t ht htop ↦ ?_⟩
    have ht' : t ∈ ball (0 : ℂ) ε := ball_subset_ball (min_le_left _ _) ht
    refine hδ' t (ball_subset_ball (min_le_right _ _) ht) ?_
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (f := fun s ↦ G (s, t)) (g := fun _ ↦ (0 : ℂ))
      ((hsliceAn t).mono fun s hs ↦ hεO ⟨hs, ht'⟩) analyticOnNhd_const
      (convex_ball (0 : ℂ) ε).isPreconnected hz (analyticOrderAt_eq_top.1 htop) hwε
  -- Choose a zero of minimal order in the first variable.
  let K : Set ℕ := {k | ∃ z ∈ ball (0 : ℂ) ε, ∃ t ∈ ball (0 : ℂ) δ, G (z, t) = 0 ∧
    analyticOrderAt (fun s ↦ G (s, t)) z = k}
  have hK : K.Nonempty := by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1
      (hslice' 0 (mem_ball_self hε) 0 (mem_ball_self hδ))
    exact ⟨k, 0, mem_ball_self hε, 0, mem_ball_self hδ, h₀, hk.symm⟩
  obtain ⟨z₁, hz₁, t₁, ht₁, hzero, hord⟩ := Nat.sInf_mem hK
  have hmin (z : ℂ) (hz : z ∈ ball (0 : ℂ) ε) (t : ℂ) (ht : t ∈ ball (0 : ℂ) δ)
      (h : G (z, t) = 0) : (sInf K : ℕ) ≤ analyticOrderAt (fun s ↦ G (s, t)) z := by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (hslice' z hz t ht)
    rw [← hk]
    have hmem : k ∈ K := ⟨z, hz, t, ht, h, hk.symm⟩
    exact_mod_cast Nat.sInf_le hmem
  have hmem₁ : (z₁, t₁) ∈ O := hsub z₁ hz₁ t₁ ht₁
  obtain ⟨j, hj⟩ : ∃ j, sInf K = j + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h ↦ ?_
    rw [h] at hord
    exact ((hsliceAn t₁ z₁ hmem₁).analyticOrderAt_ne_zero.2 hzero) hord
  rw [hj] at hord hmin
  -- The derivative of order `j` in the first variable has a simple zero there.
  let E := partialFst^[j] G
  have hE : AnalyticOnNhd ℂ E O := analyticOnNhd_iterate_partialFst hG j
  have hEzero (z : ℂ) (hz : z ∈ ball (0 : ℂ) ε) (t : ℂ) (ht : t ∈ ball (0 : ℂ) δ)
      (h : G (z, t) = 0) : E (z, t) = 0 := by
    have h₁ := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (hsliceAn t z (hsub z hz t ht))).1 (hmin z hz t ht h) j (Nat.lt_succ_self j)
    rwa [iteratedDeriv_eq_iterate_partialFst hO hG j (hsub z hz t ht)] at h₁
  have hE' : partialFst E (z₁, t₁) ≠ 0 := by
    intro h
    have h₁ : ((j + 2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun s ↦ G (s, t₁)) z₁ := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hsliceAn t₁ z₁ hmem₁)]
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
          (hsliceAn t₁ z₁ hmem₁)).1 hord.ge i hi
      · rw [iteratedDeriv_eq_iterate_partialFst hO hG _ hmem₁, Function.iterate_succ_apply']
        exact h
    rw [hord] at h₁
    exact absurd h₁ (by exact_mod_cast (by lia : ¬ j + 2 ≤ j + 1))
  -- Near that point the zeros of the derivative form a graph.
  let Φ : ℂ × ℂ → ℂ × ℂ := fun p ↦ (E p, p.2)
  let A : ℂ × ℂ →L[ℂ] ℂ × ℂ := (fderiv ℂ E (z₁, t₁)).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hA : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have hb : b = 0 := congrArg Prod.snd hab
    subst hb
    have ha : fderiv ℂ E (z₁, t₁) (a, 0) = 0 := congrArg Prod.fst hab
    have ha' : a * partialFst E (z₁, t₁) = 0 := by
      rw [← ha, partialFst, ← smul_eq_mul, ← map_smul]
      simp
    rw [(mul_eq_zero.1 ha').resolve_right hE', Prod.mk_zero_zero]
  let A' : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    (LinearEquiv.ofInjectiveEndo A.toLinearMap hA).toContinuousLinearEquiv
  have hΦ : HasFDerivAt Φ (A' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (z₁, t₁) := by
    have h : HasFDerivAt Φ A (z₁, t₁) :=
      (hE _ hmem₁).differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd
    convert h using 1
    ext <;> rfl
  have hΦ' : ContDiffAt ℂ 1 Φ (z₁, t₁) := (hE _ hmem₁).contDiffAt.prodMk contDiffAt_snd
  have hleft := (hΦ'.hasStrictFDerivAt hΦ one_ne_zero).eventually_left_inverse
  let ψ : ℂ × ℂ → ℂ × ℂ := hΦ'.localInverse hΦ one_ne_zero
  have hΦ₁ : Φ (z₁, t₁) = (0, t₁) := Prod.ext (hEzero z₁ hz₁ t₁ ht₁ hzero) rfl
  have hψ : ∀ᶠ p in 𝓝 ((0 : ℂ), t₁), DifferentiableAt ℂ ψ p := by
    have h : ContDiffAt ℂ 1 ψ (Φ (z₁, t₁)) := hΦ'.to_localInverse hΦ one_ne_zero
    rw [hΦ₁] at h
    exact (h.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt one_ne_zero
  refine ⟨t₁, fun t ↦ (ψ (0, t)).1, ?_⟩
  rw [nhds_prod_eq] at hleft
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 hleft
  have hψ' : ∀ᶠ t in 𝓝 t₁, DifferentiableAt ℂ ψ (0, t) :=
    (show ContinuousAt (fun t : ℂ ↦ ((0 : ℂ), t)) t₁ by fun_prop).eventually hψ
  have hnear := exists_zero_near hO hG.differentiableOn hmem₁ hzero
    (fun hcon ↦ hslice' z₁ hz₁ t₁ ht₁
      (analyticOrderAt_eq_top.2 (hcon.mono fun _ hz ↦ not_not.1 hz)))
    (inter_mem hp (isOpen_ball.mem_nhds hz₁))
  filter_upwards [hψ', hnear, hq, isOpen_ball.mem_nhds ht₁]
    with t h₁ ⟨z, ⟨hz, hzε⟩, hzO, hz₀⟩ hqt htδ
  have h₂ : ψ (0, t) = (z, t) := by
    have h := hpq hz hqt
    have h' : Φ (z, t) = (0, t) := Prod.ext (hEzero z hzε t htδ hz₀) rfl
    rw [← h']
    exact h
  refine ⟨h₁.fst.comp t (by fun_prop), ?_, ?_⟩
  · rw [h₂]; exact hzO
  · rw [h₂]; exact hz₀

/-! ### The derivative of an injective holomorphic map -/

universe u v

/-- Reduction to a level set: if the theorem holds in dimension `n`, then in dimension `n + 1` the
derivative of an injective holomorphic map is injective wherever it does not vanish. -/
private theorem injective_fderiv_of_ne_zero {n : ℕ}
    (ih : ∀ (E : Type u) (F : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F],
      Module.finrank ℂ E = n → Module.finrank ℂ F = n → ∀ (U : Set E), IsOpen U → ∀ f : E → F,
      DifferentiableOn ℂ f U → InjOn f U → ∀ x ∈ U, Function.Injective (fderiv ℂ f x))
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hE : Module.finrank ℂ E = n + 1) (hF : Module.finrank ℂ F = n + 1) {U : Set E}
    (hU : IsOpen U) {f : E → F} (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {x : E}
    (hx : x ∈ U) (hne : fderiv ℂ f x ≠ 0) : Function.Injective (fderiv ℂ f x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  set L := fderiv ℂ f x with hL
  have hfx : HasFDerivAt f L x := (hf.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hfan : AnalyticAt ℂ f x := analyticAt_of_differentiableOn hU hf hx
  -- A linear form `l` on the target whose composition `μ` with the derivative is not zero.
  obtain ⟨v₁, hv₁⟩ := DFunLike.ne_iff.1 hne
  obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℂ) (x := L v₁) (by simpa using hv₁)
  let μ : E →L[ℂ] ℂ := l.comp L
  let v₀ : E := (μ v₁)⁻¹ • v₁
  have hμ : μ v₀ = 1 := by
    rw [map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hl
  -- Straighten the level set of `l ∘ f` through `x`.
  let Θ : E → E := fun y ↦ y + (l (f y) - l (f x) - μ (y - x)) • v₀
  have hΘx : Θ x = x := by simp [Θ]
  have hΘ' : HasFDerivAt Θ ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) x := by
    have h₁ : HasFDerivAt (fun y ↦ l (f y)) μ x := l.hasFDerivAt.comp x hfx
    have h₂ : HasFDerivAt (fun y ↦ μ (y - x)) μ x :=
      (μ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).congr_fderiv (by ext; simp)
    have h₃ := (hasFDerivAt_id (𝕜 := ℂ) x).add (((h₁.sub_const (l (f x))).sub h₂).smul_const v₀)
    refine h₃.congr_fderiv ?_
    ext w
    simp
  have hΘ : ContDiffAt ℂ 1 Θ x := by
    have h₁ : ContDiffAt ℂ 1 (fun y ↦ l (f y)) x := l.contDiff.contDiffAt.comp x hfan.contDiffAt
    have h₂ : ContDiffAt ℂ 1 (fun y ↦ μ (y - x)) x := by fun_prop
    exact contDiffAt_id.add (((h₁.sub contDiffAt_const).sub h₂).smul contDiffAt_const)
  have hstrict := hΘ.hasStrictFDerivAt hΘ' one_ne_zero
  let ψ : E → E := hstrict.localInverse Θ _ x
  have hψx : ψ x = x := by
    have h := hstrict.localInverse_apply_image
    rwa [hΘx] at h
  have hψ' : HasFDerivAt ψ (ContinuousLinearMap.id ℂ E) x := by
    have h := hstrict.to_localInverse.hasFDerivAt
    rw [hΘx] at h
    exact h
  have hψ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ ψ y := by
    have h : ContDiffAt ℂ 1 ψ (Θ x) := hΘ.to_localInverse hΘ' one_ne_zero
    rw [hΘx] at h
    exact (h.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt one_ne_zero
  have hright : ∀ᶠ y in 𝓝 x, Θ (ψ y) = y := by
    have h := hstrict.eventually_right_inverse
    rwa [hΘx] at h
  have hψU : ∀ᶠ y in 𝓝 x, ψ y ∈ U :=
    hψ'.continuousAt.eventually_mem (by rw [hψx]; exact hU.mem_nhds hx)
  -- The restriction of `f` to the level set, in the coordinates given by the kernel of `μ`.
  let E' : Submodule ℂ E := LinearMap.ker μ.toLinearMap
  let F' : Submodule ℂ F := LinearMap.ker l.toLinearMap
  have hlu : l (L v₀) = 1 := hμ
  let P : F →L[ℂ] F' := (ContinuousLinearMap.id ℂ F - l.smulRight (L v₀)).codRestrict F' fun z ↦ by
    simp [F', hlu]
  let φ : E' → E := fun w ↦ ψ (x + w)
  let f' : E' → F' := fun w ↦ P (f (φ w) - f x)
  have hev : ∀ᶠ w in 𝓝 (0 : E'), φ w ∈ U ∧ DifferentiableAt ℂ ψ (x + w) ∧ Θ (φ w) = x + w := by
    have hc : Tendsto (fun w : E' ↦ x + (w : E)) (𝓝 0) (𝓝 x) := by
      have h : ContinuousAt (fun w : E' ↦ x + (w : E)) 0 := by fun_prop
      simpa [ContinuousAt] using h
    exact (hc.eventually hψU).and ((hc.eventually hψ).and (hc.eventually hright))
  obtain ⟨U', hU', hU'o, h0⟩ := _root_.eventually_nhds_iff.1 hev
  have hval (w : E') (hw : w ∈ U') : ((f' w : F') : F) = f (φ w) - f x := by
    have h₁ : μ (Θ (φ w) - x) = l (f (φ w)) - l (f x) := by
      simp only [Θ, map_sub, map_add, map_smul, smul_eq_mul, hμ]
      ring
    have h₂ : μ (w : E) = 0 := w.2
    rw [(hU' w hw).2.2, add_sub_cancel_left, h₂] at h₁
    change f (φ w) - f x - l (f (φ w) - f x) • L v₀ = _
    rw [map_sub, ← h₁, zero_smul, sub_zero]
  have hf'diff : DifferentiableOn ℂ f' U' := fun w hw ↦ by
    obtain ⟨h₁, h₂, -⟩ := hU' w hw
    have h₃ : DifferentiableAt ℂ φ w :=
      DifferentiableAt.comp (g := ψ) (f := fun w : E' ↦ x + (w : E)) w h₂
        (E'.subtypeL.differentiableAt.const_add x)
    have h₄ : DifferentiableAt ℂ (fun w ↦ f (φ w)) w :=
      DifferentiableAt.comp (g := f) (f := φ) w (hf.differentiableAt (hU.mem_nhds h₁)) h₃
    exact (P.differentiableAt.comp w (h₄.sub_const (f x))).differentiableWithinAt
  have hf'inj : InjOn f' U' := fun w hw w' hw' h ↦ by
    have h₁ : f (φ w) - f x = f (φ w') - f x := by rw [← hval w hw, ← hval w' hw', h]
    have h₂ := hinj (hU' w hw).1 (hU' w' hw').1 (sub_left_injective h₁)
    have h₃ : x + (w : E) = x + (w' : E) := by
      rw [← (hU' w hw).2.2, ← (hU' w' hw').2.2, h₂]
    exact Subtype.ext (add_left_cancel h₃)
  have hE' : Module.finrank ℂ E' = n := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero (f := μ.toLinearMap)
      (fun h ↦ by simpa [hμ] using congr($h v₀))
    exact Nat.succ_injective (h.trans hE)
  have hF' : Module.finrank ℂ F' = n := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero (f := l.toLinearMap)
      (fun h ↦ by simpa [hlu] using congr($h (L v₀)))
    exact Nat.succ_injective (h.trans hF)
  have hinj' := ih E' F' hE' hF' U' hU'o f' hf'diff hf'inj 0 h0
  have hderiv : HasFDerivAt f' (P.comp (L.comp E'.subtypeL)) 0 := by
    have h₁ : HasFDerivAt φ E'.subtypeL 0 := by
      have h₂ : HasFDerivAt (fun w : E' ↦ x + (w : E)) E'.subtypeL 0 :=
        E'.subtypeL.hasFDerivAt.const_add x
      have h₃ : HasFDerivAt ψ (ContinuousLinearMap.id ℂ E) (x + ((0 : E') : E)) := by
        simpa using hψ'
      exact h₃.comp (0 : E') h₂
    have h₄ : φ 0 = x := by simp [φ, hψx]
    have h₅ : HasFDerivAt f L (φ 0) := by rwa [h₄]
    exact P.hasFDerivAt.comp (0 : E') ((h₅.comp (0 : E') h₁).sub_const (f x))
  rw [hderiv.fderiv] at hinj'
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hyE : y ∈ E' := by
    change l (L y) = 0
    rw [hy, map_zero]
  have h₁ : (⟨y, hyE⟩ : E') = 0 := hinj' (by
    change P (L y) = P (L ((0 : E') : E))
    rw [hy]
    simp)
  exact congrArg Subtype.val h₁

/-- In dimension at least two the derivative of an injective holomorphic map does not vanish, if it
is injective wherever it does not vanish. -/
private theorem fderiv_ne_zero_of_two_le {E : Type u} {F : Type v} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (hdim : Module.finrank ℂ E = Module.finrank ℂ F)
    (h₂ : 2 ≤ Module.finrank ℂ E) {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (h : ∀ x ∈ U, fderiv ℂ f x ≠ 0 → Function.Injective (fderiv ℂ f x)) {x : E} (hx : x ∈ U) :
    fderiv ℂ f x ≠ 0 := by
  intro hfx
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hcd : AnalyticOnNhd ℂ f U := analyticOnNhd_of_differentiableOn hU hf
  have hpos : 0 < Module.finrank ℂ E := by lia
  -- The Jacobian determinant of `f`, in fixed bases.
  let e : F ≃L[ℂ] E := (LinearEquiv.ofFinrankEq F E hdim.symm).toContinuousLinearEquiv
  let b := Module.finBasis ℂ E
  let D : E → ℂ := fun y ↦ Matrix.det (Matrix.of fun i j ↦ b.coord i (e (fderiv ℂ f y (b j))))
  have hDval (y : E) : D y =
      LinearMap.det ((e.toLinearEquiv : F →ₗ[ℂ] E) ∘ₗ (fderiv ℂ f y : E →ₗ[ℂ] F)) := by
    rw [← LinearMap.det_toMatrix b]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp [LinearMap.toMatrix_apply]
  have hD : AnalyticOnNhd ℂ D U := by
    refine analyticOnNhd_of_differentiableOn hU ?_
    have hentry (i j : Fin (Module.finrank ℂ E)) :
        DifferentiableOn ℂ (fun y ↦ b.coord i (e (fderiv ℂ f y (b j)))) U := by
      have h₁ : DifferentiableOn ℂ (fun y ↦ fderiv ℂ f y (b j)) U :=
        (hcd.fderiv.differentiableOn).clm_apply (differentiableOn_const _)
      exact ((LinearMap.toContinuousLinearMap (b.coord i)).comp
        (e : F →L[ℂ] E)).differentiable.comp_differentiableOn h₁
    simp only [D, Matrix.det_apply, Matrix.of_apply]
    refine DifferentiableOn.fun_sum fun σ _ ↦ ?_
    refine DifferentiableOn.const_smul ?_ _
    exact (Finset.analyticOnNhd_fun_prod _ fun i _ ↦
      analyticOnNhd_of_differentiableOn hU (hentry (σ i) i)).differentiableOn
  -- The derivative vanishes at the zeros of the determinant.
  have hD₀ (y : E) (hy : y ∈ U) (hDy : D y = 0) : fderiv ℂ f y = 0 := by
    by_contra hne
    rw [hDval] at hDy
    have hinj' : Function.Injective
        ((e.toLinearEquiv : F →ₗ[ℂ] E) ∘ₗ (fderiv ℂ f y : E →ₗ[ℂ] F)) :=
      e.injective.comp (h y hy hne)
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo _ hinj')).ne_zero hDy
  have hDx : D x = 0 := by
    by_contra hne
    have : Nontrivial E := Module.finrank_pos_iff.1 hpos
    rw [hDval, hfx] at hne
    simp [hpos.ne'] at hne
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  -- The determinant is not identically zero near `x`, since `f` is not constant there.
  obtain ⟨y, hy, hDy⟩ : ∃ y ∈ ball x r, D y ≠ 0 := by
    by_contra! hcon
    have : Nontrivial E := Module.finrank_pos_iff.1 hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hconst : ∀ y ∈ ball x r, f y = f x := fun y hy ↦
      isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected (hf.mono hrU)
        (fun z hz ↦ hD₀ z (hrU hz) (hcon z hz)) hy (mem_ball_self hr)
    have hline : {s : ℂ | x + s • v ∈ ball x r} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_ball.preimage (show Continuous fun s : ℂ ↦ x + s • v by fun_prop)).mem_nhds
        (by simpa using hr)
    obtain ⟨s, hs, hs₀⟩ := (inter_mem (mem_nhdsWithin_of_mem_nhds hline)
      (self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)) |> Filter.nonempty_of_mem)
    have h₁ := hinj (hrU hs) hx (hconst _ hs)
    have h₂ : s • v = 0 := by simpa using h₁
    exact (smul_ne_zero hs₀ hv) h₂
  -- Restrict the determinant to the plane through `x` spanned by `y - x` and another direction.
  let v := y - x
  have hv : v ≠ 0 := by
    intro hv
    rw [sub_eq_zero.1 hv, hDx] at hDy
    exact hDy rfl
  obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (show 1 < Module.finrank ℂ E by lia) hv
  rw [LinearIndependent.pair_iff] at hw
  let Λ : ℂ × ℂ → E := fun p ↦ x + p.1 • v + p.2 • w
  have hΛ : Differentiable ℂ Λ := by fun_prop
  have hO : IsOpen (Λ ⁻¹' U) := hU.preimage hΛ.continuous
  have hG : AnalyticOnNhd ℂ (D ∘ Λ) (Λ ⁻¹' U) := analyticOnNhd_of_differentiableOn hO
    (hD.differentiableOn.comp hΛ.differentiableOn fun _ hp ↦ hp)
  have hΛ₀ : Λ (0, 0) = x := by simp [Λ]
  obtain ⟨t₁, g, hg⟩ := exists_zero_graph hO hG (by rw [mem_preimage, hΛ₀]; exact hx)
    (by rw [Function.comp_apply, hΛ₀, hDx]) (by
      intro hcon
      have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hmaps : ∀ s ∈ ball (0 : ℂ) (r / ‖v‖), Λ (s, 0) ∈ ball x r := by
        intro s hs
        rw [mem_ball_zero_iff, lt_div_iff₀ hvpos] at hs
        simpa [Λ, dist_eq_norm, norm_smul] using hs
      have h₁ : (1 : ℂ) ∈ ball (0 : ℂ) (r / ‖v‖) := by
        rw [mem_ball_zero_iff, lt_div_iff₀ hvpos, norm_one, one_mul, ← dist_eq_norm]
        exact hy
      have h₂ : AnalyticOnNhd ℂ (fun s : ℂ ↦ (D ∘ Λ) (s, 0)) (ball (0 : ℂ) (r / ‖v‖)) :=
        analyticOnNhd_of_differentiableOn isOpen_ball
          (hG.differentiableOn.comp (by fun_prop) fun s hs ↦ hrU (hmaps s hs))
      have h₃ := h₂.eqOn_of_preconnected_of_eventuallyEq (g := fun _ ↦ (0 : ℂ))
        analyticOnNhd_const (convex_ball (0 : ℂ) _).isPreconnected
        (mem_ball_self (div_pos hr hvpos)) (hcon.mono fun _ h ↦ not_not.1 h) h₁
      refine hDy ?_
      have h₄ : Λ (1, 0) = y := by simp [Λ, v]
      rw [← h₄]
      exact h₃)
  -- Along the resulting curve the map `f` has zero derivative, so it is constant.
  obtain ⟨δ, hδ, hgδ⟩ := Metric.eventually_nhds_iff_ball.1 hg
  let γ : ℂ → E := fun t ↦ Λ (g t, t)
  have hγ (t : ℂ) (ht : t ∈ ball t₁ δ) : HasDerivAt (f ∘ γ) 0 t := by
    obtain ⟨h₁, h₂, h₃⟩ := hgδ t ht
    have h₄ : DifferentiableAt ℂ γ t :=
      (hΛ _).comp t (h₁.prodMk differentiableAt_id)
    have h₅ : HasFDerivAt f (0 : E →L[ℂ] F) (γ t) := by
      rw [← hD₀ (γ t) h₂ h₃]
      exact (hf.differentiableAt (hU.mem_nhds h₂)).hasFDerivAt
    exact h₅.comp_hasDerivAt t h₄.hasDerivAt
  have ht₂ : t₁ + (δ / 2 : ℝ) ∈ ball t₁ δ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hconst : (f ∘ γ) (t₁ + (δ / 2 : ℝ)) = (f ∘ γ) t₁ :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t₁ δ).isPreconnected
      (fun t ht ↦ (hγ t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hγ t ht).deriv) ht₂ (mem_ball_self hδ)
  have hγeq := hinj (hgδ _ ht₂).2.1 (hgδ _ (mem_ball_self hδ)).2.1 hconst
  have hzero : (g (t₁ + (δ / 2 : ℝ)) - g t₁) • v + ((δ / 2 : ℝ) : ℂ) • w = 0 := by
    have h₁ : x + g (t₁ + (δ / 2 : ℝ)) • v + (t₁ + (δ / 2 : ℝ)) • w = x + g t₁ • v + t₁ • w :=
      hγeq
    rw [← sub_eq_zero] at h₁
    rw [← h₁]
    module
  have h₂ := (hw _ _ hzero).2
  exact (half_pos hδ).ne' (Complex.ofReal_eq_zero.1 h₂)

private theorem fderiv_ne_zero_of_finrank_eq_one {E : Type u} {F : Type v} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (hE : Module.finrank ℂ E = 1) (hF : Module.finrank ℂ F = 1) {U : Set E}
    (hU : IsOpen U) {f : E → F} (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {x : E}
    (hx : x ∈ U) : fderiv ℂ f x ≠ 0 := by
  intro h
  let e : E ≃L[ℂ] ℂ :=
    (LinearEquiv.ofFinrankEq E ℂ (by rw [hE, Module.finrank_self])).toContinuousLinearEquiv
  let e' : F ≃L[ℂ] ℂ :=
    (LinearEquiv.ofFinrankEq F ℂ (by rw [hF, Module.finrank_self])).toContinuousLinearEquiv
  have hU₁ : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hg₁ : DifferentiableOn ℂ (e' ∘ f ∘ e.symm) (e.symm ⁻¹' U) :=
    e'.differentiable.comp_differentiableOn (hf.comp e.symm.differentiableOn fun _ hx ↦ hx)
  have hinj₁ : InjOn (e' ∘ f ∘ e.symm) (e.symm ⁻¹' U) := fun a ha b hb hab ↦
    e.symm.injective (hinj ha hb (e'.injective hab))
  have hx₁ : e x ∈ e.symm ⁻¹' U := by simpa using hx
  refine Complex.deriv_ne_zero_of_injOn hU₁ hg₁ hinj₁ hx₁ ?_
  have h₁ : HasFDerivAt f (0 : E →L[ℂ] F) (e.symm (e x)) := by
    rw [e.symm_apply_apply, ← h]
    exact (hf.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have h₂ : HasDerivAt (fun z ↦ e.symm z) (e.symm 1) (e x) :=
    (e.symm : ℂ →L[ℂ] E).hasDerivAt
  have h₃ := (e' : F →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt (e x) (h₁.comp_hasDerivAt (e x) h₂)
  exact h₃.deriv.trans (by simp)

private theorem injective_fderiv_aux (n : ℕ) : ∀ (E : Type u) (F : Type v) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F], Module.finrank ℂ E = n → Module.finrank ℂ F = n → ∀ (U : Set E),
    IsOpen U → ∀ f : E → F, DifferentiableOn ℂ f U → InjOn f U → ∀ x ∈ U,
    Function.Injective (fderiv ℂ f x) := by
  induction n with
  | zero =>
    intro E F _ _ _ _ _ _ hE _ U _ f _ _ x _
    have : Subsingleton E := Module.finrank_zero_iff.1 hE
    exact Function.injective_of_subsingleton _
  | succ n ih =>
    intro E F _ _ _ _ _ _ hE hF U hU f hf hinj x hx
    have h₁ (y : E) (hy : y ∈ U) (hne : fderiv ℂ f y ≠ 0) : Function.Injective (fderiv ℂ f y) :=
      injective_fderiv_of_ne_zero ih hE hF hU hf hinj hy hne
    refine h₁ x hx ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fderiv_ne_zero_of_finrank_eq_one hE hF hU hf hinj hx
    · exact fderiv_ne_zero_of_two_le (hE.trans hF.symm) (by lia) hU hf hinj h₁ hx

/-- **An injective holomorphic map between spaces of the same dimension has injective derivative.**
Let `E` and `F` be complex normed spaces of the same finite dimension, let `U ⊆ E` be open and let
`f : E → F` be holomorphic and injective on `U`. Then the derivative of `f` at every point of `U` is
injective. -/
theorem injective_fderiv_of_injOn {E : Type u} {F : Type v} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (hdim : Module.finrank ℂ E = Module.finrank ℂ F) {U : Set E}
    (hU : IsOpen U) {f : E → F} (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {x : E}
    (hx : x ∈ U) : Function.Injective (fderiv ℂ f x) :=
  injective_fderiv_aux _ E F rfl hdim.symm U hU f hf hinj x hx

end MathlibExt.Analysis.Complex.SeveralVariables
