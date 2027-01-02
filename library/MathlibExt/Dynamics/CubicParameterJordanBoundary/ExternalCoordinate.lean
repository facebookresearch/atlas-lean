/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Infinity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic
import Mathlib.Topology.Separation.Connected
import MathlibExt.Analysis.Complex.Hurwitz
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.NormalFamilies

/-!
# Holomorphic continuation at infinity
-/

@[expose] public section

/-!
## The largest disc of the inverse coordinate at infinity
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

theorem finite_fiber_inf (lam y : ℂ) : {w | y * (1 + lam * w) = w ^ 3}.Finite := by
  have h0 : (Polynomial.X ^ 3 - Polynomial.C (y * lam) * Polynomial.X - Polynomial.C y) ≠ 0 := by
    intro h
    have h1 := congrArg (Polynomial.eval 0) h
    have h2 := congrArg (Polynomial.eval 1) h
    have h3 := congrArg (Polynomial.eval (-1)) h
    have h4 := congrArg (Polynomial.eval 2) h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_zero] at h1 h2 h3 h4
    have h5 : (6 : ℂ) = 0 := by linear_combination h4 - 2 * h2 + h1
    norm_num at h5
  refine (Polynomial.finite_setOfPred_isRoot h0).subset fun w hw => ?_
  simp only [mem_ofPred_eq] at hw
  simp only [mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  linear_combination -hw

/- Escaping points stay away from the origin. -/
theorem norm_inv_le_of_escSet {lam z : ℂ} (h : z ∈ escSet lam) : ‖z⁻¹‖ ≤ 4 * (‖lam‖ + 1) := by
  obtain ⟨n, hn⟩ := h
  have h1 : (lam, z) ∉ trap := fun ht => by
    have h2 := (iterate_mem_trap ht n).1.1
    simp only at h2
    linarith [norm_nonneg lam]
  have hl := norm_nonneg lam
  rcases eq_or_ne z 0 with rfl | hz
  · rw [inv_zero, norm_zero]; positivity
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [norm_inv, inv_le_comm₀ hzp (by positivity)]
  by_contra h2
  push Not at h2
  rw [lt_inv_comm₀ hzp (by positivity)] at h2
  have h3 : ‖z‖ * (4 * (‖lam‖ + 1)) < 1 := by
    have := mul_lt_mul_of_pos_left h2 hzp
    rwa [mul_inv_cancel₀ hzp.ne'] at this
  exact h1 ⟨by simp only; nlinarith, by simp only; nlinarith⟩

namespace IsInfCoord

variable {lam : ℂ} {r : ℝ} {X : ℂ → ℂ}

theorem norm_le (h : IsInfCoord lam r X) (hr0 : 0 < r) (hr : r ≤ 1) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) r) : ‖X u‖ ≤ 4 * (‖lam‖ + 1) := by
  rcases eq_or_ne u 0 with rfl | h0
  · rw [h.zero, norm_zero]; positivity
  · have := norm_inv_le_of_escSet (h.mem_escSet hr0 hr hu h0)
    rwa [inv_inv] at this

/- The inverse coordinate has a nonzero limit at each boundary point of its disc. -/
theorem exists_limit (h : IsInfCoord lam r X) (hr0 : 0 < r) (hr : r < 1) {u₀ : ℂ}
    (hu₀ : u₀ ∈ sphere (0 : ℂ) r) :
    ∃ w, w ≠ 0 ∧ Tendsto X (𝓝[ball 0 r] u₀) (𝓝 w) ∧ cub lam w⁻¹ = (X (u₀ ^ 3))⁻¹ := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hn₀ : ‖u₀‖ = r := by simpa using hu₀
  have hu0 : u₀ ≠ 0 := by rintro rfl; rw [norm_zero] at hn₀; linarith
  set G : ℂ → ℂ := fun u => X (r * u) with hG
  have hmul : ∀ u ∈ ball (0 : ℂ) 1, (r : ℂ) * u ∈ ball (0 : ℂ) r := fun u hu => by
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith
  have hc : ContinuousOn G (ball 0 1) := h.diff.continuousOn.comp (by fun_prop) hmul
  have hb : Bornology.IsBounded (G '' ball 0 1) := by
    refine isBounded_iff_forall_norm_le.2 ⟨4 * (‖lam‖ + 1), ?_⟩
    rintro _ ⟨u, hu, rfl⟩; exact h.norm_le hr0 hr.le (hmul u hu)
  set ξ : ℂ := u₀ / r with hξ
  have hξs : ξ ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, hξ, norm_div, hn₀, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0, div_self hr0.ne']
  have hrξ : (r : ℂ) * ξ = u₀ := by rw [hξ]; field_simp
  have hsq : u₀ ^ 3 ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_pow, hn₀]
    calc r ^ 3 < r ^ 1 := pow_lt_pow_right_of_lt_one₀ hr0 hr (by norm_num)
      _ = r := pow_one r
  set y := X (u₀ ^ 3) with hy
  have hy0 : y ≠ 0 := h.ne_zero _ hsq (pow_ne_zero 3 hu0)
  have hlim : Tendsto (fun u => X ((r * u) ^ 3)) (𝓝[ball 0 1] ξ) (𝓝 y) := by
    have h1 : Tendsto (fun u : ℂ => (r * u) ^ 3) (𝓝 ξ) (𝓝 (u₀ ^ 3)) := by
      have : Continuous fun u : ℂ => ((r : ℂ) * u) ^ 3 := by fun_prop
      simpa [hrξ] using this.tendsto ξ
    exact ((h.hasDerivAt hsq).continuousAt.tendsto.comp h1).mono_left nhdsWithin_le_nhds
  have hsub : clusterAt G ξ ⊆ {w | y * (1 + lam * w) = w ^ 3} := fun w hw => by
    -- pass to the limit in the polynomial equation
    have h1 : Tendsto (fun u => (G u) ^ 3 - y * (1 + lam * G u)) (𝓝[ball 0 1] ξ) (𝓝 0) := by
      have h2 : ∀ᶠ u in 𝓝[ball 0 1] ξ, (G u) ^ 3 - y * (1 + lam * G u) =
          (X ((r * u) ^ 3) - y) * (1 + lam * G u) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        rw [← h.poly_eq hr.le (hmul u hu)]; ring
      have h3 : Tendsto (fun u => (X ((r * u) ^ 3) - y) * (1 + lam * G u)) (𝓝[ball 0 1] ξ)
          (𝓝 0) := by
        have h4 := hlim.sub_const y
        rw [sub_self] at h4
        refine h4.zero_mul_isBoundedUnder_le ?_
        refine isBoundedUnder_of_eventually_le (a := 1 + ‖lam‖ * (4 * (‖lam‖ + 1))) ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul]
        gcongr
        exact h.norm_le hr0 hr.le (hmul u hu)
      exact h3.congr' (h2.mono fun u hu => hu.symm)
    have h2 := eq_of_mem_clusterAt (F := fun w => w ^ 3 - y * (1 + lam * w)) hw (by fun_prop) h1
    exact (sub_eq_zero.1 h2).symm
  obtain ⟨w, hw⟩ := clusterAt_nonempty hb hξs
  have hss : (clusterAt G ξ).Subsingleton := by
    by_contra hcon
    exact (isPreconnected_clusterAt hc hb).infinite_of_nontrivial (Set.not_subsingleton_iff.1 hcon)
      ((finite_fiber_inf _ _).subset hsub)
  have h3 := tendsto_of_clusterAt_subset hb (hss.eq_singleton_of_mem hw).le
  have hwe : y * (1 + lam * w) = w ^ 3 := hsub hw
  have hw0 : w ≠ 0 := by
    rintro rfl; apply hy0; simpa using hwe
  refine ⟨w, hw0, ?_, ?_⟩
  · have h4 : Tendsto (fun u : ℂ => u / r) (𝓝[ball 0 r] u₀) (𝓝[ball 0 1] ξ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_id.div_const (r : ℂ)).tendsto u₀).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        rw [mem_ball_zero_iff] at hu ⊢
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_lt_one hr0]
        exact hu
    refine (h3.comp h4).congr fun u => ?_
    simp only [hG, Function.comp]
    congr 1; field_simp
  · have h5 : 1 + lam * w ≠ 0 := by
      intro h6; rw [h6, mul_zero] at hwe; exact pow_ne_zero 3 hw0 hwe.symm
    unfold cub
    field_simp
    linear_combination hwe

/- A holomorphic branch across a boundary point at which the limit is not the free critical
point. -/
theorem exists_branch (h : IsInfCoord lam r X) (hr0 : 0 < r) (hr : r < 1) {u₀ : ℂ}
    (hu₀ : u₀ ∈ sphere (0 : ℂ) r)
    (hcr : ¬ Tendsto (fun u => (X u)⁻¹) (𝓝[ball 0 r] u₀) (𝓝 (crit lam))) :
    ∃ ε > 0, ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball u₀ ε) ∧
      (∀ u ∈ ball u₀ ε, u ^ 3 ∈ ball (0 : ℂ) r ∧ χ u ≠ 0 ∧ cub lam (χ u)⁻¹ = (X (u ^ 3))⁻¹) ∧
      EqOn χ X (ball u₀ ε ∩ ball 0 r) := by
  obtain ⟨w, hw0, hw, hwe⟩ := h.exists_limit hr0 hr hu₀
  have hn₀ : ‖u₀‖ = r := by simpa using hu₀
  have hu0 : u₀ ≠ 0 := by rintro rfl; rw [norm_zero] at hn₀; linarith
  have hsq : u₀ ^ 3 ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_pow, hn₀]
    calc r ^ 3 < r ^ 1 := pow_lt_pow_right_of_lt_one₀ hr0 hr (by norm_num)
      _ = r := pow_one r
  have hd : deriv (cub lam) w⁻¹ ≠ 0 := by
    rw [Ne, deriv_cub_eq_zero_iff, not_or]
    refine ⟨inv_ne_zero hw0, fun h1 => hcr (h1 ▸ hw.inv₀ hw0)⟩
  have h1 : HasStrictDerivAt (cub lam) (deriv (cub lam) w⁻¹) w⁻¹ :=
    ((differentiable_cub lam).analyticAt _).hasStrictDerivAt
  let e := (h1.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph (cub lam)
  have hwe' : w⁻¹ ∈ e.source :=
    (h1.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
  set V : Set ℂ := e.source ∩ {0}ᶜ with hV
  have hVo : IsOpen V := e.open_source.inter isOpen_compl_singleton
  have hwV : w⁻¹ ∈ V := ⟨hwe', inv_ne_zero hw0⟩
  have hinj : InjOn (cub lam) V := e.injOn.mono inter_subset_left
  have hO := Complex.isOpen_image_of_injOn hVo (differentiable_cub lam).differentiableOn hinj
  have hX3 : X (u₀ ^ 3) ≠ 0 := h.ne_zero _ hsq (pow_ne_zero 3 hu0)
  have hcs : ContinuousAt (fun u : ℂ => (X (u ^ 3))⁻¹) u₀ :=
    (ContinuousAt.comp (g := X) (f := fun u : ℂ => u ^ 3) (h.hasDerivAt hsq).continuousAt
      (by fun_prop)).inv₀ hX3
  have hn1 : ∀ᶠ u in 𝓝 u₀, (X (u ^ 3))⁻¹ ∈ cub lam '' V :=
    hcs.eventually (hO.mem_nhds ⟨w⁻¹, hwV, hwe⟩)
  have hn2 : ∀ᶠ u in 𝓝 u₀, u ^ 3 ∈ ball (0 : ℂ) r :=
    (by fun_prop : ContinuousAt (fun u : ℂ => u ^ 3) u₀).eventually (isOpen_ball.mem_nhds hsq)
  have hn3 : ∀ᶠ u in 𝓝 u₀, u ∈ ball (0 : ℂ) r → (X u)⁻¹ ∈ V :=
    eventually_nhdsWithin_iff.1 ((hw.inv₀ hw0).eventually (hVo.mem_nhds hwV))
  have hn4 : ∀ᶠ u : ℂ in 𝓝 u₀, u ≠ 0 := isOpen_ne.mem_nhds hu0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hn1.and (hn2.and (hn3.and hn4)))
  set b : ℂ → ℂ := fun u => Function.invFunOn (cub lam) V (X (u ^ 3))⁻¹ with hb
  have hbm : ∀ u ∈ ball u₀ ε, b u ∈ V ∧ cub lam (b u) = (X (u ^ 3))⁻¹ := fun u hu =>
    ⟨Function.invFunOn_mem (hball u hu).1, Function.invFunOn_eq (hball u hu).1⟩
  refine ⟨ε, hε, fun u => (b u)⁻¹, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨⟨x, hx, hxe⟩, h3, -, h5⟩ := hball u hu
    have h4 := Complex.hasDerivAt_invFunOn hVo (differentiable_cub lam).differentiableOn hinj hx
    rw [hxe] at h4
    have h6 : DifferentiableAt ℂ (fun u : ℂ => (X (u ^ 3))⁻¹) u :=
      (DifferentiableAt.comp (g := X) (f := fun u : ℂ => u ^ 3) u (h.hasDerivAt h3).differentiableAt
        (by fun_prop)).inv (h.ne_zero _ h3 (pow_ne_zero 3 h5))
    exact ((DifferentiableAt.comp (g := Function.invFunOn (cub lam) V)
      (f := fun u : ℂ => (X (u ^ 3))⁻¹) u h4.differentiableAt h6).inv
        (hbm u hu).1.2).differentiableWithinAt
  · intro u hu
    exact ⟨(hball u hu).2.1, inv_ne_zero (hbm u hu).1.2, by rw [inv_inv]; exact (hbm u hu).2⟩
  · rintro u ⟨hu, hur⟩
    obtain ⟨-, h3, h4, h5⟩ := hball u hu
    have h6 : b u = (X u)⁻¹ := by
      refine hinj (hbm u hu).1 (h4 hur) ?_
      rw [(hbm u hu).2, h.conj _ hur h5]
    simp only [h6, inv_inv]

/- If the free critical point is not a limit on the boundary circle, the inverse coordinate
extends to a larger disc. -/
theorem exists_extension (h : IsInfCoord lam r X) (hr0 : 0 < r) (hr : r < 1)
    (hcr : ∀ u₀ ∈ sphere (0 : ℂ) r,
      ¬ Tendsto (fun u => (X u)⁻¹) (𝓝[ball 0 r] u₀) (𝓝 (crit lam))) :
    ∃ s, r < s ∧ s ≤ 1 ∧ ∃ Y, IsInfCoord lam s Y := by
  have hbr : ∀ x : sphere (0 : ℂ) r, ∃ ε > 0, ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball x ε) ∧
      (∀ u ∈ ball (x : ℂ) ε, u ^ 3 ∈ ball (0 : ℂ) r ∧ χ u ≠ 0 ∧ cub lam (χ u)⁻¹ = (X (u ^ 3))⁻¹) ∧
      EqOn χ X (ball x ε ∩ ball 0 r) := fun x => h.exists_branch hr0 hr x.2 (hcr x x.2)
  choose ε hε χ₀ hd₀ hc₀ he₀ using hbr
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere (0 : ℂ) r)
    (c := fun x : sphere (0 : ℂ) r => ball (x : ℂ) (ε x)) (fun _ => isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hε _)⟩
  -- branches on discs of the same radius
  have hbr' : ∀ x ∈ sphere (0 : ℂ) r, ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball x δ) ∧
      (∀ u ∈ ball x δ, u ^ 3 ∈ ball (0 : ℂ) r ∧ χ u ≠ 0 ∧ cub lam (χ u)⁻¹ = (X (u ^ 3))⁻¹) ∧
      EqOn χ X (ball x δ ∩ ball 0 r) := fun x hx => by
    obtain ⟨i, hi⟩ := hleb x hx
    exact ⟨χ₀ i, (hd₀ i).mono hi, fun u hu => hc₀ i u (hi hu),
      (he₀ i).mono (inter_subset_inter_left _ hi)⟩
  choose! χ hd hc he using hbr'
  -- the radial projection to the circle
  set π : ℂ → ℂ := fun u => ((r / ‖u‖ : ℝ) : ℂ) * u with hπ
  have hπs : ∀ u : ℂ, u ≠ 0 → π u ∈ sphere (0 : ℂ) r := fun u hu => by
    have : 0 < ‖u‖ := norm_pos_iff.2 hu
    rw [mem_sphere_zero_iff_norm, hπ]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hπd : ∀ u : ℂ, r ≤ ‖u‖ → dist u (π u) = ‖u‖ - r := fun u hu => by
    have h1 : 0 < ‖u‖ := hr0.trans_le hu
    have h2 : u - π u = ((1 - r / ‖u‖ : ℝ) : ℂ) * u := by simp only [hπ]; push_cast; ring
    have h3 : 0 ≤ 1 - r / ‖u‖ := by rw [sub_nonneg, div_le_one h1]; exact hu
    rw [dist_eq_norm, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h3]
    field_simp
  -- two branches agree where both are defined
  have hagree : ∀ x ∈ sphere (0 : ℂ) r, ∀ y ∈ sphere (0 : ℂ) r, dist y x < δ →
      EqOn (χ x) (χ y) (ball x δ ∩ ball y δ) := by
    intro x hx y hy hxy
    have hO : IsOpen (ball x δ ∩ ball y δ) := isOpen_ball.inter isOpen_ball
    have hycl : y ∈ closure (ball (0 : ℂ) r) := by
      rw [closure_ball _ hr0.ne']; exact sphere_subset_closedBall hy
    obtain ⟨z, hz, hzr⟩ := mem_closure_iff.1 hycl _ hO ⟨hxy, mem_ball_self hδ⟩
    refine ((hd x hx).mono inter_subset_left).analyticOnNhd hO
      |>.eqOn_of_preconnected_of_eventuallyEq
        (((hd y hy).mono inter_subset_right).analyticOnNhd hO)
        ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hz ?_
    filter_upwards [hO.mem_nhds hz, isOpen_ball.mem_nhds hzr] with u hu hur
    rw [he x hx ⟨hu.1, hur⟩, he y hy ⟨hu.2, hur⟩]
  classical
  set s : ℝ := min (r + δ / 2) 1 with hs
  have hrs : r < s := lt_min (by linarith) hr
  set Y : ℂ → ℂ := fun u => if ‖u‖ < r then X u else χ (π u) u with hY
  have hin : ∀ u ∈ ball (0 : ℂ) r, Y u = X u := fun u hu => by
    rw [mem_ball_zero_iff] at hu; simp [hY, hu]
  have hprox : ∀ u ∈ ball (0 : ℂ) s, r ≤ ‖u‖ → u ∈ ball (π u) (δ / 2) := fun u hu h1 => by
    rw [mem_ball_zero_iff] at hu
    rw [mem_ball, hπd u h1]
    have := hu.trans_le (min_le_left _ _)
    linarith
  have hne0 : ∀ u : ℂ, r ≤ ‖u‖ → u ≠ 0 := fun u h1 h2 => by
    rw [h2, norm_zero] at h1; linarith
  have hloc : ∀ x ∈ sphere (0 : ℂ) r, ∀ u ∈ ball x (δ / 2), u ∈ ball (0 : ℂ) s →
      Y u = χ x u := by
    intro x hx u hu hus
    by_cases h1 : ‖u‖ < r
    · have h2 : u ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff]
      rw [hin u h2, he x hx ⟨ball_subset_ball (by linarith) hu, h2⟩]
    · have h1' := not_lt.1 h1
      have h3 := hprox u hus h1'
      have h4 := hπs u (hne0 u h1')
      simp only [hY, h1, ite_false]
      refine (hagree x hx _ h4 ?_ ⟨ball_subset_ball (by linarith) hu,
        ball_subset_ball (by linarith) h3⟩).symm
      calc dist (π u) x ≤ dist (π u) u + dist u x := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := by rw [dist_comm]; exact add_lt_add h3 hu
        _ = δ := by ring
  have hs0 : 0 < s := hr0.trans hrs
  refine ⟨s, hrs, min_le_right _ _, Y, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    by_cases h1 : ‖u‖ < r
    · have h2 : u ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff]
      refine DifferentiableAt.differentiableWithinAt ?_
      refine (h.hasDerivAt h2).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h2] with u hu using hin u hu
    · have h1' := not_lt.1 h1
      have h3 := hprox u hu h1'
      have h4 := hπs u (hne0 u h1')
      have h5 : u ∈ ball (π u) δ := ball_subset_ball (by linarith) h3
      refine DifferentiableAt.differentiableWithinAt ?_
      refine ((hd _ h4 u h5).differentiableAt (isOpen_ball.mem_nhds h5)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h3, isOpen_ball.mem_nhds hu] with u hu hu'
      exact hloc _ h4 u hu hu'
  · rw [hin 0 (mem_ball_self hr0), h.zero]
  · rw [← h.deriv_zero]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr0)] with u hu using hin u hu
  · intro u hu hu0
    by_cases h1 : ‖u‖ < r
    · have h2 : u ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff]
      rw [hin u h2]; exact h.ne_zero u h2 hu0
    · have h1' := not_lt.1 h1
      have h3 := hprox u hu h1'
      have h4 := hπs u (hne0 u h1')
      rw [hloc _ h4 u h3 hu]
      exact (hc _ h4 u (ball_subset_ball (by linarith) h3)).2.1
  · intro u hu hu0
    by_cases h1 : ‖u‖ < r
    · have h2 : u ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff]
      rw [hin u h2, hin _ (cube_mem_ball hr.le h2), h.conj u h2 hu0]
    · have h1' := not_lt.1 h1
      have h3 := hprox u hu h1'
      have h4 := hπs u (hne0 u h1')
      obtain ⟨h5, -, h6⟩ := hc _ h4 u (ball_subset_ball (by linarith) h3)
      rw [hin _ h5, hloc _ h4 u h3 hu, h6]

end IsInfCoord

/- The inverse coordinate at infinity extends to the unit disc, or to a disc of radius less than
`1` at a boundary point of which its limit is the free critical point. -/
theorem exists_maximal_inf (lam : ℂ) :
    ∃ R X, 0 < R ∧ R ≤ 1 ∧ IsInfCoord lam R X ∧
      (R = 1 ∨ ∃ u₀ ∈ sphere (0 : ℂ) R,
        Tendsto (fun u => (X u)⁻¹) (𝓝[ball 0 R] u₀) (𝓝 (crit lam))) := by
  classical
  set T : Set ℝ := {r | 0 < r ∧ r ≤ 1 ∧ ∃ X, IsInfCoord lam r X} with hT
  obtain ⟨r₀, X₀, hr₀, hr₀1, h₀⟩ := exists_isInfCoord lam
  have hTne : T.Nonempty := ⟨r₀, hr₀, hr₀1.le, X₀, h₀⟩
  have hTb : BddAbove T := ⟨1, fun x hx => hx.2.1⟩
  set R := sSup T with hR
  have hR0 : 0 < R := hr₀.trans_le (le_csSup hTb ⟨hr₀, hr₀1.le, X₀, h₀⟩)
  have hR1 : R ≤ 1 := csSup_le hTne fun x hx => hx.2.1
  -- glue the coordinates on the discs of radius less than `R`
  have hex : ∀ u ∈ ball (0 : ℂ) R, ∃ r X, 0 < r ∧ r ≤ 1 ∧ u ∈ ball (0 : ℂ) r ∧
      IsInfCoord lam r X := fun u hu => by
    rw [mem_ball_zero_iff] at hu
    obtain ⟨r, ⟨h1, h2, X, h3⟩, h4⟩ := exists_lt_of_lt_csSup hTne hu
    exact ⟨r, X, h1, h2, by rwa [mem_ball_zero_iff], h3⟩
  choose! ρ χ h1 h2 h3 h4 using hex
  have hag : ∀ u ∈ ball (0 : ℂ) R, ∀ r X, 0 < r → IsInfCoord lam r X → u ∈ ball (0 : ℂ) r →
      χ u u = X u := by
    intro u hu r X hr h hur
    have hm : 0 < min (ρ u) r := lt_min (h1 u hu) hr
    refine ((h4 u hu).mono (min_le_left _ _)).eqOn hm (h.mono (min_le_right _ _)) ?_
    rw [mem_ball_zero_iff]
    exact lt_min (by simpa using h3 u hu) (by simpa using hur)
  have hsubR : ∀ u ∈ ball (0 : ℂ) R, ρ u ≤ R := fun u hu =>
    le_csSup hTb ⟨h1 u hu, h2 u hu, _, h4 u hu⟩
  have hloc : ∀ u ∈ ball (0 : ℂ) R, (fun x => χ x x) =ᶠ[𝓝 u] χ u := fun u hu => by
    filter_upwards [isOpen_ball.mem_nhds (h3 u hu)] with x hx
    exact hag x (ball_subset_ball (hsubR u hu) hx) _ _ (h1 u hu) (h4 u hu) hx
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR0
  have hX : IsInfCoord lam R fun x => χ x x := by
    refine ⟨fun u hu => ?_, (h4 0 h00).zero, ?_, fun u hu hu0 => (h4 u hu).ne_zero u (h3 u hu) hu0,
      fun u hu hu0 => ?_⟩
    · exact (((h4 u hu).hasDerivAt (h3 u hu)).differentiableAt.congr_of_eventuallyEq
        (hloc u hu)).differentiableWithinAt
    · rw [(hloc 0 h00).deriv_eq, (h4 0 h00).deriv_zero]
    · have h5 := cube_mem_ball (h2 u hu) (h3 u hu)
      rw [(h4 u hu).conj u (h3 u hu) hu0]
      exact congrArg _ (hag _ (cube_mem_ball hR1 hu) _ _ (h1 u hu) (h4 u hu) h5).symm
  refine ⟨R, _, hR0, hR1, hX, ?_⟩
  rcases hR1.eq_or_lt with h5 | h5
  · exact Or.inl h5
  right
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, hs1, Y, hY⟩ := hX.exists_extension hR0 h5 hcon
  exact absurd (le_csSup hTb ⟨hR0.trans hs, hs1, Y, hY⟩) (not_le.2 hs)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Dependence of the inverse coordinate at infinity on the parameter
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- The radius of the largest disc of the inverse coordinate at infinity. -/
noncomputable def radInf (lam : ℂ) : ℝ := (exists_maximal_inf lam).choose

/- The reciprocal of the inverse Boettcher coordinate at infinity, on its largest disc. -/
noncomputable def chi (lam : ℂ) : ℂ → ℂ := (exists_maximal_inf lam).choose_spec.choose

theorem radInf_chi_spec (lam : ℂ) :
    0 < radInf lam ∧ radInf lam ≤ 1 ∧ IsInfCoord lam (radInf lam) (chi lam) ∧
      (radInf lam = 1 ∨ ∃ u₀ ∈ sphere (0 : ℂ) (radInf lam),
        Tendsto (fun u => (chi lam u)⁻¹) (𝓝[ball 0 (radInf lam)] u₀) (𝓝 (crit lam))) :=
  (exists_maximal_inf lam).choose_spec.choose_spec

theorem radInf_pos (lam : ℂ) : 0 < radInf lam := (radInf_chi_spec lam).1

theorem radInf_le_one (lam : ℂ) : radInf lam ≤ 1 := (radInf_chi_spec lam).2.1

theorem isInfCoord_chi (lam : ℂ) : IsInfCoord lam (radInf lam) (chi lam) :=
  (radInf_chi_spec lam).2.2.1

theorem fiber_critVal {lam w : ℂ} (hw : cub lam w = cub lam (crit lam)) (hne : w ≠ crit lam) :
    w = lam / 3 := by
  have h1 : (w - crit lam) ^ 2 * (w - lam / 3) = 0 := by
    unfold cub crit at hw; unfold crit; linear_combination hw
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)) hne
  · exact sub_eq_zero.1 h2

/- The critical value is not taken at a cube of a point of the disc. -/
theorem IsInfCoord.cube_ne_critValue {lam : ℂ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) {X : ℂ → ℂ}
    (h : IsInfCoord lam r X) {u : ℂ} (hu : u ∈ ball (0 : ℂ) r) (h0 : u ≠ 0) :
    (X (u ^ 3))⁻¹ ≠ cub lam (crit lam) := by
  intro he
  set ω := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) with hω
  have hprim : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hω1 : ω ≠ 1 := hprim.ne_one (by norm_num)
  have hω0 : ω ≠ 0 := hprim.ne_zero (by norm_num)
  have hωn : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one (by norm_num)
  have hn : ω * u ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hu ⊢; rwa [norm_mul, hωn, one_mul]
  have h1 := fiber_critVal ((h.conj u hu h0).trans he) ((h.deriv_ne_zero hr0 hr hu).2 h0)
  have h2 := fiber_critVal ((h.conj _ hn (mul_ne_zero hω0 h0)).trans (by
    rw [mul_pow, hprim.pow_eq_one, one_mul]; exact he))
    ((h.deriv_ne_zero hr0 hr hn).2 (mul_ne_zero hω0 h0))
  have h3 := h.injOn hr0 hr hu hn (inv_injective (h1.trans h2.symm))
  exact hω1 (mul_right_cancel₀ h0 (by rw [one_mul]; exact h3.symm))

theorem isInfCoord_of_tendsto {lam : ℂ} {μ : ℕ → ℂ} (hμ : Tendsto μ atTop (𝓝 lam)) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hG : ∀ k, IsInfCoord (μ k) s (G k))
    (hlim : TendstoLocallyUniformlyOn G g atTop (ball 0 s)) : IsInfCoord lam s g := by
  have hd : ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) (ball 0 s) :=
    Eventually.of_forall fun k => (hG k).diff
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self hs0
  have hgd := hlim.differentiableOn hd isOpen_ball
  have hg0 : g 0 = 0 := tendsto_nhds_unique (hlim.tendsto_at h0)
    (tendsto_const_nhds.congr fun k => (hG k).zero.symm)
  have hg1 : deriv g 0 = 1 := tendsto_nhds_unique ((hlim.deriv hd isOpen_ball).tendsto_at h0)
    (tendsto_const_nhds.congr fun k => (hG k).deriv_zero.symm)
  -- the limit does not vanish off the origin
  have hne : ∀ u ∈ ball (0 : ℂ) s, u ≠ 0 → g u ≠ 0 := by
    set A : Set ℂ := {u | u ∈ ball (0 : ℂ) s ∧ u ≠ 0} with hA
    have hAo : IsOpen A := isOpen_ball.inter isOpen_ne
    have hAb : A ⊆ ball (0 : ℂ) s := fun u hu => hu.1
    have h1 := TendstoLocallyUniformlyOn.eqOn_zero_or_ne_zero (hlim.mono hAb)
      (hd.mono fun k hk => hk.mono hAb) hAo (isPreconnected_punctured_ball s)
      (Eventually.of_forall fun k u hu => (hG k).ne_zero u hu.1 hu.2)
    rcases h1 with h1 | h1
    · exfalso
      have h2 : g =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [ball_mem_nhds (0 : ℂ) hs0] with u hu
        rcases eq_or_ne u 0 with rfl | hu0
        · exact hg0
        · exact h1 ⟨hu, hu0⟩
      rw [h2.deriv_eq, deriv_const] at hg1
      exact zero_ne_one hg1
    · exact fun u hu hu0 => h1 u ⟨hu, hu0⟩
  refine ⟨hgd, hg0, hg1, hne, fun u hu hu0 => ?_⟩
  have h1 : Tendsto (fun k => cub (μ k) (G k u)⁻¹) atTop (𝓝 (cub lam (g u)⁻¹)) :=
    (continuous_uncurry_cub.tendsto (lam, (g u)⁻¹)).comp
      (hμ.prodMk_nhds ((hlim.tendsto_at hu).inv₀ (hne u hu hu0)))
  have h2 := (hlim.tendsto_at (cube_mem_ball hs1 hu)).inv₀
    (hne _ (cube_mem_ball hs1 hu) (pow_ne_zero 3 hu0))
  exact tendsto_nhds_unique h1 (h2.congr fun k => ((hG k).conj u hu hu0).symm)

theorem IsInfCoord.le_radInf {lam : ℂ} {s : ℝ} (hs1 : s ≤ 1) {g : ℂ → ℂ}
    (h : IsInfCoord lam s g) : s ≤ radInf lam := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, -, hX, h1 | ⟨u₀, hu₀, hlim⟩⟩ := radInf_chi_spec lam
  · linarith
  have hs0 : 0 < s := h0.trans hcon
  have hn : ‖u₀‖ = radInf lam := by simpa using hu₀
  have hus : u₀ ∈ ball (0 : ℂ) s := by rw [mem_ball_zero_iff, hn]; exact hcon
  have hu0 : u₀ ≠ 0 := by rintro rfl; rw [norm_zero] at hn; linarith
  have hcl : u₀ ∈ closure (ball (0 : ℂ) (radInf lam)) := by
    rw [closure_ball _ h0.ne']; exact sphere_subset_closedBall hu₀
  have hne : (𝓝[ball (0 : ℂ) (radInf lam)] u₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h2 : Tendsto (fun u => (g u)⁻¹) (𝓝[ball 0 (radInf lam)] u₀) (𝓝 (g u₀)⁻¹) :=
    ((h.hasDerivAt hus).continuousAt.inv₀ (h.ne_zero u₀ hus hu0)).tendsto.mono_left
      nhdsWithin_le_nhds
  have h3 : (fun u => (g u)⁻¹) =ᶠ[𝓝[ball 0 (radInf lam)] u₀] fun u => (chi lam u)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(h.mono hcon.le).eqOn h0 hX hx]
  exact (h.deriv_ne_zero hs0 hs1 hus).2 hu0 (tendsto_nhds_unique (h2.congr' h3) hlim)

/- When the largest disc is not the unit disc, a boundary point of it corresponds to the free
critical point, and its cube to the critical value. -/
theorem exists_critCoordInf {lam : ℂ} (hr : radInf lam < 1) :
    ∃ u₀ ∈ sphere (0 : ℂ) (radInf lam), (chi lam (u₀ ^ 3))⁻¹ = cub lam (crit lam) := by
  obtain ⟨h0, -, hX, h1 | ⟨u₀, hu₀, hlim⟩⟩ := radInf_chi_spec lam
  · linarith
  obtain ⟨w, hw0, hw, hwe⟩ := hX.exists_limit h0 hr hu₀
  have hcl : u₀ ∈ closure (ball (0 : ℂ) (radInf lam)) := by
    rw [closure_ball _ h0.ne']; exact sphere_subset_closedBall hu₀
  have hne : (𝓝[ball (0 : ℂ) (radInf lam)] u₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  rw [tendsto_nhds_unique (hw.inv₀ hw0) hlim] at hwe
  exact ⟨u₀, hu₀, hwe.symm⟩

theorem IsInfCoord.norm_le_mul {lam : ℂ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) {X : ℂ → ℂ}
    (h : IsInfCoord lam r X) {u : ℂ} (hu : u ∈ ball (0 : ℂ) r) :
    ‖X u‖ ≤ 4 * (‖lam‖ + 1) / r * ‖u‖ := by
  have hm : MapsTo X (ball 0 r) (closedBall (X 0) (4 * (‖lam‖ + 1))) := fun x hx => by
    rw [h.zero, mem_closedBall_zero_iff]; exact h.norm_le hr0 hr hx
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball h.diff hm hu
  simpa [h.zero, dist_eq_norm] using this

theorem exists_subseq_tendsto_inf {lam : ℂ} {μ : ℕ → ℂ} (hμ : Tendsto μ atTop (𝓝 lam)) {s : ℝ}
    (hs0 : 0 < s) (hs : ∀ k, s ≤ radInf (μ k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun k => chi (μ (φ k))) (chi lam) atTop (ball 0 s) := by
  have hs1 : s ≤ 1 := (hs 0).trans (radInf_le_one _)
  have hG : ∀ k, IsInfCoord (μ k) s (chi (μ k)) := fun k => (isInfCoord_chi _).mono (hs k)
  obtain ⟨C, hC⟩ := (hμ.norm).bddAbove_range
  have hC' : ∀ k, ‖μ k‖ ≤ C := fun k => hC ⟨k, rfl⟩
  have hC0 : 0 ≤ 4 * (C + 1) := by linarith [norm_nonneg (μ 0), hC' 0]
  obtain ⟨φ, hφ, g, -, hlim⟩ := MathlibExt.Analysis.Complex.NormalFamilies.montel
    (isOpen_ball (x := (0 : ℂ)) (ε := s)) (fun k => chi (μ k)) (fun k => (hG k).diff)
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      isOpen_ball hC0 fun k y hy => by
        have := (hG k).norm_le hs0 hs1 hy
        linarith [hC' k])
  refine ⟨φ, hφ, hlim.congr_right fun x hx => ?_⟩
  have hg : IsInfCoord lam s g := isInfCoord_of_tendsto (hμ.comp hφ.tendsto_atTop) hs0 hs1
    (fun k => hG (φ k)) hlim
  exact hg.eqOn hs0 ((isInfCoord_chi lam).mono (hg.le_radInf hs1)) hx

/- The radius of the largest disc at infinity is lower semicontinuous. -/
theorem eventually_lt_radInf {lam : ℂ} {s : ℝ} (hs : s < radInf lam) :
    ∀ᶠ μ in 𝓝 lam, s < radInf μ := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨μ, hμ, hμs'⟩ := exists_seq_forall_of_frequently hcon
  have hμs : ∀ k, radInf (μ k) ≤ s := fun k => not_lt.1 (hμs' k)
  have hs1 : s < 1 := hs.trans_le (radInf_le_one lam)
  have hvcont : Continuous fun μ : ℂ => cub μ (crit μ) := by simp only [cub_crit]; fun_prop
  choose u hu hue using fun k => exists_critCoordInf ((hμs k).trans_lt hs1)
  have hun : ∀ k, ‖u k‖ = radInf (μ k) := fun k => by simpa using hu k
  have hu3 : ∀ k, u k ^ 3 ∈ ball (0 : ℂ) (radInf (μ k)) := fun k => by
    have h1 := radInf_pos (μ k)
    have h2 := (hμs k).trans_lt hs1
    rw [mem_ball_zero_iff, norm_pow, hun]
    calc radInf (μ k) ^ 3 < radInf (μ k) ^ 1 := pow_lt_pow_right_of_lt_one₀ h1 h2 (by norm_num)
      _ = _ := pow_one _
  have hune : ∀ k, u k ≠ 0 := fun k h0 => by
    have h1 := radInf_pos (μ k)
    rw [← hun k, h0, norm_zero] at h1; exact lt_irrefl _ h1
  -- the radii are bounded below
  obtain ⟨m, hm0, N, hN⟩ : ∃ m > 0, ∃ N, ∀ k ≥ N, m ≤ radInf (μ k) := by
    set C := ‖lam‖ + 1 with hC
    set V := ‖cub lam (crit lam)‖ + 1 with hV
    have hC0 : 0 < C := by positivity
    have hV0 : 0 < V := by positivity
    have e1 : ∀ᶠ k in atTop, ‖μ k‖ < C := hμ.norm.eventually (gt_mem_nhds (by linarith))
    have e2 : ∀ᶠ k in atTop, ‖cub (μ k) (crit (μ k))‖ < V :=
      ((hvcont.tendsto lam).comp hμ).norm.eventually (gt_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and e2)
    refine ⟨min 1 (V⁻¹ / (4 * (C + 1))), by positivity, N, fun k hk => ?_⟩
    obtain ⟨a1, a2⟩ := hN k hk
    have h1 := (isInfCoord_chi (μ k)).norm_le_mul (radInf_pos _) (radInf_le_one _) (hu3 k)
    have hr := radInf_pos (μ k)
    have hr1 := radInf_le_one (μ k)
    have h2 : V⁻¹ < ‖chi (μ k) (u k ^ 3)‖ := by
      have h3 : 0 < ‖chi (μ k) (u k ^ 3)‖ := norm_pos_iff.2
        ((isInfCoord_chi (μ k)).ne_zero _ (hu3 k) (pow_ne_zero 3 (hune k)))
      have h4 := hue k
      rw [← h4, norm_inv] at a2
      exact (inv_lt_comm₀ h3 hV0).1 a2
    rw [norm_pow, hun] at h1
    have h3 : 4 * (‖μ k‖ + 1) / radInf (μ k) * radInf (μ k) ^ 3 =
        4 * (‖μ k‖ + 1) * radInf (μ k) ^ 2 := by field_simp
    rw [h3] at h1
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h4 : radInf (μ k) ^ 2 ≤ radInf (μ k) := by nlinarith
    have h5 : 4 * (‖μ k‖ + 1) * radInf (μ k) ^ 2 ≤ 4 * (C + 1) * radInf (μ k) := by
      gcongr
    linarith
  obtain ⟨ξ, -, φ, hφ, hφt⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (x := fun k => u (k + N)) fun k => by
      rw [mem_closedBall_zero_iff, hun]; exact radInf_le_one _
  set ν : ℕ → ℂ := fun k => μ (φ k + N) with hν
  have hνt : Tendsto ν atTop (𝓝 lam) :=
    hμ.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have hξt : Tendsto (fun k => radInf (ν k)) atTop (𝓝 ‖ξ‖) := hφt.norm.congr fun k => hun _
  have hξs : ‖ξ‖ ≤ s := le_of_tendsto' hξt fun k => hμs _
  have hξm : m ≤ ‖ξ‖ := ge_of_tendsto' hξt fun k => hN _ (by omega)
  have hξ0 : 0 < ‖ξ‖ := by linarith
  have hξ1 : ‖ξ‖ < 1 := by linarith
  have hcube : ‖ξ‖ ^ 3 < ‖ξ‖ := by
    calc ‖ξ‖ ^ 3 < ‖ξ‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ hξ0 hξ1 (by norm_num)
      _ = _ := pow_one _
  obtain ⟨t, ht1, ht2⟩ := exists_between hcube
  have ht0 : 0 < t := (by positivity : (0 : ℝ) ≤ ‖ξ‖ ^ 3).trans_lt ht1
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hξt.eventually (lt_mem_nhds ht2))
  obtain ⟨φ', hφ', hlim⟩ := exists_subseq_tendsto_inf (μ := fun k => ν (k + N'))
    (hνt.comp (tendsto_add_atTop_nat N')) ht0 fun k => (hN' _ (by omega)).le
  have hidx : Tendsto (fun k => φ' k + N') atTop atTop :=
    (tendsto_add_atTop_nat N').comp hφ'.tendsto_atTop
  have hsq : ξ ^ 3 ∈ ball (0 : ℂ) t := by rw [mem_ball_zero_iff, norm_pow]; exact ht1
  have hξr : ξ ∈ ball (0 : ℂ) (radInf lam) := by rw [mem_ball_zero_iff]; linarith
  have hsq' := cube_mem_ball (radInf_le_one lam) hξr
  have hXc : ContinuousAt (chi lam) (ξ ^ 3) := ((isInfCoord_chi lam).hasDerivAt hsq').continuousAt
  have h1 : Tendsto (fun k => chi (ν (φ' k + N')) (u (φ (φ' k + N') + N) ^ 3)) atTop
      (𝓝 (chi lam (ξ ^ 3))) := by
    refine tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball |>.1 hlim
      (closedBall 0 ((‖ξ‖ ^ 3 + t) / 2)) ?_ (isCompact_closedBall _ _) |>.tendsto_comp
        (x := ξ ^ 3) (hXc.continuousWithinAt) ?_
    · exact closedBall_subset_ball (by linarith)
    · refine tendsto_nhdsWithin_iff.2 ⟨((hφt.comp hidx).pow 3), ?_⟩
      have h2 := ((hφt.comp hidx).pow 3).norm.eventually
        (gt_mem_nhds (show ‖ξ ^ 3‖ < (‖ξ‖ ^ 3 + t) / 2 by rw [norm_pow]; linarith))
      filter_upwards [h2] with k hk
      rw [mem_closedBall_zero_iff]; exact hk.le
  have hξne : ξ ≠ 0 := norm_pos_iff.1 hξ0
  have h2 : Tendsto (fun k => (chi (ν (φ' k + N')) (u (φ (φ' k + N') + N) ^ 3))⁻¹) atTop
      (𝓝 (cub lam (crit lam))) :=
    ((hvcont.tendsto lam).comp (hνt.comp hidx)).congr fun k => (hue _).symm
  exact (isInfCoord_chi lam).cube_ne_critValue (radInf_pos lam) (radInf_le_one lam) hξr hξne
    (tendsto_nhds_unique (h1.inv₀ ((isInfCoord_chi lam).ne_zero _ hsq' (pow_ne_zero 3 hξne))) h2)

/- The coordinate at infinity is jointly continuous. -/
theorem continuousAt_uncurry_chi {lam u : ℂ} (hu : ‖u‖ < radInf lam) :
    ContinuousAt (Function.uncurry chi) (lam, u) := by
  obtain ⟨s, hs1, hs2⟩ := exists_between hu
  have hs0 : 0 < s := (norm_nonneg _).trans_lt hs1
  refine tendsto_of_subseq_tendsto fun w hw => ?_
  have hw1 : Tendsto (fun k => (w k).1) atTop (𝓝 lam) := (continuous_fst.tendsto _).comp hw
  have hw2 : Tendsto (fun k => (w k).2) atTop (𝓝 u) := (continuous_snd.tendsto _).comp hw
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hw1.eventually (eventually_lt_radInf hs2))
  obtain ⟨φ, hφ, hlim⟩ := exists_subseq_tendsto_inf (μ := fun k => (w (k + N)).1)
    (hw1.comp (tendsto_add_atTop_nat N)) hs0 fun k => (hN _ (by omega)).le
  refine ⟨fun k => φ k + N, ?_⟩
  have hidx : Tendsto (fun k => φ k + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have hXc : ContinuousAt (chi lam) u :=
    ((isInfCoord_chi lam).hasDerivAt (by rw [mem_ball_zero_iff]; exact hu)).continuousAt
  refine tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball |>.1 hlim
    (closedBall 0 ((‖u‖ + s) / 2)) (closedBall_subset_ball (by linarith))
      (isCompact_closedBall _ _) |>.tendsto_comp (x := u) hXc.continuousWithinAt ?_
  refine tendsto_nhdsWithin_iff.2 ⟨hw2.comp hidx, ?_⟩
  filter_upwards [(hw2.comp hidx).norm.eventually
    (gt_mem_nhds (show ‖u‖ < (‖u‖ + s) / 2 by linarith))] with k hk
  rw [mem_closedBall_zero_iff]; exact hk.le

theorem continuousOn_uncurry_EInf : ContinuousOn (Function.uncurry EInf) domInf :=
  isBDomain_inf.continuousOn_bCoord

theorem differentiableAt_uncurry_EInf {q : ℂ × ℂ} (hq : q ∈ domInf) :
    DifferentiableAt ℂ (Function.uncurry EInf) q := by
  refine differentiableAt_uncurry isBDomain_inf.isOpen continuousOn_uncurry_EInf
    (fun p w h => ?_) (fun p w h => ?_) hq
  · have hV : IsOpen {x : ℂ | (x, w) ∈ domInf} :=
      isBDomain_inf.isOpen.preimage (by fun_prop : Continuous fun x : ℂ => (x, w))
    exact ((isBDomain_inf.differentiableOn_bCoord hV (a := fun x => x) (w := fun _ => w)
      (by fun_prop) (by fun_prop) fun _ hx => hx) p h).differentiableAt (hV.mem_nhds h)
  · exact ((differentiableOn_EInf p) w h).differentiableAt ((isOpen_nearInf p).mem_nhds h)

theorem exists_uniform_inverse_inf (lam : ℂ) :
    ∃ δ > 0, ∀ᶠ μ in 𝓝 lam, δ < radInf μ ∧
      ∀ u ∈ ball (0 : ℂ) δ, (μ, chi μ u) ∈ domInf ∧ EInf μ (chi μ u) = u := by
  have h0 : (lam, chi lam 0) ∈ domInf := by
    rw [(isInfCoord_chi lam).zero]; exact zero_mem_nearInf lam
  have hc : ContinuousAt (fun q : ℂ × ℂ => (q.1, chi q.1 q.2)) (lam, 0) :=
    continuousAt_fst.prodMk (continuousAt_uncurry_chi (by simpa using radInf_pos lam))
  have h1 := hc.eventually (isBDomain_inf.isOpen.mem_nhds h0)
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := h1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  have hrp := radInf_pos lam
  have hδ' : 0 < min δ (radInf lam / 2) := lt_min hδ (by linarith)
  refine ⟨min δ (radInf lam / 2), hδ', ?_⟩
  have hlt : min δ (radInf lam / 2) < radInf lam := (min_le_right _ _).trans_lt (by linarith)
  filter_upwards [hP, eventually_lt_radInf hlt] with μ h2 h4
  have hmem : ∀ u ∈ ball (0 : ℂ) (min δ (radInf lam / 2)), chi μ u ∈ nearInf μ := fun u hu =>
    hPQ h2 (hball u (ball_subset_ball (min_le_left _ _) hu))
  have hX := (isInfCoord_chi μ).mono h4.le
  have hd : DifferentiableOn ℂ (fun u => EInf μ (chi μ u)) (ball 0 (min δ (radInf lam / 2))) :=
    (differentiableOn_EInf μ).comp hX.diff hmem
  have he : EqOn (fun u => EInf μ (chi μ u)) (fun u => u) (ball 0 (min δ (radInf lam / 2))) :=
    (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (differentiableOn_id.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
      (mem_ball_self hδ') (hX.EInf_comp hδ')
  exact ⟨h4, fun u hu => ⟨hmem u hu, he hu⟩⟩

/- The coordinate at infinity is holomorphic in the parameter. -/
theorem differentiableAt_chi_param {lam u : ℂ} (hu : ‖u‖ < radInf lam) :
    DifferentiableAt ℂ (fun μ => chi μ u) lam := by
  rcases eq_or_ne u 0 with rfl | hu0
  · refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun μ => (isInfCoord_chi μ).zero
  obtain ⟨δ, hδ, hev⟩ := exists_uniform_inverse_inf lam
  have hr1 := radInf_le_one lam
  have hX := isInfCoord_chi lam
  have hu1 : ‖u‖ < 1 := hu.trans_le hr1
  obtain ⟨n, hn⟩ := ((tendsto_pow_three_pow hu1).eventually (ball_mem_nhds (0 : ℂ) hδ)).exists
  have hmemb : u ∈ ball (0 : ℂ) (radInf lam) := by rw [mem_ball_zero_iff]; exact hu
  have hun : u ^ 3 ^ n ≠ 0 := pow_ne_zero _ hu0
  -- work with the reciprocal
  set w : ℂ → ℂ := fun μ => (chi μ u)⁻¹ with hw
  have hXu := hX.ne_zero u hmemb hu0
  set F : ℂ × ℂ → ℂ := fun q => EInf q.1 ((cub q.1)^[n] q.2)⁻¹ with hF
  have hit : (cub lam)^[n] (w lam) = (chi lam (u ^ 3 ^ n))⁻¹ := hX.iterate hr1 hmemb hu0 n
  have hXn := hX.ne_zero _ (pow_pow_mem_ball three_ne_zero hr1 hmemb n) hun
  have hFd : DifferentiableAt ℂ F (lam, w lam) := by
    have h1 : DifferentiableAt ℂ (Function.uncurry EInf) (lam, ((cub lam)^[n] (w lam))⁻¹) :=
      differentiableAt_uncurry_EInf (by rw [hit, inv_inv]; exact (hev.self_of_nhds.2 _ hn).1)
    have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ => ((cub q.1)^[n] q.2)⁻¹) (lam, w lam) :=
      (differentiableAt_inv (by rw [hit]; exact inv_ne_zero hXn)).comp (lam, w lam)
        (differentiable_uncurry_iterate n _)
    exact DifferentiableAt.comp (g := Function.uncurry EInf)
      (f := fun q : ℂ × ℂ => (q.1, ((cub q.1)^[n] q.2)⁻¹)) (lam, w lam) h1
      (differentiableAt_fst.prodMk h2)
  have hcc : ContinuousAt (fun μ => chi μ u) lam :=
    ContinuousAt.comp (g := Function.uncurry chi) (f := fun μ => (μ, u))
      (continuousAt_uncurry_chi hu) (by fun_prop)
  have hwd : DifferentiableAt ℂ w lam := by
    refine differentiableAt_of_implicit (F := F) (w := w) (g := fun _ => u ^ 3 ^ n)
      hFd (hcc.inv₀ hXu) (differentiableAt_const _) ?_ ?_
    · filter_upwards [hev, eventually_lt_radInf hu] with μ h1 h2
      simp only [hF, hw]
      rw [(isInfCoord_chi μ).iterate (radInf_le_one μ) (by rwa [mem_ball_zero_iff]) hu0 n, inv_inv]
      exact (h1.2 _ hn).2
    · intro hb
      have hd1 : HasDerivAt (fun x => (chi lam x)⁻¹) (-deriv (chi lam) u / chi lam u ^ 2) u :=
        (hX.hasDerivAt hmemb).inv hXu
      have h1 : HasDerivAt (fun x => (lam, (chi lam x)⁻¹)) (0, -deriv (chi lam) u / chi lam u ^ 2)
          u := (hasDerivAt_const u lam).prodMk hd1
      have h2 := hFd.hasFDerivAt.comp_hasDerivAt u h1
      have h3 : (fun x => F (lam, (chi lam x)⁻¹)) =ᶠ[𝓝 u] fun x => x ^ 3 ^ n := by
        have hc : ContinuousAt (fun x : ℂ => x ^ 3 ^ n) u := by fun_prop
        filter_upwards [hc.eventually (isOpen_ball.mem_nhds hn), isOpen_ball.mem_nhds hmemb,
          isOpen_ne.mem_nhds hu0] with x hx hx' hx0
        simp only [hF]
        rw [hX.iterate hr1 hx' hx0 n, inv_inv]
        exact (hev.self_of_nhds.2 _ hx).2
      have h4 := h2.unique ((hasDerivAt_pow (3 ^ n) u).congr_of_eventuallyEq h3)
      set c := -deriv (chi lam) u / chi lam u ^ 2
      have h5 : ((0 : ℂ), c) = c • ((0 : ℂ), (1 : ℂ)) := by simp
      rw [h5, map_smul, hb, smul_zero] at h4
      exact mul_ne_zero (by exact_mod_cast (pow_pos three_pos n).ne') (pow_ne_zero _ hu0) h4.symm
  have h6 : (fun μ => chi μ u) = fun μ => (w μ)⁻¹ := by funext μ; simp [hw]
  rw [h6]
  exact hwd.inv (inv_ne_zero hXu)

/- The domain of `chi`. -/
def chiDom : Set (ℂ × ℂ) := {q | ‖q.2‖ < radInf q.1}

theorem isOpen_chiDom : IsOpen chiDom := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨lam, u⟩ hu
  obtain ⟨s, hs1, hs2⟩ := exists_between (show ‖u‖ < radInf lam from hu)
  have h2 : ∀ᶠ x : ℂ in 𝓝 u, ‖x‖ < s := continuous_norm.continuousAt.eventually (gt_mem_nhds hs1)
  rw [nhds_prod_eq]
  filter_upwards [(eventually_lt_radInf hs2).prod_mk h2] with q hq using hq.2.trans hq.1

/- The coordinate at infinity is jointly holomorphic. -/
theorem hasStrictFDerivAt_uncurry_chi {q : ℂ × ℂ} (hq : q ∈ chiDom) :
    HasStrictFDerivAt (Function.uncurry chi) (fderiv ℂ (Function.uncurry chi) q) q :=
  hasStrictFDerivAt_uncurry isOpen_chiDom
    (fun x hx => (continuousAt_uncurry_chi hx).continuousWithinAt)
    (fun _ _ h => differentiableAt_chi_param h)
    (fun p w h => ((isInfCoord_chi p).hasDerivAt (by
      rw [mem_ball_zero_iff]; exact h)).differentiableAt) hq

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
