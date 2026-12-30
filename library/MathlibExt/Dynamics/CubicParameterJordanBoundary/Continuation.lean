/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Bottcher
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Cluster
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic
import Mathlib.Topology.Separation.Connected
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.NormalFamilies

/-!
# Holomorphic continuation of the inverse coordinate
-/

@[expose] public section

/-!
## The largest disc of the inverse Boettcher coordinate at `0`

The inverse Boettcher coordinate extends to the unit disc, or to a disc of radius less than `1`
on whose boundary it takes the free critical point as a limit.
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

theorem finite_fiber_cub (lam y : ℂ) : {w | cub lam w = y}.Finite := by
  have h0 : (Polynomial.X ^ 3 + (Polynomial.C lam * Polynomial.X ^ 2 - Polynomial.C y)) ≠ 0 := by
    intro h
    have h1 := congrArg (Polynomial.eval 0) h
    have h2 := congrArg (Polynomial.eval 1) h
    have h3 := congrArg (Polynomial.eval (-1)) h
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at h1 h2 h3
    have h4 : (2 : ℂ) = 0 := by linear_combination h2 - h3
    exact two_ne_zero h4
  refine (Polynomial.finite_setOfPred_isRoot h0).subset fun w hw => ?_
  simp only [mem_ofPred_eq, cub] at hw
  simp only [mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  linear_combination hw

theorem basin_subset_ball (lam : ℂ) : basin lam ⊆ ball 0 (‖lam‖ + 2) := fun z hz => by
  rw [mem_ball_zero_iff]
  by_contra h
  exact notMem_basin_of_le (not_lt.1 h) hz

namespace IsInvCoord

variable {lam : ℂ} {r : ℝ} {ψ : ℂ → ℂ}

/- The inverse coordinate has a limit at each boundary point of its disc. -/
theorem exists_limit (h : IsInvCoord lam r ψ) (hr0 : 0 < r) (hr : r < 1) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ sphere (0 : ℂ) r) :
    ∃ w, Tendsto ψ (𝓝[ball 0 r] ζ₀) (𝓝 w) ∧ cub lam w = ψ (ζ₀ ^ 2) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hn₀ : ‖ζ₀‖ = r := by simpa using hζ₀
  set Ψ : ℂ → ℂ := fun ζ => ψ (r * ζ) with hΨ
  have hmul : ∀ ζ ∈ ball (0 : ℂ) 1, (r : ℂ) * ζ ∈ ball (0 : ℂ) r := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith
  have hc : ContinuousOn Ψ (ball 0 1) :=
    h.diff.continuousOn.comp (by fun_prop) hmul
  have hb : Bornology.IsBounded (Ψ '' ball 0 1) := by
    refine (isBounded_ball (x := (0 : ℂ)) (r := ‖lam‖ + 2)).subset
      (image_subset_iff.2 fun ζ hζ => ?_)
    exact basin_subset_ball lam (h.mem_basin hr.le hr0 (hmul ζ hζ))
  set ξ : ℂ := ζ₀ / r with hξ
  have hξs : ξ ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, hξ, norm_div, hn₀, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0, div_self hr0.ne']
  have hrξ : (r : ℂ) * ξ = ζ₀ := by rw [hξ]; field_simp
  have hsq : ζ₀ ^ 2 ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_pow, hn₀]; nlinarith
  have hlim : Tendsto (fun ζ => cub lam (Ψ ζ)) (𝓝[ball 0 1] ξ) (𝓝 (ψ (ζ₀ ^ 2))) := by
    have h1 : Tendsto (fun ζ : ℂ => (r * ζ) ^ 2) (𝓝 ξ) (𝓝 (ζ₀ ^ 2)) := by
      have : Continuous fun ζ : ℂ => ((r : ℂ) * ζ) ^ 2 := by fun_prop
      simpa [hrξ] using this.tendsto ξ
    have h2 := ((h.hasDerivAt hsq).continuousAt.tendsto.comp h1).mono_left
      (nhdsWithin_le_nhds (s := ball (0 : ℂ) 1))
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact (h.conj _ (hmul ζ hζ)).symm
  have hsub : clusterAt Ψ ξ ⊆ {w | cub lam w = ψ (ζ₀ ^ 2)} := fun w hw =>
    eq_of_mem_clusterAt hw (continuous_cub lam).continuousAt hlim
  obtain ⟨w, hw⟩ := clusterAt_nonempty hb hξs
  have hss : (clusterAt Ψ ξ).Subsingleton := by
    by_contra hcon
    exact (isPreconnected_clusterAt hc hb).infinite_of_nontrivial (Set.not_subsingleton_iff.1 hcon)
      ((finite_fiber_cub _ _).subset hsub)
  have h3 := tendsto_of_clusterAt_subset hb (hss.eq_singleton_of_mem hw).le
  refine ⟨w, ?_, hsub hw⟩
  have h4 : Tendsto (fun ζ : ℂ => ζ / r) (𝓝[ball 0 r] ζ₀) (𝓝[ball 0 1] ξ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_id.div_const (r : ℂ)).tendsto ζ₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ
      rw [mem_ball_zero_iff] at hζ ⊢
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_lt_one hr0]
      exact hζ
  refine (h3.comp h4).congr fun ζ => ?_
  simp only [hΨ, Function.comp]
  congr 1; field_simp

/- A holomorphic branch across a boundary point at which the limit is not the free critical
point. -/
theorem exists_branch (h : IsInvCoord lam r ψ) (hlam : lam ≠ 0) (hr0 : 0 < r) (hr : r < 1) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ sphere (0 : ℂ) r)
    (hcr : ¬ Tendsto ψ (𝓝[ball 0 r] ζ₀) (𝓝 (crit lam))) :
    ∃ ε > 0, ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball ζ₀ ε) ∧
      (∀ ζ ∈ ball ζ₀ ε, ζ ^ 2 ∈ ball (0 : ℂ) r ∧ cub lam (χ ζ) = ψ (ζ ^ 2)) ∧
      EqOn χ ψ (ball ζ₀ ε ∩ ball 0 r) := by
  obtain ⟨w, hw, hwe⟩ := h.exists_limit hr0 hr hζ₀
  have hn₀ : ‖ζ₀‖ = r := by simpa using hζ₀
  have hsq : ζ₀ ^ 2 ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_pow, hn₀]; nlinarith
  have hζ0 : ζ₀ ≠ 0 := by rintro rfl; rw [norm_zero] at hn₀; linarith
  have hd : deriv (cub lam) w ≠ 0 := by
    rw [Ne, deriv_cub_eq_zero_iff, not_or]
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [cub_zero, ← h.zero] at hwe
      exact pow_ne_zero 2 hζ0 (h.injOn hlam hr.le hr0 hsq (mem_ball_self hr0) hwe.symm)
    · rintro rfl; exact hcr hw
  have h1 : HasStrictDerivAt (cub lam) (deriv (cub lam) w) w :=
    ((differentiable_cub lam).analyticAt _).hasStrictDerivAt
  let e := (h1.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph (cub lam)
  have hwe' : w ∈ e.source := (h1.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
  have hinj : InjOn (cub lam) e.source := e.injOn
  have hO := Complex.isOpen_image_of_injOn e.open_source
    (differentiable_cub lam).differentiableOn hinj
  have hcs : ContinuousAt (fun ζ : ℂ => ψ (ζ ^ 2)) ζ₀ :=
    ContinuousAt.comp (g := ψ) (f := fun ζ : ℂ => ζ ^ 2) (h.hasDerivAt hsq).continuousAt
      (by fun_prop)
  have hn1 : ∀ᶠ ζ in 𝓝 ζ₀, ψ (ζ ^ 2) ∈ cub lam '' e.source :=
    hcs.eventually (hO.mem_nhds ⟨w, hwe', hwe⟩)
  have hn2 : ∀ᶠ ζ in 𝓝 ζ₀, ζ ^ 2 ∈ ball (0 : ℂ) r :=
    (by fun_prop : ContinuousAt (fun ζ : ℂ => ζ ^ 2) ζ₀).eventually (isOpen_ball.mem_nhds hsq)
  have hn3 : ∀ᶠ ζ in 𝓝 ζ₀, ζ ∈ ball (0 : ℂ) r → ψ ζ ∈ e.source :=
    eventually_nhdsWithin_iff.1 (hw.eventually (e.open_source.mem_nhds hwe'))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hn1.and (hn2.and hn3))
  refine ⟨ε, hε, fun ζ => Function.invFunOn (cub lam) e.source (ψ (ζ ^ 2)), ?_, ?_, ?_⟩
  · intro ζ hζ
    obtain ⟨⟨x, hx, hxe⟩, h3, -⟩ := hball ζ hζ
    have h4 := Complex.hasDerivAt_invFunOn e.open_source (differentiable_cub lam).differentiableOn
      hinj hx
    rw [hxe] at h4
    have h5 : DifferentiableAt ℂ (fun ζ : ℂ => ψ (ζ ^ 2)) ζ :=
      DifferentiableAt.comp (g := ψ) (f := fun ζ : ℂ => ζ ^ 2) ζ (h.hasDerivAt h3).differentiableAt
        (by fun_prop)
    exact (DifferentiableAt.comp (g := Function.invFunOn (cub lam) e.source)
      (f := fun ζ : ℂ => ψ (ζ ^ 2)) ζ h4.differentiableAt h5).differentiableWithinAt
  · intro ζ hζ
    obtain ⟨h2, h3, -⟩ := hball ζ hζ
    exact ⟨h3, Function.invFunOn_eq h2⟩
  · rintro ζ ⟨hζ, hζr⟩
    obtain ⟨h2, h3, h4⟩ := hball ζ hζ
    refine hinj (Function.invFunOn_mem h2) (h4 hζr) ?_
    rw [Function.invFunOn_eq h2, h.conj _ hζr]

/- If the free critical point is not a limit on the boundary circle, the inverse coordinate
extends to a larger disc. -/
theorem exists_extension (h : IsInvCoord lam r ψ) (hlam : lam ≠ 0) (hr0 : 0 < r) (hr : r < 1)
    (hcr : ∀ ζ₀ ∈ sphere (0 : ℂ) r, ¬ Tendsto ψ (𝓝[ball 0 r] ζ₀) (𝓝 (crit lam))) :
    ∃ s, r < s ∧ s ≤ 1 ∧ ∃ ψ', IsInvCoord lam s ψ' := by
  have hbr : ∀ x : sphere (0 : ℂ) r, ∃ ε > 0, ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball x ε) ∧
      (∀ ζ ∈ ball (x : ℂ) ε, ζ ^ 2 ∈ ball (0 : ℂ) r ∧ cub lam (χ ζ) = ψ (ζ ^ 2)) ∧
      EqOn χ ψ (ball x ε ∩ ball 0 r) := fun x => h.exists_branch hlam hr0 hr x.2 (hcr x x.2)
  choose ε hε χ₀ hd₀ hc₀ he₀ using hbr
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere (0 : ℂ) r)
    (c := fun x : sphere (0 : ℂ) r => ball (x : ℂ) (ε x)) (fun _ => isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hε _)⟩
  -- branches on discs of the same radius
  have hbr' : ∀ x ∈ sphere (0 : ℂ) r, ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball x δ) ∧
      (∀ ζ ∈ ball x δ, ζ ^ 2 ∈ ball (0 : ℂ) r ∧ cub lam (χ ζ) = ψ (ζ ^ 2)) ∧
      EqOn χ ψ (ball x δ ∩ ball 0 r) := fun x hx => by
    obtain ⟨i, hi⟩ := hleb x hx
    exact ⟨χ₀ i, (hd₀ i).mono hi, fun ζ hζ => hc₀ i ζ (hi hζ),
      (he₀ i).mono (inter_subset_inter_left _ hi)⟩
  choose! χ hd hc he using hbr'
  -- the radial projection to the circle
  set π : ℂ → ℂ := fun ζ => ((r / ‖ζ‖ : ℝ) : ℂ) * ζ with hπ
  have hπs : ∀ ζ : ℂ, ζ ≠ 0 → π ζ ∈ sphere (0 : ℂ) r := fun ζ hζ => by
    have : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
    rw [mem_sphere_zero_iff_norm, hπ]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hπd : ∀ ζ : ℂ, r ≤ ‖ζ‖ → dist ζ (π ζ) = ‖ζ‖ - r := fun ζ hζ => by
    have h1 : 0 < ‖ζ‖ := hr0.trans_le hζ
    have h2 : ζ - π ζ = ((1 - r / ‖ζ‖ : ℝ) : ℂ) * ζ := by simp only [hπ]; push_cast; ring
    have h3 : 0 ≤ 1 - r / ‖ζ‖ := by rw [sub_nonneg, div_le_one h1]; exact hζ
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
  set ψ' : ℂ → ℂ := fun ζ => if ‖ζ‖ < r then ψ ζ else χ (π ζ) ζ with hψ'
  have hin : ∀ ζ ∈ ball (0 : ℂ) r, ψ' ζ = ψ ζ := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ; simp [hψ', hζ]
  have hprox : ∀ ζ ∈ ball (0 : ℂ) s, r ≤ ‖ζ‖ → ζ ∈ ball (π ζ) (δ / 2) := fun ζ hζ h1 => by
    rw [mem_ball_zero_iff] at hζ
    rw [mem_ball, hπd ζ h1]
    have := hζ.trans_le (min_le_left _ _)
    linarith
  have hne0 : ∀ ζ : ℂ, r ≤ ‖ζ‖ → ζ ≠ 0 := fun ζ h1 h2 => by
    rw [h2, norm_zero] at h1; linarith
  have hloc : ∀ x ∈ sphere (0 : ℂ) r, ∀ ζ ∈ ball x (δ / 2), ζ ∈ ball (0 : ℂ) s →
      ψ' ζ = χ x ζ := by
    intro x hx ζ hζ hζs
    by_cases h1 : ‖ζ‖ < r
    · have h2 : ζ ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff]
      rw [hin ζ h2, he x hx ⟨ball_subset_ball (by linarith) hζ, h2⟩]
    · have h1' := not_lt.1 h1
      have h3 := hprox ζ hζs h1'
      have h4 := hπs ζ (hne0 ζ h1')
      simp only [hψ', h1, ite_false]
      refine (hagree x hx _ h4 ?_ ⟨ball_subset_ball (by linarith) hζ,
        ball_subset_ball (by linarith) h3⟩).symm
      calc dist (π ζ) x ≤ dist (π ζ) ζ + dist ζ x := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := by rw [dist_comm]; exact add_lt_add h3 hζ
        _ = δ := by ring
  have hs0 : 0 < s := hr0.trans hrs
  refine ⟨s, hrs, min_le_right _ _, ψ', ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    by_cases h1 : ‖ζ‖ < r
    · have h2 : ζ ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff]
      refine DifferentiableAt.differentiableWithinAt ?_
      refine (h.hasDerivAt h2).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h2] with u hu using hin u hu
    · have h1' := not_lt.1 h1
      have h3 := hprox ζ hζ h1'
      have h4 := hπs ζ (hne0 ζ h1')
      have h5 : ζ ∈ ball (π ζ) δ := ball_subset_ball (by linarith) h3
      refine DifferentiableAt.differentiableWithinAt ?_
      refine ((hd _ h4 ζ h5).differentiableAt (isOpen_ball.mem_nhds h5)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h3, isOpen_ball.mem_nhds hζ] with u hu hu'
      exact hloc _ h4 u hu hu'
  · rw [hin 0 (mem_ball_self hr0), h.zero]
  · rw [← h.deriv_zero]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr0)] with u hu using hin u hu
  · intro ζ hζ
    by_cases h1 : ‖ζ‖ < r
    · have h2 : ζ ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff]
      rw [hin ζ h2, hin _ (sq_mem_ball hr.le h2), h.conj ζ h2]
    · have h1' := not_lt.1 h1
      have h3 := hprox ζ hζ h1'
      have h4 := hπs ζ (hne0 ζ h1')
      obtain ⟨h5, h6⟩ := hc _ h4 ζ (ball_subset_ball (by linarith) h3)
      rw [hin _ h5, hloc _ h4 ζ h3 hζ, h6]

end IsInvCoord

/- The inverse Boettcher coordinate extends to the unit disc, or to a disc of radius less than
`1` at a boundary point of which its limit is the free critical point. -/
theorem exists_maximal {lam : ℂ} (hlam : lam ≠ 0) :
    ∃ R ψ, 0 < R ∧ R ≤ 1 ∧ IsInvCoord lam R ψ ∧
      (R = 1 ∨ ∃ ζ₀ ∈ sphere (0 : ℂ) R, Tendsto ψ (𝓝[ball 0 R] ζ₀) (𝓝 (crit lam))) := by
  classical
  set T : Set ℝ := {r | 0 < r ∧ r ≤ 1 ∧ ∃ ψ, IsInvCoord lam r ψ} with hT
  obtain ⟨r₀, ψ₀, hr₀, hr₀1, h₀⟩ := exists_isInvCoord hlam
  have hTne : T.Nonempty := ⟨r₀, hr₀, hr₀1.le, ψ₀, h₀⟩
  have hTb : BddAbove T := ⟨1, fun x hx => hx.2.1⟩
  set R := sSup T with hR
  have hR0 : 0 < R := hr₀.trans_le (le_csSup hTb ⟨hr₀, hr₀1.le, ψ₀, h₀⟩)
  have hR1 : R ≤ 1 := csSup_le hTne fun x hx => hx.2.1
  -- glue the coordinates on the discs of radius less than `R`
  have hex : ∀ ζ ∈ ball (0 : ℂ) R, ∃ r ψ, 0 < r ∧ r ≤ 1 ∧ ζ ∈ ball (0 : ℂ) r ∧
      IsInvCoord lam r ψ := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ
    obtain ⟨r, ⟨h1, h2, ψ, h3⟩, h4⟩ := exists_lt_of_lt_csSup hTne hζ
    exact ⟨r, ψ, h1, h2, by rwa [mem_ball_zero_iff], h3⟩
  choose! ρ χ h1 h2 h3 h4 using hex
  have hag : ∀ ζ ∈ ball (0 : ℂ) R, ∀ r ψ, 0 < r → IsInvCoord lam r ψ → ζ ∈ ball (0 : ℂ) r →
      χ ζ ζ = ψ ζ := by
    intro ζ hζ r ψ hr h hζr
    have hm : 0 < min (ρ ζ) r := lt_min (h1 ζ hζ) hr
    refine ((h4 ζ hζ).mono (min_le_left _ _)).eqOn hlam hm (h.mono (min_le_right _ _)) ?_
    rw [mem_ball_zero_iff]
    exact lt_min (by simpa using h3 ζ hζ) (by simpa using hζr)
  have hsubR : ∀ ζ ∈ ball (0 : ℂ) R, ρ ζ ≤ R := fun ζ hζ =>
    le_csSup hTb ⟨h1 ζ hζ, h2 ζ hζ, _, h4 ζ hζ⟩
  have hloc : ∀ ζ ∈ ball (0 : ℂ) R, (fun x => χ x x) =ᶠ[𝓝 ζ] χ ζ := fun ζ hζ => by
    filter_upwards [isOpen_ball.mem_nhds (h3 ζ hζ)] with x hx
    exact hag x (ball_subset_ball (hsubR ζ hζ) hx) _ _ (h1 ζ hζ) (h4 ζ hζ) hx
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR0
  have hψ : IsInvCoord lam R fun x => χ x x := by
    refine ⟨fun ζ hζ => ?_, (h4 0 h00).zero, ?_, fun ζ hζ => ?_⟩
    · exact (((h4 ζ hζ).hasDerivAt (h3 ζ hζ)).differentiableAt.congr_of_eventuallyEq
        (hloc ζ hζ)).differentiableWithinAt
    · rw [(hloc 0 h00).deriv_eq, (h4 0 h00).deriv_zero]
    · have h5 := sq_mem_ball (h2 ζ hζ) (h3 ζ hζ)
      rw [(h4 ζ hζ).conj ζ (h3 ζ hζ)]
      exact (hag _ (sq_mem_ball hR1 hζ) _ _ (h1 ζ hζ) (h4 ζ hζ) h5).symm
  refine ⟨R, _, hR0, hR1, hψ, ?_⟩
  rcases hR1.eq_or_lt with h5 | h5
  · exact Or.inl h5
  right
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, hs1, ψ', hψ'⟩ := hψ.exists_extension hlam hR0 h5 hcon
  exact absurd (le_csSup hTb ⟨hR0.trans hs, hs1, ψ', hψ'⟩) (not_le.2 hs)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Dependence of the inverse Boettcher coordinate on the parameter
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- The radius of the largest disc of the inverse Boettcher coordinate at `0`. -/
noncomputable def rad (lam : ℂ) : ℝ := if h : lam ≠ 0 then (exists_maximal h).choose else 0

/- The inverse Boettcher coordinate at `0` on its largest disc. -/
noncomputable def psi (lam : ℂ) : ℂ → ℂ :=
  if h : lam ≠ 0 then (exists_maximal h).choose_spec.choose else 0

theorem rad_psi_spec {lam : ℂ} (h : lam ≠ 0) :
    0 < rad lam ∧ rad lam ≤ 1 ∧ IsInvCoord lam (rad lam) (psi lam) ∧
      (rad lam = 1 ∨ ∃ ζ₀ ∈ sphere (0 : ℂ) (rad lam),
        Tendsto (psi lam) (𝓝[ball 0 (rad lam)] ζ₀) (𝓝 (crit lam))) := by
  have := (exists_maximal h).choose_spec.choose_spec
  rw [rad, psi, dite_eq_left h, dite_eq_left h]
  exact this

theorem rad_pos {lam : ℂ} (h : lam ≠ 0) : 0 < rad lam := (rad_psi_spec h).1

theorem rad_le_one {lam : ℂ} (h : lam ≠ 0) : rad lam ≤ 1 := (rad_psi_spec h).2.1

theorem isInvCoord_psi {lam : ℂ} (h : lam ≠ 0) : IsInvCoord lam (rad lam) (psi lam) :=
  (rad_psi_spec h).2.2.1

/- The critical value `cub lam (crit lam)` is not taken at a square of modulus less than
`rad lam ^ 2`. -/
theorem IsInvCoord.sq_ne_critValue {lam : ℂ} (hlam : lam ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    {ψ : ℂ → ℂ} (h : IsInvCoord lam r ψ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r) (hζ0 : ζ ≠ 0) :
    ψ (ζ ^ 2) ≠ cub lam (crit lam) := by
  intro he
  have hn : -ζ ∈ ball (0 : ℂ) r := by simpa using hζ
  have hfib : ∀ w, cub lam w = cub lam (crit lam) → w ≠ crit lam → w = lam / 3 := by
    intro w hw hne
    have h1 : (w - crit lam) ^ 2 * (w - lam / 3) = 0 := by
      unfold cub crit at hw; unfold crit; linear_combination hw
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)) hne
    · exact sub_eq_zero.1 h2
  have h1 := hfib _ ((h.conj ζ hζ).trans he) (h.ne_crit hlam hr hr0 hζ hζ0).2
  have h2 := hfib _ ((h.conj _ hn).trans (by rw [neg_sq]; exact he))
    (h.ne_crit hlam hr hr0 hn (neg_ne_zero.2 hζ0)).2
  exact hζ0 (self_eq_neg.1 (h.injOn hlam hr hr0 hζ hn (h1.trans h2.symm)))

/- A locally uniform limit of inverse Boettcher coordinates is the inverse Boettcher coordinate
of the limit parameter. -/
theorem isInvCoord_of_tendsto {lam : ℂ} {μ : ℕ → ℂ} (hμ : Tendsto μ atTop (𝓝 lam)) (hlam : lam ≠ 0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hG : ∀ᶠ k in atTop, IsInvCoord (μ k) s (G k))
    (hlim : TendstoLocallyUniformlyOn G g atTop (ball 0 s)) : IsInvCoord lam s g := by
  have hd : ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) (ball 0 s) := hG.mono fun k h => h.diff
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self hs0
  refine ⟨hlim.differentiableOn hd isOpen_ball, ?_, ?_, fun ζ hζ => ?_⟩
  · refine tendsto_nhds_unique (hlim.tendsto_at h0) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hG] with k hk using hk.zero.symm
  · have h1 := (hlim.deriv hd isOpen_ball).tendsto_at h0
    refine tendsto_nhds_unique h1 ((hμ.inv₀ hlam).congr' ?_)
    filter_upwards [hG] with k hk using hk.deriv_zero.symm
  · have h1 : Tendsto (fun k => cub (μ k) (G k ζ)) atTop (𝓝 (cub lam (g ζ))) :=
      (continuous_uncurry_cub.tendsto (lam, g ζ)).comp (hμ.prodMk_nhds (hlim.tendsto_at hζ))
    refine tendsto_nhds_unique h1 ((hlim.tendsto_at (sq_mem_ball hs1 hζ)).congr' ?_)
    filter_upwards [hG] with k hk using (hk.conj ζ hζ).symm

/- The largest disc is the largest. -/
theorem IsInvCoord.le_rad {lam : ℂ} (hlam : lam ≠ 0) {s : ℝ} (hs1 : s ≤ 1) {g : ℂ → ℂ}
    (h : IsInvCoord lam s g) : s ≤ rad lam := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, -, hψ, h1 | ⟨ζ₀, hζ₀, hlim⟩⟩ := rad_psi_spec hlam
  · linarith
  have hs0 : 0 < s := h0.trans hcon
  have hn : ‖ζ₀‖ = rad lam := by simpa using hζ₀
  have hζs : ζ₀ ∈ ball (0 : ℂ) s := by rw [mem_ball_zero_iff, hn]; exact hcon
  have hζ0 : ζ₀ ≠ 0 := by rintro rfl; rw [norm_zero] at hn; linarith
  have hcl : ζ₀ ∈ closure (ball (0 : ℂ) (rad lam)) := by
    rw [closure_ball _ h0.ne']; exact sphere_subset_closedBall hζ₀
  have hne : (𝓝[ball (0 : ℂ) (rad lam)] ζ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h2 : Tendsto g (𝓝[ball 0 (rad lam)] ζ₀) (𝓝 (g ζ₀)) :=
    (h.hasDerivAt hζs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : g =ᶠ[𝓝[ball 0 (rad lam)] ζ₀] psi lam := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (h.mono hcon.le).eqOn hlam h0 hψ hx
  exact (h.ne_crit hlam hs1 hs0 hζs hζ0).2 (tendsto_nhds_unique (h2.congr' h3) hlim)

/- When the largest disc is not the unit disc, a boundary point of it corresponds to the free
critical point, and its square to the critical value. -/
theorem exists_critCoord {lam : ℂ} (hlam : lam ≠ 0) (hr : rad lam < 1) :
    ∃ ζ₀ ∈ sphere (0 : ℂ) (rad lam), Tendsto (psi lam) (𝓝[ball 0 (rad lam)] ζ₀) (𝓝 (crit lam)) ∧
      psi lam (ζ₀ ^ 2) = cub lam (crit lam) := by
  obtain ⟨h0, -, hψ, h1 | ⟨ζ₀, hζ₀, hlim⟩⟩ := rad_psi_spec hlam
  · linarith
  obtain ⟨w, hw, hwe⟩ := hψ.exists_limit h0 hr hζ₀
  have hcl : ζ₀ ∈ closure (ball (0 : ℂ) (rad lam)) := by
    rw [closure_ball _ h0.ne']; exact sphere_subset_closedBall hζ₀
  have hne : (𝓝[ball (0 : ℂ) (rad lam)] ζ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  rw [tendsto_nhds_unique hw hlim] at hwe
  exact ⟨ζ₀, hζ₀, hlim, hwe.symm⟩

theorem IsInvCoord.norm_le {lam : ℂ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) {ψ : ℂ → ℂ}
    (h : IsInvCoord lam r ψ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r) :
    ‖ψ ζ‖ ≤ (‖lam‖ + 2) / r * ‖ζ‖ := by
  have hm : MapsTo ψ (ball 0 r) (closedBall (ψ 0) (‖lam‖ + 2)) := fun x hx => by
    rw [h.zero]; exact ball_subset_closedBall (basin_subset_ball lam (h.mem_basin hr hr0 hx))
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball h.diff hm hζ
  simpa [h.zero, dist_eq_norm] using this

/- A lower bound of the radius of the largest disc. -/
theorem norm_critValue_le {lam : ℂ} (hlam : lam ≠ 0) (hr : rad lam < 1) :
    ‖cub lam (crit lam)‖ ≤ (‖lam‖ + 2) * rad lam := by
  obtain ⟨ζ₀, hζ₀, -, he⟩ := exists_critCoord hlam hr
  have h0 := rad_pos hlam
  have hn : ‖ζ₀‖ = rad lam := by simpa using hζ₀
  have hsq : ζ₀ ^ 2 ∈ ball (0 : ℂ) (rad lam) := by
    rw [mem_ball_zero_iff, norm_pow, hn]; nlinarith
  have := (isInvCoord_psi hlam).norm_le h0 hr.le hsq
  rw [he, norm_pow, hn] at this
  refine this.trans (le_of_eq ?_)
  field_simp

/- Convergence of a subsequence of inverse coordinates on a common disc. -/
theorem exists_subseq_tendsto {lam : ℂ} (hlam : lam ≠ 0) {μ : ℕ → ℂ}
    (hμ : Tendsto μ atTop (𝓝 lam)) (hμ0 : ∀ k, μ k ≠ 0) {s : ℝ} (hs0 : 0 < s)
    (hs : ∀ k, s ≤ rad (μ k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun k => psi (μ (φ k))) (psi lam) atTop (ball 0 s) := by
  have hs1 : s ≤ 1 := (hs 0).trans (rad_le_one (hμ0 0))
  have hG : ∀ k, IsInvCoord (μ k) s (psi (μ k)) := fun k => (isInvCoord_psi (hμ0 k)).mono (hs k)
  obtain ⟨C, hC⟩ := (hμ.norm).bddAbove_range
  have hC' : ∀ k, ‖μ k‖ ≤ C := fun k => hC ⟨k, rfl⟩
  have hC0 : 0 ≤ C + 2 := by linarith [norm_nonneg (μ 0), hC' 0]
  obtain ⟨φ, hφ, g, -, hlim⟩ := MathlibExt.Analysis.Complex.NormalFamilies.montel
    (isOpen_ball (x := (0 : ℂ)) (ε := s)) (fun k => psi (μ k)) (fun k => (hG k).diff)
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      isOpen_ball hC0 fun k y hy => by
        have := basin_subset_ball _ ((hG k).mem_basin hs1 hs0 hy)
        rw [mem_ball_zero_iff] at this
        linarith [hC' k])
  refine ⟨φ, hφ, hlim.congr_right fun x hx => ?_⟩
  have hg : IsInvCoord lam s g := isInvCoord_of_tendsto (hμ.comp hφ.tendsto_atTop) hlam hs0 hs1
    (Eventually.of_forall fun k => hG (φ k)) hlim
  exact hg.eqOn hlam hs0 ((isInvCoord_psi hlam).mono (hg.le_rad hlam hs1)) hx

/- The radius of the largest disc is lower semicontinuous. -/
theorem eventually_lt_rad {lam : ℂ} (hlam : lam ≠ 0) {s : ℝ} (hs : s < rad lam) :
    ∀ᶠ μ in 𝓝 lam, s < rad μ := by
  by_contra hcon
  rw [not_eventually] at hcon
  have hcon' : ∃ᶠ μ in 𝓝 lam, rad μ ≤ s ∧ μ ≠ 0 :=
    (hcon.and_eventually (isOpen_ne.mem_nhds hlam)).mono fun μ h => ⟨not_lt.1 h.1, h.2⟩
  obtain ⟨μ, hμ, hμs⟩ := exists_seq_forall_of_frequently hcon'
  have hs1 : s < 1 := hs.trans_le (rad_le_one hlam)
  have hv0 : 0 < ‖cub lam (crit lam)‖ := by
    rw [cub_crit]
    exact norm_pos_iff.2 (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hlam))
      (by norm_num))
  -- the radii are bounded below
  have hvc : Continuous fun μ : ℂ => ‖cub μ (crit μ)‖ / (‖μ‖ + 2) := by
    simp only [cub_crit]
    exact (by fun_prop : Continuous fun μ : ℂ => ‖4 * μ ^ 3 / 27‖).div (by fun_prop)
      fun μ => by positivity
  set m := ‖cub lam (crit lam)‖ / (‖lam‖ + 2) with hm
  have hm0 : 0 < m := by positivity
  have hlow : ∀ᶠ k in atTop, m / 2 ≤ rad (μ k) := by
    filter_upwards [(hvc.tendsto lam).comp hμ |>.eventually
      (lt_mem_nhds (show m / 2 < m by linarith))] with k hk
    have h1 := norm_critValue_le (hμs k).2 ((hμs k).1.trans_lt hs1)
    have h2 : ‖cub (μ k) (crit (μ k))‖ / (‖μ k‖ + 2) ≤ rad (μ k) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact (hk.le).trans h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlow
  -- pass to a convergent subsequence of the boundary points
  choose ζ hζ _ hζe using fun k => exists_critCoord (hμs k).2 ((hμs k).1.trans_lt hs1)
  have hζn : ∀ k, ‖ζ k‖ = rad (μ k) := fun k => by simpa using hζ k
  obtain ⟨ξ, -, φ, hφ, hφt⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (x := fun k => ζ (k + N)) fun k => by
      rw [mem_closedBall_zero_iff, hζn]; exact rad_le_one (hμs _).2
  set ν : ℕ → ℂ := fun k => μ (φ k + N) with hν
  have hνt : Tendsto ν atTop (𝓝 lam) :=
    hμ.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have hξt : Tendsto (fun k => rad (ν k)) atTop (𝓝 ‖ξ‖) :=
    hφt.norm.congr fun k => hζn _
  have hξs : ‖ξ‖ ≤ s := le_of_tendsto' hξt fun k => (hμs _).1
  have hξm : m / 2 ≤ ‖ξ‖ := ge_of_tendsto' hξt fun k => hN _ (by omega)
  have hξ0 : 0 < ‖ξ‖ := by linarith
  have hξ1 : ‖ξ‖ < 1 := by linarith
  obtain ⟨t, ht1, ht2⟩ := exists_between (show ‖ξ‖ ^ 2 < ‖ξ‖ by nlinarith)
  have ht0 : 0 < t := (by positivity : (0 : ℝ) ≤ ‖ξ‖ ^ 2).trans_lt ht1
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hξt.eventually (lt_mem_nhds ht2))
  obtain ⟨φ', hφ', hlim⟩ := exists_subseq_tendsto hlam (μ := fun k => ν (k + N'))
    (hνt.comp (tendsto_add_atTop_nat N')) (fun k => (hμs _).2) ht0 fun k => (hN' _ (by omega)).le
  have hidx : Tendsto (fun k => φ' k + N') atTop atTop :=
    (tendsto_add_atTop_nat N').comp hφ'.tendsto_atTop
  have hsq : ξ ^ 2 ∈ ball (0 : ℂ) t := by rw [mem_ball_zero_iff, norm_pow]; exact ht1
  have hψc : ContinuousAt (psi lam) (ξ ^ 2) :=
    ((isInvCoord_psi hlam).hasDerivAt (ball_subset_ball (by linarith) hsq)).continuousAt
  have h1 : Tendsto (fun k => psi (ν (φ' k + N')) (ζ (φ (φ' k + N') + N) ^ 2)) atTop
      (𝓝 (psi lam (ξ ^ 2))) := by
    refine tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball |>.1 hlim
      (closedBall 0 ((‖ξ‖ ^ 2 + t) / 2)) ?_ (isCompact_closedBall _ _) |>.tendsto_comp
        (x := ξ ^ 2) (hψc.continuousWithinAt) ?_
    · exact closedBall_subset_ball (by linarith)
    · refine tendsto_nhdsWithin_iff.2 ⟨((hφt.comp hidx).pow 2), ?_⟩
      have h2 := ((hφt.comp hidx).pow 2).norm.eventually
        (gt_mem_nhds (show ‖ξ ^ 2‖ < (‖ξ‖ ^ 2 + t) / 2 by rw [norm_pow]; linarith))
      filter_upwards [h2] with k hk
      rw [mem_closedBall_zero_iff]; exact hk.le
  have h2 : Tendsto (fun k => psi (ν (φ' k + N')) (ζ (φ (φ' k + N') + N) ^ 2)) atTop
      (𝓝 (cub lam (crit lam))) := by
    have h3 : Continuous fun μ : ℂ => cub μ (crit μ) := by simp only [cub_crit]; fun_prop
    exact ((h3.tendsto lam).comp (hνt.comp hidx)).congr fun k => (hζe _).symm
  refine (isInvCoord_psi hlam).sq_ne_critValue hlam (rad_pos hlam) (rad_le_one hlam) (ζ := ξ)
    ?_ (norm_pos_iff.1 hξ0) (tendsto_nhds_unique h1 h2)
  rw [mem_ball_zero_iff]; linarith

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Holomorphic dependence of the inverse Boettcher coordinate on the parameter
-/

section

open Set Metric Filter Topology Asymptotics

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- The inverse Boettcher coordinate is jointly continuous. -/
theorem continuousAt_uncurry_psi {lam ζ : ℂ} (hlam : lam ≠ 0) (hζ : ‖ζ‖ < rad lam) :
    ContinuousAt (Function.uncurry psi) (lam, ζ) := by
  obtain ⟨s, hs1, hs2⟩ := exists_between hζ
  have hs0 : 0 < s := (norm_nonneg _).trans_lt hs1
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  have hu1 : Tendsto (fun k => (u k).1) atTop (𝓝 lam) := (continuous_fst.tendsto _).comp hu
  have hu2 : Tendsto (fun k => (u k).2) atTop (𝓝 ζ) := (continuous_snd.tendsto _).comp hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hu1.eventually (eventually_lt_rad hlam hs2)).and
    (hu1.eventually (isOpen_ne.mem_nhds hlam)))
  obtain ⟨φ, hφ, hlim⟩ := exists_subseq_tendsto hlam (μ := fun k => (u (k + N)).1)
    (hu1.comp (tendsto_add_atTop_nat N)) (fun k => (hN _ (by omega)).2) hs0
    fun k => (hN _ (by omega)).1.le
  refine ⟨fun k => φ k + N, ?_⟩
  have hidx : Tendsto (fun k => φ k + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have hψc : ContinuousAt (psi lam) ζ :=
    ((isInvCoord_psi hlam).hasDerivAt (by rw [mem_ball_zero_iff]; exact hζ)).continuousAt
  refine tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball |>.1 hlim
    (closedBall 0 ((‖ζ‖ + s) / 2)) (closedBall_subset_ball (by linarith))
      (isCompact_closedBall _ _) |>.tendsto_comp (x := ζ) hψc.continuousWithinAt ?_
  refine tendsto_nhdsWithin_iff.2 ⟨hu2.comp hidx, ?_⟩
  filter_upwards [(hu2.comp hidx).norm.eventually
    (gt_mem_nhds (show ‖ζ‖ < (‖ζ‖ + s) / 2 by linarith))] with k hk
  rw [mem_closedBall_zero_iff]; exact hk.le

/- A continuous solution of a differentiable equation with nonzero derivative in the unknown is
differentiable. -/
theorem differentiableAt_of_implicit {F : ℂ × ℂ → ℂ} {w g : ℂ → ℂ} {x : ℂ}
    (hF : DifferentiableAt ℂ F (x, w x)) (hw : ContinuousAt w x) (hg : DifferentiableAt ℂ g x)
    (he : ∀ᶠ y in 𝓝 x, F (y, w y) = g y) (hb : fderiv ℂ F (x, w x) (0, 1) ≠ 0) :
    DifferentiableAt ℂ w x := by
  set a := fderiv ℂ F (x, w x) (1, 0) with ha
  set b := fderiv ℂ F (x, w x) (0, 1) with hb'
  have hlin : ∀ s t : ℂ, fderiv ℂ F (x, w x) (s, t) = s * a + t * b := by
    intro s t
    have : ((s, t) : ℂ × ℂ) = s • (1, 0) + t • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hpair : Tendsto (fun y => (y, w y)) (𝓝 x) (𝓝 (x, w x)) := tendsto_id.prodMk_nhds hw
  have h1 := (hasFDerivAt_iff_isLittleO.1 hF.hasFDerivAt).comp_tendsto hpair
  have h2 : (fun y => g y - g x - (y - x) * a - (w y - w x) * b) =o[𝓝 x]
      fun y => (y, w y) - (x, w x) := by
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards [he] with y hy
    simp only [Function.comp]
    rw [hy, he.self_of_nhds, Prod.mk_sub_mk, hlin]; ring
  have h3 := hasDerivAt_iff_isLittleO.1 hg.hasDerivAt
  -- `w y - w x = O(y - x)`
  have hO1 : (fun y => (y, w y) - (x, w x)) =O[𝓝 x] fun y => ‖y - x‖ + ‖w y - w x‖ := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
    rw [one_mul, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_of_nonneg (by positivity)]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h4 : (fun y => (g y - g x - (y - x) * a - (w y - w x) * b) / b) =o[𝓝 x]
      fun y => ‖y - x‖ + ‖w y - w x‖ := by
    simpa [div_eq_inv_mul] using (h2.trans_isBigO hO1).const_mul_left b⁻¹
  have h5 : (fun y => (g y - g x - (y - x) * a) / b) =O[𝓝 x] fun y => ‖y - x‖ := by
    have h6 : (fun y => g y - g x) =O[𝓝 x] fun y => y - x := hg.hasDerivAt.isBigO_sub
    have h7 : (fun y => (y - x) * a) =O[𝓝 x] fun y => y - x :=
      (isBigO_refl _ _).mul (isBigO_const_const a one_ne_zero (𝓝 x)) |>.congr_right (by simp)
    simpa [div_eq_inv_mul] using ((h6.sub h7).const_mul_left b⁻¹).norm_right
  have h8 : (fun y => w y - w x) =O[𝓝 x] fun y => ‖y - x‖ := by
    obtain ⟨C, hC⟩ := h5.bound
    refine IsBigO.of_bound (2 * C + 1) ?_
    filter_upwards [hC, h4.def (c := 1 / 2) (by norm_num)] with y h9 h10
    have h11 : w y - w x = (g y - g x - (y - x) * a) / b -
        (g y - g x - (y - x) * a - (w y - w x) * b) / b := by field_simp; ring
    have h12 : ‖w y - w x‖ ≤ C * ‖y - x‖ + 1 / 2 * (‖y - x‖ + ‖w y - w x‖) := by
      conv_lhs => rw [h11]
      refine (norm_sub_le _ _).trans (add_le_add (by simpa using h9) ?_)
      rwa [Real.norm_of_nonneg (by positivity)] at h10
    rw [norm_norm]; linarith
  have h13 : (fun y => ‖y - x‖ + ‖w y - w x‖) =O[𝓝 x] fun y => y - x :=
    ((isBigO_refl _ _).norm_left.add (h8.norm_left.trans (isBigO_refl _ _).norm_left))
  have h14 := h4.trans_isBigO h13
  suffices hs : HasDerivAt w ((deriv g x - a) / b) x from hs.differentiableAt
  rw [hasDerivAt_iff_isLittleO]
  have h15 : (fun y => (g y - g x - (y - x) * deriv g x) / b) =o[𝓝 x] fun y => y - x := by
    simpa [div_eq_inv_mul, smul_eq_mul] using h3.const_mul_left b⁻¹
  refine (h15.sub h14).congr_left fun y => ?_
  rw [smul_eq_mul]; field_simp; ring

/- The derivative in the second variable of a continuous function, holomorphic in the second
variable, is jointly continuous. -/
theorem continuousAt_deriv_snd {F : ℂ → ℂ → ℂ} {S : Set (ℂ × ℂ)} (hS : IsOpen S)
    (hc : ContinuousOn (Function.uncurry F) S)
    (h2 : ∀ p w, (p, w) ∈ S → DifferentiableAt ℂ (F p) w) {p₀ w₀ : ℂ} (h0 : (p₀, w₀) ∈ S) :
    ContinuousAt (fun q : ℂ × ℂ => deriv (F q.1) q.2) (p₀, w₀) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hS _ h0
  have hmem : ∀ p w, dist p p₀ < ρ → dist w w₀ < ρ → (p, w) ∈ S := fun p w hp hw =>
    hball (by rw [mem_ball, Prod.dist_eq]; exact max_lt hp hw)
  set r := ρ / 3 with hr
  have hr0 : 0 < r := by positivity
  rw [Metric.continuousAt_iff']
  intro ε hε
  have han : AnalyticAt ℂ (F p₀) w₀ := by
    refine DifferentiableOn.analyticAt (s := ball w₀ ρ) (fun w hw => ?_) (ball_mem_nhds _ hρ)
    exact (h2 _ _ (hmem _ _ (by simpa using hρ) hw)).differentiableWithinAt
  have h3 : ∀ᶠ w in 𝓝 w₀, dist (deriv (F p₀) w) (deriv (F p₀) w₀) < ε / 2 :=
    Metric.continuousAt_iff'.1 han.deriv.continuousAt _ (by positivity)
  have h4 : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ closedBall w₀ (2 * r), ‖F p z - F p₀ z‖ < ε / 2 * r := by
    refine (isCompact_closedBall w₀ (2 * r)).eventually_forall_of_forall_eventually fun z hz => ?_
    have hzS : (p₀, z) ∈ S := hmem _ _ (by simpa using hρ) (by
      rw [mem_closedBall] at hz; linarith)
    have h5 : ContinuousAt (fun q : ℂ × ℂ => F q.1 q.2 - F p₀ q.2) (p₀, z) := by
      refine (hc.continuousAt (hS.mem_nhds hzS)).sub ?_
      exact ContinuousAt.comp (g := F p₀) (f := Prod.snd) (h2 _ _ hzS).continuousAt
        continuousAt_snd
    have h7 : ‖F p₀ z - F p₀ z‖ < ε / 2 * r := by rw [sub_self, norm_zero]; positivity
    exact h5.norm.eventually (gt_mem_nhds h7)
  have h5 : ∀ᶠ p in 𝓝 p₀, dist p p₀ < ρ := ball_mem_nhds _ hρ
  have h6 : ∀ᶠ w in 𝓝 w₀, dist w w₀ < r := ball_mem_nhds _ hr0
  rw [nhds_prod_eq]
  filter_upwards [(h4.and h5).prod_mk (h3.and h6)] with q hq
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hq
  have h7 : ‖deriv (fun z => F q.1 z - F p₀ z) q.2‖ ≤ (ε / 2 * r) / r := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 ?_ fun z hz => ?_
    · refine DifferentiableOn.diffContOnCl fun z hz => ?_
      have hz' : dist z w₀ < ρ := by
        have h8 : z ∈ closedBall q.2 r := closure_ball_subset_closedBall hz
        rw [mem_closedBall] at h8
        have := dist_triangle z q.2 w₀
        linarith
      exact ((h2 _ _ (hmem _ _ a2 hz')).sub
        (h2 _ _ (hmem _ _ (by simpa using hρ) hz'))).differentiableWithinAt
    · refine (a1 z ?_).le
      rw [mem_sphere] at hz
      rw [mem_closedBall]
      have := dist_triangle z q.2 w₀
      linarith
  have hq2 : dist q.2 w₀ < ρ := by linarith
  have h8 : deriv (fun z => F q.1 z - F p₀ z) q.2 = deriv (F q.1) q.2 - deriv (F p₀) q.2 :=
    deriv_fun_sub (h2 _ _ (hmem _ _ a2 hq2)) (h2 _ _ (hmem _ _ (by simpa using hρ) hq2))
  rw [h8, mul_div_cancel_right₀ _ hr0.ne'] at h7
  calc dist (deriv (F q.1) q.2) (deriv (F p₀) w₀)
      ≤ dist (deriv (F q.1) q.2) (deriv (F p₀) q.2) + dist (deriv (F p₀) q.2) (deriv (F p₀) w₀) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (by rwa [dist_eq_norm]) a3
    _ = ε := by ring

/- A continuous function of two complex variables which is holomorphic in each of them is
strictly differentiable. -/
theorem hasStrictFDerivAt_uncurry {F : ℂ → ℂ → ℂ} {S : Set (ℂ × ℂ)} (hS : IsOpen S)
    (hc : ContinuousOn (Function.uncurry F) S)
    (h1 : ∀ p w, (p, w) ∈ S → DifferentiableAt ℂ (fun x => F x w) p)
    (h2 : ∀ p w, (p, w) ∈ S → DifferentiableAt ℂ (F p) w) {q : ℂ × ℂ} (hq : q ∈ S) :
    HasStrictFDerivAt (Function.uncurry F) (fderiv ℂ (Function.uncurry F) q) q := by
  have hswap : IsOpen (Prod.swap ⁻¹' S) := hS.preimage continuous_swap
  have hc2 := continuousAt_deriv_snd hS hc h2 (p₀ := q.1) (w₀ := q.2) hq
  have hc1' := continuousAt_deriv_snd (F := fun w p => F p w) hswap
    (hc.comp continuous_swap.continuousOn fun x hx => hx) (fun w p h => h1 p w h)
    (p₀ := q.2) (w₀ := q.1) hq
  have hc1 : ContinuousAt (fun x : ℂ × ℂ => deriv (fun y => F y x.2) x.1) q :=
    ContinuousAt.comp (g := fun x : ℂ × ℂ => deriv (fun y => F y x.1) x.2) (f := Prod.swap)
      (x := q) hc1' continuous_swap.continuousAt
  have hsm : Continuous fun c : ℂ => ContinuousLinearMap.toSpanSingleton ℂ c :=
    (ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).continuous
  have h := (hasStrictFDerivAt_uncurry_coprod (u := q) (f := F)
    (f₁ := fun p w => ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun y => F y w) p))
    (f₂ := fun p w => ContinuousLinearMap.toSpanSingleton ℂ (deriv (F p) w))
    (by filter_upwards [hS.mem_nhds hq] with x hx using (h1 _ _ hx).hasDerivAt.hasFDerivAt)
    (by filter_upwards [hS.mem_nhds hq] with x hx using (h2 _ _ hx).hasDerivAt.hasFDerivAt)
    (hsm.continuousAt.comp hc1) (hsm.continuousAt.comp hc2))
  rwa [← h.hasFDerivAt.fderiv] at h

/- A continuous function of two complex variables which is holomorphic in each of them is
differentiable. -/
theorem differentiableAt_uncurry {F : ℂ → ℂ → ℂ} {S : Set (ℂ × ℂ)} (hS : IsOpen S)
    (hc : ContinuousOn (Function.uncurry F) S)
    (h1 : ∀ p w, (p, w) ∈ S → DifferentiableAt ℂ (fun x => F x w) p)
    (h2 : ∀ p w, (p, w) ∈ S → DifferentiableAt ℂ (F p) w) {q : ℂ × ℂ} (hq : q ∈ S) :
    DifferentiableAt ℂ (Function.uncurry F) q :=
  (hasStrictFDerivAt_uncurry hS hc h1 h2 hq).hasFDerivAt.differentiableAt

/- The pairs at which `phiZero` is given by the product formula. -/
def nearPairs : Set (ℂ × ℂ) := {q | (q.1, q.1 * q.2) ∈ domZero}

theorem isOpen_nearPairs : IsOpen nearPairs :=
  isBDomain_zero.isOpen.preimage (by fun_prop : Continuous fun q : ℂ × ℂ => (q.1, q.1 * q.2))

theorem differentiableAt_uncurry_phiZero {q : ℂ × ℂ} (hq : q ∈ nearPairs) :
    DifferentiableAt ℂ (Function.uncurry phiZero) q := by
  refine differentiableAt_uncurry isOpen_nearPairs ?_ (fun p w h => ?_) (fun p w h => ?_) hq
  · exact isBDomain_zero.continuousOn_bCoord.comp
      (by fun_prop : Continuous fun q : ℂ × ℂ => (q.1, q.1 * q.2)).continuousOn fun x hx => hx
  · have hV : IsOpen {x : ℂ | (x, x * w) ∈ domZero} :=
      isBDomain_zero.isOpen.preimage (by fun_prop : Continuous fun x : ℂ => (x, x * w))
    exact ((isBDomain_zero.differentiableOn_bCoord hV (a := fun x => x) (w := fun x => x * w)
      (by fun_prop) (by fun_prop) fun _ hx => hx) p h).differentiableAt (hV.mem_nhds h)
  · exact ((differentiableOn_phiZero p) w h).differentiableAt ((isOpen_nearZero p).mem_nhds h)

/- Uniform version in the parameter: near `lam`, the coordinate `phiZero` inverts `psi` on a
common disc. -/
theorem exists_uniform_inverse {lam : ℂ} (hlam : lam ≠ 0) :
    ∃ δ > 0, ∀ᶠ μ in 𝓝 lam, μ ≠ 0 ∧ δ < rad μ ∧
      ∀ ζ ∈ ball (0 : ℂ) δ, (μ, psi μ ζ) ∈ nearPairs ∧ phiZero μ (psi μ ζ) = ζ := by
  have h0 : (lam, psi lam 0) ∈ nearPairs := by
    rw [(isInvCoord_psi hlam).zero]; exact zero_mem_nearZero hlam
  have hc : ContinuousAt (fun q : ℂ × ℂ => (q.1, psi q.1 q.2)) (lam, 0) :=
    continuousAt_fst.prodMk (continuousAt_uncurry_psi hlam (by simpa using rad_pos hlam))
  have h1 := hc.eventually (isOpen_nearPairs.mem_nhds h0)
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := h1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  have hδ' : 0 < min δ (rad lam / 2) := lt_min hδ (by have := rad_pos hlam; linarith)
  refine ⟨min δ (rad lam / 2), hδ', ?_⟩
  have hlt : min δ (rad lam / 2) < rad lam :=
    (min_le_right _ _).trans_lt (by have := rad_pos hlam; linarith)
  filter_upwards [hP, isOpen_ne.mem_nhds hlam, eventually_lt_rad hlam hlt] with μ h2 h3 h4
  have hmem : ∀ ζ ∈ ball (0 : ℂ) (min δ (rad lam / 2)), psi μ ζ ∈ nearZero μ := fun ζ hζ =>
    hPQ h2 (hball ζ (ball_subset_ball (min_le_left _ _) hζ))
  have hψ := (isInvCoord_psi h3).mono h4.le
  have hd : DifferentiableOn ℂ (fun ζ => phiZero μ (psi μ ζ)) (ball 0 (min δ (rad lam / 2))) :=
    (differentiableOn_phiZero μ).comp hψ.diff hmem
  have he : EqOn (fun ζ => phiZero μ (psi μ ζ)) (fun ζ => ζ) (ball 0 (min δ (rad lam / 2))) :=
    (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (differentiableOn_id.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
      (mem_ball_self hδ') (hψ.phiZero_comp h3 hδ')
  exact ⟨h3, h4, fun ζ hζ => ⟨hmem ζ hζ, he hζ⟩⟩

/- The inverse Boettcher coordinate is holomorphic in the parameter. -/
theorem differentiableAt_psi_param {lam ζ : ℂ} (hlam : lam ≠ 0) (hζ : ‖ζ‖ < rad lam) :
    DifferentiableAt ℂ (fun μ => psi μ ζ) lam := by
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hlam] with μ hμ using (isInvCoord_psi hμ).zero
  obtain ⟨δ, hδ, hev⟩ := exists_uniform_inverse hlam
  have hζ1 : ‖ζ‖ < 1 := hζ.trans_le (rad_le_one hlam)
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hζ1).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually (ball_mem_nhds (0 : ℂ) hδ)).exists
  simp only [Function.comp] at hn
  have hmemb : ζ ∈ ball (0 : ℂ) (rad lam) := by rw [mem_ball_zero_iff]; exact hζ
  set F : ℂ × ℂ → ℂ := fun q => phiZero q.1 ((cub q.1)^[n] q.2) with hF
  have hit : (cub lam)^[n] (psi lam ζ) = psi lam (ζ ^ 2 ^ n) :=
    (isInvCoord_psi hlam).iterate (rad_le_one hlam) hmemb n
  have hFd : DifferentiableAt ℂ F (lam, psi lam ζ) := by
    have h1 : DifferentiableAt ℂ (Function.uncurry phiZero) (lam, (cub lam)^[n] (psi lam ζ)) :=
      differentiableAt_uncurry_phiZero (by rw [hit]; exact (hev.self_of_nhds.2.2 _ hn).1)
    exact DifferentiableAt.comp (g := Function.uncurry phiZero)
      (f := fun q : ℂ × ℂ => (q.1, (cub q.1)^[n] q.2)) (lam, psi lam ζ) h1
      (differentiableAt_fst.prodMk (differentiable_uncurry_iterate n _))
  refine differentiableAt_of_implicit (F := F) (w := fun μ => psi μ ζ) (g := fun _ => ζ ^ 2 ^ n)
    hFd ?_ (differentiableAt_const _) ?_ ?_
  · exact ContinuousAt.comp (g := Function.uncurry psi) (f := fun μ => (μ, ζ))
      (continuousAt_uncurry_psi hlam hζ) (by fun_prop)
  · filter_upwards [hev, eventually_lt_rad hlam hζ] with μ h1 h2
    simp only [hF]
    rw [(isInvCoord_psi h1.1).iterate (rad_le_one h1.1) (by rwa [mem_ball_zero_iff]) n]
    exact (h1.2.2 _ hn).2
  · intro hb
    -- differentiate `F (lam, psi lam x) = x ^ 2 ^ n` at `ζ`
    have h1 : HasDerivAt (fun x => (lam, psi lam x)) (0, deriv (psi lam) ζ) ζ :=
      (hasDerivAt_const ζ lam).prodMk ((isInvCoord_psi hlam).hasDerivAt hmemb)
    have h2 := hFd.hasFDerivAt.comp_hasDerivAt ζ h1
    have h3 : (fun x => F (lam, psi lam x)) =ᶠ[𝓝 ζ] fun x => x ^ 2 ^ n := by
      have hc : ContinuousAt (fun x : ℂ => x ^ 2 ^ n) ζ := by fun_prop
      filter_upwards [hc.eventually (isOpen_ball.mem_nhds hn), isOpen_ball.mem_nhds hmemb]
        with x hx hx'
      simp only [hF]
      rw [(isInvCoord_psi hlam).iterate (rad_le_one hlam) hx' n]
      exact (hev.self_of_nhds.2.2 _ hx).2
    have h4 := h2.unique ((hasDerivAt_pow (2 ^ n) ζ).congr_of_eventuallyEq h3)
    have h5 : ((0 : ℂ), deriv (psi lam) ζ) = deriv (psi lam) ζ • ((0 : ℂ), (1 : ℂ)) := by simp
    rw [h5, map_smul, hb, smul_zero] at h4
    exact mul_ne_zero (by exact_mod_cast (pow_pos two_pos n).ne') (pow_ne_zero _ hζ0) h4.symm

/- The domain of `psi`. -/
def psiDom : Set (ℂ × ℂ) := {q | q.1 ≠ 0 ∧ ‖q.2‖ < rad q.1}

theorem isOpen_psiDom : IsOpen psiDom := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨lam, ζ⟩ ⟨hlam, hζ⟩
  simp only at hlam hζ
  obtain ⟨s, hs1, hs2⟩ := exists_between hζ
  have h1 : ∀ᶠ μ in 𝓝 lam, μ ≠ 0 ∧ s < rad μ := by
    filter_upwards [isOpen_ne.mem_nhds hlam, eventually_lt_rad hlam hs2] with μ a b using ⟨a, b⟩
  have h2 : ∀ᶠ x : ℂ in 𝓝 ζ, ‖x‖ < s := continuous_norm.continuousAt.eventually (gt_mem_nhds hs1)
  rw [nhds_prod_eq]
  filter_upwards [h1.prod_mk h2] with q hq using ⟨hq.1.1, hq.2.trans hq.1.2⟩

/- The inverse Boettcher coordinate is jointly holomorphic. -/
theorem hasStrictFDerivAt_uncurry_psi {q : ℂ × ℂ} (hq : q ∈ psiDom) :
    HasStrictFDerivAt (Function.uncurry psi) (fderiv ℂ (Function.uncurry psi) q) q :=
  hasStrictFDerivAt_uncurry isOpen_psiDom
    (fun x hx => (continuousAt_uncurry_psi hx.1 hx.2).continuousWithinAt)
    (fun _ _ h => differentiableAt_psi_param h.1 h.2)
    (fun p w h => ((isInvCoord_psi h.1).hasDerivAt (by
      rw [mem_ball_zero_iff]; exact h.2)).differentiableAt) hq

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
