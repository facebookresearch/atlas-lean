/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Param
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
import MathlibExt.Analysis.Complex.NormalFamilies
import MathlibExt.Topology.Geometric.JordanCurve

/-!
# Escape near the boundary and boundary injectivity
-/

@[expose] public section

/-!
## Escaping parameters near the frontier of a component
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- The iterates of the free critical point. -/
noncomputable def critIter (n : ℕ) (lam : ℂ) : ℂ := (cub lam)^[n] (crit lam)

theorem differentiable_critIter (n : ℕ) : Differentiable ℂ (critIter n) :=
  (differentiable_uncurry_iterate n).comp (differentiable_id.prodMk
    (by fun_prop : Differentiable ℂ fun μ : ℂ => -2 * μ / 3))

theorem critIter_succ (n : ℕ) (lam : ℂ) : critIter (n + 1) lam = cub lam (critIter n lam) :=
  Function.iterate_succ_apply' _ _ _

/- Once an iterate is large, all later iterates are larger. -/
theorem norm_critIter_le_of_le {lam : ℂ} {m n : ℕ} (hmn : m ≤ n)
    (h : ‖lam‖ + 2 ≤ ‖critIter m lam‖) :
    ‖lam‖ + 2 ≤ ‖critIter n lam‖ ∧ ‖critIter m lam‖ ≤ ‖critIter n lam‖ := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨h, le_rfl⟩
  | succ n _ ih =>
    have h1 := two_mul_norm_le_norm_cub ih.1
    rw [critIter_succ]
    have := norm_nonneg lam
    exact ⟨by linarith [ih.1], by linarith [ih.1, ih.2]⟩

/- The iterates grow geometrically once one of them is large. -/
theorem pow_mul_le_norm_critIter {lam : ℂ} {m : ℕ} (h : ‖lam‖ + 2 ≤ ‖critIter m lam‖) (k : ℕ) :
    2 ^ k * (‖lam‖ + 2) ≤ ‖critIter (m + k) lam‖ := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h1 := two_mul_norm_le_norm_cub (norm_critIter_le_of_le (Nat.le_add_right m k) h).1
    rw [← critIter_succ] at h1
    rw [pow_succ, ← add_assoc]; linarith

/- An iterate bounded on a circle is bounded inside. -/
theorem norm_critIter_le_of_sphere {x : ℂ} {r : ℝ} {n : ℕ} {C : ℝ}
    (h : ∀ y ∈ sphere x r, ‖critIter n y‖ ≤ C) {z : ℂ}
      (hz : z ∈ ball x r) : ‖critIter n z‖ ≤ C := by
  have hr : r ≠ 0 := by rintro rfl; simp at hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (differentiable_critIter n).diffContOnCl (by rwa [frontier_ball _ hr]) (subset_closure hz)

namespace IsParamComp

variable {U : Set ℂ}

/- Every frontier point of a component is a limit of parameters whose free critical point leaves
the disc of radius `‖lam‖ + 2`. -/
theorem exists_escape_near (h : IsParamComp U) {x : ℂ} (hx : x ∈ frontier U) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam ∈ ball x ε, ∃ n, ‖lam‖ + 2 < ‖critIter n lam‖ := by
  by_contra hcon
  push Not at hcon
  have hbd : ∀ n, ∀ y ∈ ball x ε, ‖critIter n y‖ ≤ ‖x‖ + ε + 2 := fun n y hy => by
    have h1 := hcon y hy n
    have h2 : ‖y‖ ≤ ‖x‖ + ε := by
      have := norm_sub_norm_le y x
      rw [mem_ball, dist_eq_norm] at hy
      linarith
    linarith
  obtain ⟨φ, hφ, g, hg, hlim⟩ := MathlibExt.Analysis.Complex.NormalFamilies.montel
    (isOpen_ball (x := x) (ε := ε)) critIter
    (fun n => (differentiable_critIter n).differentiableOn)
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      isOpen_ball (by positivity) hbd)
  obtain ⟨y, hy, hyU⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hx) _ (ball_mem_nhds x hε)
  have hzero : ∀ z ∈ ball x ε, z ∈ U → g z = 0 := fun z hz hzU =>
    tendsto_nhds_unique (hlim.tendsto_at hz)
      ((immBasin_subset z (h.subset hzU)).comp hφ.tendsto_atTop)
  have h1 : EqOn g 0 (ball x ε) :=
    (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball _ _).isPreconnected hy (by
        filter_upwards [isOpen_ball.mem_nhds hy, h.isOpen.mem_nhds hyU] with z a b
          using hzero z a b)
  have hxx := mem_ball_self (x := x) hε
  have h2 : Tendsto (fun k => critIter (φ k) x) atTop (𝓝 0) := by
    have := hlim.tendsto_at hxx
    rwa [h1 hxx] at this
  refine h.frontier_notMem hx (mem_paramSet_of_mem_closure
    (closure_mono h.subset (frontier_subset_closure hx)) ?_)
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), (x, z) ∈ trap :=
    (isOpen_trap.preimage (Continuous.prodMk_right x)).mem_nhds (zero_mem_trap x)
  obtain ⟨k, hk⟩ := (h2.eventually h3).exists
  exact mem_basin_iff.2 ⟨φ k, hk⟩

/- A bounded open set whose frontier lies in the union of the component and one of its frontier
points contains no frontier point of the component. -/
theorem disjoint_frontier_of_frontier_subset (h : IsParamComp U) {W : Set ℂ} (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) (hWf : ∀ y ∈ frontier W, y ∈ closure U) :
    Disjoint W (frontier U) := by
  rw [Set.disjoint_left]
  intro x hx hxf
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW x hx
  obtain ⟨lam, hl, m, hm⟩ := h.exists_escape_near hxf hε
  -- the iterates are bounded on the closure of the component
  have hbd : ∀ n, ∀ y ∈ closure U, ‖critIter n y‖ ≤ 7 / 2 + 2 := fun n => by
    have hc : IsClosed {y : ℂ | ‖critIter n y‖ ≤ 7 / 2 + 2} :=
      isClosed_le (differentiable_critIter n).continuous.norm continuous_const
    refine hc.closure_subset_iff.2 fun y hy => ?_
    have h1 := basin_subset_ball y ((iterate_mem_basin_iff n).2 (immBasin_subset y (h.subset hy)))
    have h2 := paramSet_subset (h.subset hy)
    rw [mem_ball_zero_iff] at h1 h2
    change ‖(cub y)^[n] (crit y)‖ ≤ _
    linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (7 / 2 + 2 : ℝ) (one_lt_two : (1 : ℝ) < 2)
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le hWb
    (differentiable_critIter (m + k)).diffContOnCl (fun y hy => hbd _ y (hWf y hy))
    (subset_closure (hball hl))
  have h2 := pow_mul_le_norm_critIter hm.le k
  have h5 : (2 : ℝ) ^ k ≤ 2 ^ k * (‖lam‖ + 2) :=
    le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg lam])
  linarith

end IsParamComp

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## The boundary map of the parametrization is injective
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- A holomorphic function on the disc which has the limit `p` at every point of an open arc of the
unit circle takes the value `p`. -/
theorem exists_eq_of_arc {Ψ g : ℂ → ℂ} {p ξ : ℂ} {δ : ℝ} (hd : DifferentiableOn ℂ Ψ (ball 0 1))
    (hlim : ∀ ζ ∈ sphere (0 : ℂ) 1, Tendsto Ψ (𝓝[ball 0 1] ζ) (𝓝 (g ζ)))
    (hξ : ξ ∈ sphere (0 : ℂ) 1) (hδ : 0 < δ)
    (harc : ∀ ζ ∈ sphere (0 : ℂ) 1, dist ζ ξ < δ → g ζ = p) : ∃ ζ ∈ ball (0 : ℂ) 1, Ψ ζ = p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / δ)
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 2 * Real.pi / δ).trans hN
  have hstep : 2 * Real.pi / N < δ := by
    rw [div_lt_iff₀ hδ] at hN; rw [div_lt_iff₀ hN0]; linarith
  set ω : ℕ → ℂ := fun k => Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) with hω
  have hωn : ∀ k, ‖ω k‖ = 1 := fun k => Complex.norm_exp_ofReal_mul_I _
  -- some rotation brings each boundary point into the arc
  have hrot : ∀ x ∈ sphere (0 : ℂ) 1, ∃ k < N, dist (ω k * x) ξ < δ := by
    intro x hx
    have hx0 : ‖x‖ = 1 := by simpa using hx
    have hξ0 : ‖ξ‖ = 1 := by simpa using hξ
    have hxne : x ≠ 0 := by rintro rfl; simp at hx0
    obtain ⟨α, hα0, hα1, hαe⟩ : ∃ α : ℝ, 0 ≤ α ∧ α < 2 * Real.pi ∧
        Complex.exp (α * Complex.I) = ξ / x := by
      have hn : ‖ξ / x‖ = 1 := by rw [norm_div, hξ0, hx0, div_one]
      have h1 : Complex.exp (Complex.arg (ξ / x) * Complex.I) = ξ / x := by
        have := Complex.norm_mul_exp_arg_mul_I (ξ / x)
        rwa [hn, Complex.ofReal_one, one_mul] at this
      rcases le_or_gt 0 (Complex.arg (ξ / x)) with h2 | h2
      · exact ⟨_, h2, by linarith [Complex.arg_le_pi (ξ / x), Real.pi_pos], h1⟩
      · refine ⟨Complex.arg (ξ / x) + 2 * Real.pi, by
          linarith [Complex.neg_pi_lt_arg (ξ / x), Real.pi_pos], by linarith, ?_⟩
        push_cast
        rw [add_mul, Complex.exp_add, h1, Complex.exp_two_pi_mul_I, mul_one]
    refine ⟨⌊α * N / (2 * Real.pi)⌋₊, ?_, ?_⟩
    · rw [Nat.floor_lt (by positivity), div_lt_iff₀ (by positivity)]
      nlinarith
    · set k := ⌊α * N / (2 * Real.pi)⌋₊ with hk
      have hk1 : (k : ℝ) ≤ α * N / (2 * Real.pi) := Nat.floor_le (by positivity)
      have hk2 : α * N / (2 * Real.pi) < k + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ (by positivity)] at hk1
      rw [div_lt_iff₀ (by positivity)] at hk2
      have h1 : dist (ω k * x) ξ = ‖Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) -
          Complex.exp (α * Complex.I)‖ := by
        rw [dist_eq_norm, hαe]
        have : ω k * x - ξ = (ω k - ξ / x) * x := by field_simp
        rw [this, norm_mul, hx0, mul_one]
      have h2 : ‖Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) -
          Complex.exp (α * Complex.I)‖ ≤ |2 * Real.pi * k / N - α| := by
        have h3 : Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) -
            Complex.exp (α * Complex.I) = Complex.exp (α * Complex.I) *
            (Complex.exp (((2 * Real.pi * k / N - α : ℝ) : ℂ) * Complex.I) - 1) := by
          rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
        rw [h3, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm _ Complex.I]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le
      rw [h1]
      refine h2.trans_lt (lt_of_lt_of_le ?_ hstep.le)
      rw [abs_lt]
      constructor
      · rw [neg_lt_sub_iff_lt_add, ← sub_lt_iff_lt_add, lt_div_iff₀ hN0, sub_mul,
          div_mul_cancel₀ _ hN0.ne']
        linarith
      · have h4 : 2 * Real.pi * k / N ≤ α := by rw [div_le_iff₀ hN0]; linarith
        have : 0 < 2 * Real.pi / N := by positivity
        linarith
  have hωb : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, ω k * z ∈ ball (0 : ℂ) 1 := fun k z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_mul, hωn, one_mul]
  set F : ℂ → ℂ := fun z => ∏ k ∈ Finset.range N, (Ψ (ω k * z) - p) with hF
  have hFd : DifferentiableOn ℂ F (ball 0 1) := by
    refine DifferentiableOn.fun_finsetProd fun k _ => ?_
    exact ((hd.comp (by fun_prop) (hωb k)).sub_const p)
  have hle : ‖F 0‖ ≤ 0 := by
    refine norm_le_of_boundary isOpen_ball isBounded_ball hFd (fun x hx ε hε => ?_)
      (mem_ball_self one_pos)
    rw [frontier_ball _ one_ne_zero] at hx
    have hx0 : ‖x‖ = 1 := by simpa using hx
    have h1 : Tendsto F (𝓝[ball 0 1] x) (𝓝 (∏ k ∈ Finset.range N, (g (ω k * x) - p))) := by
      refine tendsto_finsetProd _ fun k _ => ?_
      refine ((hlim (ω k * x) (by simp [hωn, hx0])).comp ?_).sub_const p
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall (hωb k)⟩
      exact ((continuous_const.mul continuous_id).tendsto x).mono_left nhdsWithin_le_nhds
    obtain ⟨k, hk, hkd⟩ := hrot x hx
    rw [Finset.prod_eq_zero (Finset.mem_range.2 hk)
      (by rw [harc _ (by simp [hωn, hx0]) hkd, sub_self])] at h1
    have h2 := h1.norm
    rw [norm_zero] at h2
    filter_upwards [h2.eventually (gt_mem_nhds (show (0 : ℝ) < 0 + ε by linarith))] with z hz
    exact hz.le
  have h3 : F 0 = 0 := norm_le_zero_iff.1 hle
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h3
  exact hcon _ (hωb k 0 (mem_ball_self one_pos)) (sub_eq_zero.1 hk)

/- A radius of the disc, continued by the boundary value. -/
private noncomputable def radius (Ψ : ℂ → ℂ) (p ζ : ℂ) (s : ℝ) : ℂ :=
  if s < 1 then Ψ (s * ζ) else p

private theorem continuousOn_radius {Ψ : ℂ → ℂ} {p ζ : ℂ} (hd : DifferentiableOn ℂ Ψ (ball 0 1))
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (hlim : Tendsto Ψ (𝓝[ball 0 1] ζ) (𝓝 p)) :
    ContinuousOn (radius Ψ p ζ) (Icc 0 1) := by
  have hn : ‖ζ‖ = 1 := by simpa using hζ
  have hmem : ∀ s ∈ Ico (0 : ℝ) 1, (s : ℂ) * ζ ∈ ball (0 : ℂ) 1 := fun s hs => by
    rw [mem_ball_zero_iff, norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact hs.2
  intro s hs
  rcases hs.2.eq_or_lt with rfl | hs1
  · have h1 : radius Ψ p ζ 1 = p := by simp [radius]
    rw [ContinuousWithinAt, h1]
    have h2 : Icc (0 : ℝ) 1 = insert 1 (Ico 0 1) := by
      rw [insert_eq, union_comm, Ico_union_right zero_le_one]
    rw [h2, nhdsWithin_insert, tendsto_sup]
    refine ⟨?_, ?_⟩
    · rw [tendsto_pure_left]; intro V hV; rw [h1]; exact mem_of_mem_nhds hV
    · have h3 : Tendsto (fun s : ℝ => (s : ℂ) * ζ) (𝓝[Ico 0 1] 1) (𝓝[ball 0 1] ζ) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hmem⟩
        have h4 := (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * ζ).tendsto 1
        simp only [Complex.ofReal_one, one_mul] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      refine (hlim.comp h3).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [radius, hs.2]
  · have hm := hmem s ⟨hs.1, hs1⟩
    have h1 : ContinuousAt (fun s : ℝ => Ψ (s * ζ)) s :=
      ContinuousAt.comp (g := Ψ) (f := fun s : ℝ => (s : ℂ) * ζ)
        ((hd.differentiableAt (isOpen_ball.mem_nhds hm)).continuousAt) (by fun_prop)
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [gt_mem_nhds hs1] with u hu
    simp [radius, hu]

/- The boundary values of the parametrization at distinct boundary points are distinct. -/
theorem IsParam.injOn_boundary {U : Set ℂ} {Ψ Θ g : ℂ → ℂ} (h : IsParam U Ψ Θ)
    (hlim : ∀ ζ ∈ sphere (0 : ℂ) 1, Tendsto Ψ (𝓝[ball 0 1] ζ) (𝓝 (g ζ))) :
    InjOn g (sphere (0 : ℂ) 1) := by
  intro ζ₁ h₁ ζ₂ h₂ he
  by_contra hne
  have hn₁ : ‖ζ₁‖ = 1 := by simpa using h₁
  have hn₂ : ‖ζ₂‖ = 1 := by simpa using h₂
  set p := g ζ₁ with hp
  -- boundary values are frontier points
  have hgf : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ∈ closure U ∧ g ζ ∉ U := by
    intro ζ hζ
    have hne : (𝓝[ball (0 : ℂ) 1] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hζ)
    refine ⟨mem_closure_of_tendsto (hlim ζ hζ)
      (eventually_nhdsWithin_of_forall fun x hx => h.maps hx), fun hU => ?_⟩
    have h2 := ((h.diff_inv.differentiableAt (h.comp.isOpen.mem_nhds hU)).continuousAt.tendsto).comp
      (hlim ζ hζ)
    have h3 : Tendsto (fun x => Θ (Ψ x)) (𝓝[ball 0 1] ζ) (𝓝 ζ) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun x hx => (h.left_inv x hx).symm)
    have h4 := h.maps_inv hU
    rw [tendsto_nhds_unique h2 h3, mem_ball_zero_iff] at h4
    have h5 : ‖ζ‖ = 1 := by simpa using hζ
    linarith
  have hpU := (hgf ζ₁ h₁).2
  have hpc := (hgf ζ₁ h₁).1
  have hmem : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ s ∈ Ico (0 : ℝ) 1, (s : ℂ) * ζ ∈ ball (0 : ℂ) 1 :=
    fun ζ hζ s hs => by
      rw [mem_ball_zero_iff, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hs.1]
      exact hs.2
  have hinjΨ : InjOn Ψ (ball 0 1) := fun a ha b hb hab => by
    rw [← h.left_inv a ha, ← h.left_inv b hb, hab]
  -- the closed curve
  set ρ : ℂ → ℝ := fun w => (1 - w.re) / 2 with hρ
  have hρm : ∀ w ∈ sphere (0 : ℂ) 1, ρ w ∈ Icc (0 : ℝ) 1 := fun w hw => by
    have hw' : ‖w‖ = 1 := by simpa using hw
    have := Complex.abs_re_le_norm w
    rw [hw', abs_le] at this
    constructor <;> simp only [hρ] <;> linarith
  have hc₁ := continuousOn_radius (p := p) h.diff h₁ (hlim ζ₁ h₁)
  have hc₂ := continuousOn_radius (p := p) h.diff h₂ (he ▸ hlim ζ₂ h₂)
  set f : sphere (0 : ℂ) 1 → ℂ := fun w =>
    if 0 ≤ (w : ℂ).im then radius Ψ p ζ₁ (ρ w) else radius Ψ p ζ₂ (ρ w) with hf
  have hre : ∀ w ∈ sphere (0 : ℂ) 1, w.im = 0 → w.re = 1 ∨ w.re = -1 := fun w hw hi => by
    have hw' : ‖w‖ = 1 := by simpa using hw
    have h1 : w.re ^ 2 = 1 := by
      have := Complex.sq_norm w
      rw [hw', Complex.normSq_apply, hi] at this; nlinarith
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [h1, one_pow])
  have hfc : Continuous f := by
    have hρc : Continuous fun w : sphere (0 : ℂ) 1 => ρ w := by simp only [hρ]; fun_prop
    refine Continuous.if_le (hc₁.comp_continuous hρc fun w => hρm w w.2)
      (hc₂.comp_continuous hρc fun w => hρm w w.2) continuous_const (by fun_prop) fun w hw => ?_
    rcases hre w w.2 hw.symm with h1 | h1
    · have : ρ w = 0 := by simp [hρ, h1]
      rw [this]; simp [radius]
    · have : ρ w = 1 := by simp only [hρ, h1]; norm_num
      rw [this]; simp [radius]
  have hradU : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ s ∈ Icc (0 : ℝ) 1, radius Ψ p ζ s ∈ U ↔ s < 1 :=
    fun ζ hζ s hs => by
      by_cases h1 : s < 1
      · simp only [radius, h1, ite_true, iff_true]; exact h.maps (hmem ζ hζ s ⟨hs.1, h1⟩)
      · simp only [radius, h1, ite_false, iff_false]; exact hpU
  have hradval : ∀ ζ : ℂ, ∀ s : ℝ, s < 1 → radius Ψ p ζ s = Ψ (s * ζ) := fun ζ s hs => by
    simp [radius, hs]
  have hnormeq : ∀ ζ ζ' : ℂ, ‖ζ‖ = 1 → ‖ζ'‖ = 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      radius Ψ p ζ s = radius Ψ p ζ' s' → s = s' ∧ (s < 1 → (s : ℂ) * ζ = s' * ζ') := by
    intro ζ ζ' hζ hζ' s hs s' hs' hee
    have h1 := hradU ζ hζ s hs
    have h2 := hradU ζ' hζ' s' hs'
    rw [hee] at h1
    by_cases h3 : s < 1
    · have h4 := h2.1 (h1.2 h3)
      rw [hradval _ _ h3, hradval _ _ h4] at hee
      have h5 := hinjΨ (hmem ζ hζ s ⟨hs.1, h3⟩) (hmem ζ' hζ' s' ⟨hs'.1, h4⟩) hee
      have h6 := congrArg norm h5
      rw [norm_mul, norm_mul, hζ, hζ', mul_one, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1, abs_of_nonneg hs'.1] at h6
      exact ⟨h6, fun _ => h5⟩
    · have h4 : ¬ s' < 1 := fun h4 => h3 (h1.1 (h2.2 h4))
      exact ⟨by linarith [hs.2, hs'.2, not_lt.1 h3, not_lt.1 h4], fun h5 => absurd h5 h3⟩
  have hcross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      radius Ψ p ζ₁ s = radius Ψ p ζ₂ s' → s = s' ∧ (s = 0 ∨ s = 1) := by
    intro s hs s' hs' hee
    obtain ⟨h1, h2⟩ := hnormeq ζ₁ ζ₂ hn₁ hn₂ s hs s' hs' hee
    refine ⟨h1, ?_⟩
    by_contra hcon
    push Not at hcon
    have h3 := h2 (lt_of_le_of_ne hs.2 hcon.2)
    rw [← h1] at h3
    exact hne (mul_left_cancel₀ (by exact_mod_cast hcon.1) h3)
  -- points of the circle are determined by the parameter and the half
  have hwdet : ∀ w ∈ sphere (0 : ℂ) 1, ∀ w' ∈ sphere (0 : ℂ) 1, ρ w = ρ w' →
      (w.im = w'.im ∨ w.im = -w'.im) := by
    intro w hw w' hw' hr
    have h1 : ‖w‖ = 1 := by simpa using hw
    have h2 : ‖w'‖ = 1 := by simpa using hw'
    have h3 := Complex.sq_norm w
    have h4 := Complex.sq_norm w'
    rw [h1, Complex.normSq_apply] at h3
    rw [h2, Complex.normSq_apply] at h4
    have h5 : w.re = w'.re := by simp only [hρ] at hr; linarith
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [h5] at h3; nlinarith
  have hreeq : ∀ w w' : ℂ, ρ w = ρ w' → w.re = w'.re := fun w w' hr => by
    simp only [hρ] at hr; linarith
  have hend : ∀ w ∈ sphere (0 : ℂ) 1, (ρ w = 0 ∨ ρ w = 1) → w.im = 0 := fun w hw hr => by
    have h1 : ‖w‖ = 1 := by simpa using hw
    have h3 := Complex.sq_norm w
    rw [h1, Complex.normSq_apply] at h3
    have h4 : w.re ^ 2 = 1 := by
      rcases hr with hr | hr <;> simp only [hρ] at hr
      · have : w.re = 1 := by linarith
        rw [this]; norm_num
      · have : w.re = -1 := by linarith
        rw [this]; norm_num
    have h5 : w.im ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 h5
  have hfi : Function.Injective f := by
    rintro ⟨w, hw⟩ ⟨w', hw'⟩ hee
    apply Subtype.ext
    simp only [hf] at hee
    by_cases a : 0 ≤ w.im <;> by_cases b : 0 ≤ w'.im
    · simp only [a, b, ite_true] at hee
      have h1 := (hnormeq _ _ hn₁ hn₁ _ (hρm w hw) _ (hρm w' hw') hee).1
      refine Complex.ext (hreeq _ _ h1) ?_
      rcases hwdet w hw w' hw' h1 with h2 | h2 <;> linarith
    · simp only [a, b, ite_true, ite_false] at hee
      obtain ⟨h1, h2⟩ := hcross _ (hρm w hw) _ (hρm w' hw') hee
      exact absurd (hend w' hw' (h1 ▸ h2)).ge b
    · simp only [a, b, ite_true, ite_false] at hee
      obtain ⟨h1, h2⟩ := hcross _ (hρm w' hw') _ (hρm w hw) hee.symm
      exact absurd (hend w hw (h1 ▸ h2)).ge a
    · simp only [a, b, ite_false] at hee
      have h1 := (hnormeq _ _ hn₂ hn₂ _ (hρm w hw) _ (hρm w' hw') hee).1
      refine Complex.ext (hreeq _ _ h1) ?_
      rcases hwdet w hw w' hw' h1 with h2 | h2 <;> linarith
  -- the range of the curve
  have hrange : ∀ y ∈ range f, y = p ∨ ∃ s ∈ Ico (0 : ℝ) 1, y = Ψ (s * ζ₁) ∨ y = Ψ (s * ζ₂) := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    have h1 := hρm w hw
    simp only [hf]
    by_cases h2 : ρ w < 1
    · refine Or.inr ⟨ρ w, ⟨h1.1, h2⟩, ?_⟩
      split_ifs
      · exact Or.inl (hradval _ _ h2)
      · exact Or.inr (hradval _ _ h2)
    · left; simp [radius, h2]
  have hrU : ∀ y ∈ range f, y ∈ closure U := fun y hy => by
    rcases hrange y hy with rfl | ⟨s, hs, rfl | rfl⟩
    · exact hpc
    · exact subset_closure (h.maps (hmem _ hn₁ s hs))
    · exact subset_closure (h.maps (hmem _ hn₂ s hs))
  have h0r : Ψ 0 ∈ range f := by
    refine ⟨⟨1, by simp⟩, ?_⟩
    simp [hf, hρ, radius]
  obtain ⟨W, V, hWo, -, hWc, -, hWb, -, -, hWV, hWf, -⟩ :=
    MathlibExt.Topology.Geometric.JordanSchoenfliesWanted.jordan_curve_separation f hfc hfi
  have hWdis := h.comp.disjoint_frontier_of_frontier_subset hWo hWb (by rw [hWf]; exact hrU)
  -- the bounded side is contained in the component
  have hWU : W ⊆ U := by
    have h1 : (W ∩ U).Nonempty := by
      have h2 : Ψ 0 ∈ closure W := frontier_subset_closure (hWf ▸ h0r)
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h2 U h.comp.isOpen (h.maps (mem_ball_self one_pos))
      exact ⟨y, hy2, hy1⟩
    refine hWc.isPreconnected.subset_of_closure_inter_subset h.comp.isOpen h1 fun y hy => ?_
    by_contra h2
    exact Set.disjoint_left.1 hWdis hy.2 (h.comp.isOpen.frontier_eq ▸ ⟨hy.1, h2⟩)
  have hWrange : ∀ y ∈ W, y ∉ range f := fun y hy hyr => by
    have : y ∈ (range f)ᶜ := hWV ▸ Or.inl hy
    exact this hyr
  have hWcl : closure W ⊆ W ∪ range f := fun y hy => by
    by_cases h1 : y ∈ W
    · exact Or.inl h1
    · exact Or.inr (hWf ▸ hWo.frontier_eq ▸ ⟨hy, h1⟩)
  -- a point off the two radii
  have hrad1 : ∀ s ∈ Ico (0 : ℝ) 1, Ψ (s * ζ₁) ∈ range f ∧ Ψ (s * ζ₂) ∈ range f := by
    intro s hs
    have hw : ∀ e : ℝ, (e = 1 ∨ e = -1) → ∃ w ∈ sphere (0 : ℂ) 1, ρ w = s ∧
        w.im = e * √(1 - (1 - 2 * s) ^ 2) := fun e he => by
      have h1 : 0 ≤ 1 - (1 - 2 * s) ^ 2 := by nlinarith [hs.1, hs.2]
      refine ⟨⟨1 - 2 * s, e * √(1 - (1 - 2 * s) ^ 2)⟩, ?_, by simp only [hρ]; ring, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      have h2 : ‖(⟨1 - 2 * s, e * √(1 - (1 - 2 * s) ^ 2)⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h3 := Real.mul_self_sqrt h1
        have h4 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
        nlinarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    constructor
    · obtain ⟨w, hw, hr, hi⟩ := hw 1 (Or.inl rfl)
      refine ⟨⟨w, hw⟩, ?_⟩
      have : 0 ≤ w.im := by rw [hi]; positivity
      simp only [hf, this, ite_true, hr, hradval _ _ hs.2]
    · rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0]; simpa using h0r
      obtain ⟨w, hw, hr, hi⟩ := hw (-1) (Or.inr rfl)
      refine ⟨⟨w, hw⟩, ?_⟩
      have h3 : 0 < 1 - (1 - 2 * s) ^ 2 := by nlinarith [hs.2]
      have : ¬ 0 ≤ w.im := by
        rw [hi, not_le]; have := Real.sqrt_pos.2 h3; linarith
      simp only [hf, this, ite_false, hr, hradval _ _ hs.2]
  obtain ⟨y₀, hy₀⟩ := hWc.nonempty
  have hyne : ∀ y ∈ W, Θ y ≠ 0 := fun y hy h0 => by
    apply hWrange y hy
    rw [← h.right_inv y (hWU hy), h0]; exact h0r
  have hy₀U := hWU hy₀
  have hΘc : ContinuousAt Θ y₀ :=
    (h.diff_inv.differentiableAt (h.comp.isOpen.mem_nhds hy₀U)).continuousAt
  -- whole radii through points of the bounded side stay there
  have hstay : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ s ∈ Ioo (0 : ℝ) 1, Ψ (s * ζ) ∈ W →
      ∀ u ∈ Ioo (0 : ℝ) 1, Ψ (u * ζ) ∈ W := by
    intro ζ hζ s hs hsW u hu
    have h1 : ζ ≠ ζ₁ := by
      rintro rfl; exact hWrange _ hsW (hrad1 s ⟨hs.1.le, hs.2⟩).1
    have h2 : ζ ≠ ζ₂ := by
      rintro rfl; exact hWrange _ hsW (hrad1 s ⟨hs.1.le, hs.2⟩).2
    have hoff : ∀ v ∈ Ioo (0 : ℝ) 1, Ψ (v * ζ) ∉ range f := by
      intro v hv hvr
      have hvb := hmem ζ hζ v ⟨hv.1.le, hv.2⟩
      have hvU := h.maps hvb
      have hsame : ∀ ζ' : ℂ, ‖ζ'‖ = 1 → ∀ v' ∈ Ico (0 : ℝ) 1, Ψ (v * ζ) = Ψ (v' * ζ') → ζ = ζ' := by
        intro ζ' hζ' v' hv' hee
        have h5 := hinjΨ hvb (hmem ζ' hζ' v' hv') hee
        have h6 := congrArg norm h5
        rw [norm_mul, norm_mul, hζ, hζ', mul_one, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv.1.le, abs_of_nonneg hv'.1] at h6
        rw [← h6] at h5
        exact mul_left_cancel₀ (by exact_mod_cast hv.1.ne') h5
      rcases hrange _ hvr with h3 | ⟨v', hv', h3 | h3⟩
      · rw [h3] at hvU; exact hpU hvU
      · exact h1 (hsame _ hn₁ v' hv' h3)
      · exact h2 (hsame _ hn₂ v' hv' h3)
    have hpre : IsPreconnected ((fun v : ℝ => Ψ (v * ζ)) '' Ioo 0 1) :=
      isPreconnected_Ioo.image _ (h.diff.continuousOn.comp (by fun_prop)
        fun v hv => hmem ζ hζ v ⟨hv.1.le, hv.2⟩)
    have h3 := hpre.subset_of_closure_inter_subset hWo ⟨_, ⟨s, hs, rfl⟩, hsW⟩ (by
      rintro y ⟨hy1, v, hv, rfl⟩
      exact (hWcl hy1).resolve_right (hoff v hv))
    exact h3 ⟨u, hu, rfl⟩
  -- the boundary values on an arc are all equal to `p`
  set r₀ := ‖Θ y₀‖ with hr₀
  have hr₀0 : 0 < r₀ := norm_pos_iff.2 (hyne y₀ hy₀)
  have hr₀1 : r₀ < 1 := by have := h.maps_inv hy₀U; rwa [mem_ball_zero_iff] at this
  set ξ : ℂ := Θ y₀ / r₀ with hξ
  have hξn : ‖ξ‖ = 1 := by
    rw [hξ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀0, ← hr₀,
      div_self hr₀0.ne']
  have hξe : (r₀ : ℂ) * ξ = Θ y₀ := by
    rw [hξ]; have : (r₀ : ℂ) ≠ 0 := by exact_mod_cast hr₀0.ne'
    field_simp
  have hcξ : ContinuousAt (fun x : ℂ => Ψ (r₀ * x)) ξ :=
    ContinuousAt.comp (g := Ψ) (f := fun x : ℂ => (r₀ : ℂ) * x)
      (h.diff.differentiableAt (isOpen_ball.mem_nhds
        (hmem ξ hξn r₀ ⟨hr₀0.le, hr₀1⟩))).continuousAt (by fun_prop)
  have hξW : Ψ (r₀ * ξ) ∈ W := by rw [hξe, h.right_inv y₀ hy₀U]; exact hy₀
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.1 (hcξ.eventually (hWo.mem_nhds hξW))
  obtain ⟨x, hx, hxe⟩ := exists_eq_of_arc h.diff hlim (p := p) (ξ := ξ) (δ := δ)
    (by simpa using hξn) hδ fun ζ hζ hd => by
      have hζn : ‖ζ‖ = 1 := by simpa using hζ
      have h1 := hstay ζ hζn r₀ ⟨hr₀0, hr₀1⟩ (hδb ζ hd)
      have h2 : Tendsto (fun s : ℝ => (s : ℂ) * ζ) (𝓝[Ioo 0 1] 1) (𝓝[ball 0 1] ζ) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall
          fun s hs => hmem ζ hζn s ⟨hs.1.le, hs.2⟩⟩
        have h4 := (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * ζ).tendsto 1
        simp only [Complex.ofReal_one, one_mul] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      have hne : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.1 ?_
        rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one
      have h3 : g ζ ∈ closure W := mem_closure_of_tendsto ((hlim ζ hζ).comp h2)
        (eventually_nhdsWithin_of_forall fun s hs => h1 s hs)
      rcases hWcl h3 with h4 | h4
      · exact absurd (hWU h4) (hgf ζ hζ).2
      · rcases hrange _ h4 with h5 | ⟨s, hs, h5 | h5⟩
        · exact h5
        · exact absurd (h5 ▸ h.maps (hmem _ hn₁ s hs)) (hgf ζ hζ).2
        · exact absurd (h5 ▸ h.maps (hmem _ hn₂ s hs)) (hgf ζ hζ).2
  have hxU := h.maps hx
  rw [hxe] at hxU
  exact hpU hxU

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
