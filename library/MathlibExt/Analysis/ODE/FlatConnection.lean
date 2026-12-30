/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
import MathlibExt.Analysis.ODE.SmoothDependence

/-!
# Local parallel sections of a flat connection

Let `E` and `W` be finite-dimensional real normed spaces and let `D ⊆ E` be open. A `Cⁿ` map
`Ω : E → E →L[ℝ] W →L[ℝ] W` on `D` is the connection form of the connection `d + Ω` on the trivial
bundle over `D` with fibre `W`. Its curvature at `y ∈ D` sends `u` and `v` in `E` to
`DΩ(y)(u)(v) - DΩ(y)(v)(u) + Ω(y)(u) ∘ Ω(y)(v) - Ω(y)(v) ∘ Ω(y)(u)`, and the connection is flat if
its curvature vanishes at every point of `D`. A map `g : E → W` is parallel on a set if
`Dg(y)(u) = -Ω(y)(u)(g(y))` for every point `y` of the set and every `u`.

## Main results

* `FlatConnection.exists_ball_parallel_section`: around each point of `D` there is a ball on which
  a flat `Cⁿ` connection, `1 ≤ n ≤ ∞`, has a `Cⁿ` parallel section with any prescribed value at the
  centre.
* `FlatConnection.exists_ball_parallel_frame`: for a flat connection form with values in a
  finite-dimensional associative algebra, there are on such a ball a `Cⁿ` solution `G` of the
  parallel equation and a `Cⁿ` left inverse `K` of `G`.
-/

@[expose] public section

open Set Metric
open scoped Topology ContDiff

namespace FlatConnection

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Let `Ω` be a flat connection form and `γ` a parallel transport along the segment from `y` to
`y + w`. If `q` vanishes at time `0` and satisfies the equation of the variation of `γ` when `w`
varies in the direction `u`, then its value at time `1` is `-Ω(y + w)(u)(γ(1))`. -/
private theorem variation_eq_of_flat {D : Set E} {Ω : E → E →L[ℝ] W →L[ℝ] W}
    (hΩ : ∀ y ∈ D, DifferentiableAt ℝ Ω y)
    (hflat : ∀ y ∈ D, ∀ u v, fderiv ℝ Ω y u v - fderiv ℝ Ω y v u +
      ((Ω y u).comp (Ω y v) - (Ω y v).comp (Ω y u)) = 0)
    {y w u : E} {γ q : ℝ → W} (hD : ∀ s ∈ Icc (0 : ℝ) 1, y + s • w ∈ D)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ (-Ω (y + s • w) w (γ s)) s)
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt q (-(fderiv ℝ Ω (y + s • w) (s • u) w (γ s) +
      Ω (y + s • w) u (γ s) + Ω (y + s • w) w (q s))) s) (hq0 : q 0 = 0) :
    q 1 = -Ω (y + w) u (γ 1) := by
  -- `h` solves the parallel equation along the segment and vanishes at time `0`.
  let h : ℝ → W := fun s ↦ q s + s • Ω (y + s • w) u (γ s)
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ y + t • w) w s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const w).const_add y
  have hh : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt h (-Ω (y + s • w) w (h s)) s := by
    intro s hs
    have h1 : HasDerivAt (Ω ∘ fun t ↦ y + t • w) (fderiv ℝ Ω (y + s • w) w) s :=
      HasFDerivAt.comp_hasDerivAt (l := Ω) s (hΩ _ (hD s hs)).hasFDerivAt (hline s)
    have h2 := (h1.clm_apply (hasDerivAt_const s u)).clm_apply (hγ s hs)
    refine ((hq s hs).add ((hasDerivAt_id s).fun_smul h2)).congr_deriv ?_
    have h3 := congrArg (fun L ↦ L (γ s)) (hflat _ (hD s hs) w u)
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, zero_apply] at h3
    simp only [h, map_smul, map_add, smul_apply, map_zero, add_zero, id, one_smul, map_neg,
      Function.comp_apply]
    linear_combination (norm := module) s • h3
  have hcont : ContinuousOn (fun s : ℝ ↦ Ω (y + s • w) w) (Icc 0 1) := by
    intro s hs
    have h1 : ContinuousAt (Ω ∘ fun t : ℝ ↦ y + t • w) s :=
      ContinuousAt.comp (g := Ω) (hΩ _ (hD s hs)).continuousAt (hline s).continuousAt
    exact (h1.clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have h0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := h) (K := K)
    (fun s hs ↦ (hh s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hh s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [h, hq0])
    (fun s hs ↦ by
      rw [norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hK s (Ico_subset_Icc_self hs)) (norm_nonneg _)))
    1 ⟨zero_le_one, le_rfl⟩
  simpa [h, add_eq_zero_iff_eq_neg] using h0

/-- For a continuous connection form, parallel transport along the line `t ↦ y + t • w` exists for
`-1 < t < 2` if the line stays in the domain for `-1 ≤ t ≤ 2`. -/
private theorem exists_transport [CompleteSpace W] {D : Set E} {Ω : E → E →L[ℝ] W →L[ℝ] W}
    (hΩ : ContinuousOn Ω D) {y w : E} (hD : ∀ t ∈ Icc (-1 : ℝ) 2, y + t • w ∈ D) (w₀ : W) :
    ∃ γ : ℝ → W, γ 0 = w₀ ∧
      ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt γ (-Ω (y + t • w) w (γ t)) t := by
  have h12 : (-1 : ℝ) ≤ 2 := by norm_num
  let c : ℝ → ℝ := fun t ↦ projIcc (-1 : ℝ) 2 h12 t
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hB : Continuous fun t ↦ -Ω (y + c t • w) w := by
    refine Continuous.neg (Continuous.clm_apply ?_ continuous_const)
    exact hΩ.comp_continuous (by fun_prop) fun t ↦ hD _ (projIcc (-1 : ℝ) 2 h12 t).2
  obtain ⟨γ, ⟨h0, hγ⟩, -⟩ := ODE.existsUnique_hasDerivAt_eq_continuousLinearMap _ 0 w₀ hB
  refine ⟨γ, h0, fun t ht ↦ ?_⟩
  have hct : c t = t := by simp only [c, projIcc_of_mem h12 (Ioo_subset_Icc_self ht)]
  simpa only [hct, neg_apply] using hγ t

/-- The derivative of the vector field `(y, w, g) ↦ (w, 0, -Ω(y)(w)(g))`, whose integral curves
are the parallel transports along lines. -/
private theorem fderiv_transportField {Ω : E → E →L[ℝ] W →L[ℝ] W} {p : E × E × W}
    (hΩ : DifferentiableAt ℝ Ω p.1) (δ : E × E × W) :
    fderiv ℝ (fun p : E × E × W ↦ (p.2.1, (0 : E), -Ω p.1 p.2.1 p.2.2)) p δ =
      (δ.2.1, 0, -(fderiv ℝ Ω p.1 δ.1 p.2.1 p.2.2 + Ω p.1 δ.2.1 p.2.2 + Ω p.1 p.2.1 δ.2.2)) := by
  have h1 : HasFDerivAt (fun p : E × E × W ↦ Ω p.1)
      ((fderiv ℝ Ω p.1).comp (ContinuousLinearMap.fst ℝ E (E × W))) p :=
    hΩ.hasFDerivAt.comp p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : E × E × W ↦ p.2.1)
      ((ContinuousLinearMap.fst ℝ E W).comp (ContinuousLinearMap.snd ℝ E (E × W))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : E × E × W ↦ p.2.2)
      ((ContinuousLinearMap.snd ℝ E W).comp (ContinuousLinearMap.snd ℝ E (E × W))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  rw [(h2.prodMk ((hasFDerivAt_const (0 : E) p).prodMk
    ((h1.clm_apply h2).clm_apply h3).fun_neg)).fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, zero_apply, neg_apply,
    add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Prod.mk.injEq, true_and, neg_inj]
  abel

variable [FiniteDimensional ℝ E]

/-- **Local parallel sections of a flat connection.** Let `E` and `W` be finite-dimensional real
normed spaces, let `D ⊆ E` be open, let `1 ≤ n ≤ ∞`, and let `Ω` be a `Cⁿ` map from `D` to the
continuous linear maps from `E` to `W →L[ℝ] W` with
`DΩ(y)(u)(v) - DΩ(y)(v)(u) + Ω(y)(u) ∘ Ω(y)(v) - Ω(y)(v) ∘ Ω(y)(u) = 0` for all `y ∈ D` and
`u, v ∈ E`: the connection `d + Ω` on the trivial bundle over `D` with fibre `W` is flat. Then for
every `z₀ ∈ D` there is a ball around `z₀` contained in `D` such that for each `w₀ ∈ W` there is a
`Cⁿ` map `g` from the ball to `W` with `g(z₀) = w₀` and `Dg(y)(u) = -Ω(y)(u)(g(y))` for all `y` in
the ball and `u ∈ E`. -/
theorem exists_ball_parallel_section [FiniteDimensional ℝ W] {n : ℕ∞} (hn : 1 ≤ n) {D : Set E}
    (hD : IsOpen D) {Ω : E → E →L[ℝ] W →L[ℝ] W} (hΩ : ContDiffOn ℝ n Ω D)
    (hflat : ∀ y ∈ D, ∀ u v, fderiv ℝ Ω y u v - fderiv ℝ Ω y v u +
      ((Ω y u).comp (Ω y v) - (Ω y v).comp (Ω y u)) = 0)
    {z₀ : E} (hz₀ : z₀ ∈ D) :
    ∃ ρ > 0, ball z₀ ρ ⊆ D ∧ ∀ w₀ : W, ∃ g : E → W, g z₀ = w₀ ∧ ContDiffOn ℝ n g (ball z₀ ρ) ∧
      ∀ y ∈ ball z₀ ρ, ∀ u, fderiv ℝ g y u = -Ω y u (g y) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have hΩd : ∀ y ∈ D, DifferentiableAt ℝ Ω y := fun y hy ↦
    (hΩ.contDiffAt (hD.mem_nhds hy)).differentiableAt hn0
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.mp hD z₀ hz₀
  obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ > 0, ε = 3 * ρ := ⟨ε / 3, by positivity, by ring⟩
  refine ⟨ρ, hρ, (ball_subset_ball (by linarith)).trans hεD, fun w₀ ↦ ?_⟩
  -- A state is a base point, a direction and a fibre vector; `θ` is the family of transports.
  let V : E × E × W → E × E × W := fun p ↦ (p.2.1, 0, -Ω p.1 p.2.1 p.2.2)
  let U : Set (E × E × W) := D ×ˢ univ
  let U₀ : Set (E × E × W) := ball z₀ ρ ×ˢ (ball 0 ρ ×ˢ univ)
  let J : Set ℝ := Ioo (-1) 2
  have hU : IsOpen U := hD.prod isOpen_univ
  have hU₀ : IsOpen U₀ := isOpen_ball.prod (isOpen_ball.prod isOpen_univ)
  have hseg : ∀ x ∈ U₀, ∀ t ∈ Icc (-1 : ℝ) 2, x.1 + t • x.2.1 ∈ D := by
    rintro ⟨y, w, g⟩ ⟨hy, hw, -⟩ t ht
    refine hεD ?_
    have hy' : ‖y - z₀‖ < ρ := mem_ball_iff_norm.mp hy
    have hw' : ‖w‖ < ρ := mem_ball_zero_iff.mp hw
    have ht' : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    rw [mem_ball_iff_norm]
    calc ‖y + t • w - z₀‖ = ‖(y - z₀) + t • w‖ := by congr 1; abel
      _ ≤ ‖y - z₀‖ + |t| * ‖w‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
      _ < 3 * ρ := by nlinarith [norm_nonneg w]
  have hsol : ∀ x : E × E × W, ∃ γ : ℝ → W, x ∈ U₀ → γ 0 = x.2.2 ∧
      ∀ t ∈ J, HasDerivAt γ (-Ω (x.1 + t • x.2.1) x.2.1 (γ t)) t := fun x ↦ by
    by_cases hx : x ∈ U₀
    · obtain ⟨γ, h0, hγ⟩ := exists_transport hΩ.continuousOn (hseg x hx) x.2.2
      exact ⟨γ, fun _ ↦ ⟨h0, hγ⟩⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose γ hγ using hsol
  let θ : ℝ × (E × E × W) → E × E × W := fun q ↦ (q.2.1 + q.1 • q.2.2.1, q.2.2.1, γ q.2 q.1)
  have hV : ContDiffOn ℝ n V U := by
    have h1 : ContDiffOn ℝ n (fun p : E × E × W ↦ Ω p.1) U :=
      hΩ.comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
    have h2 : ContDiffOn ℝ n (fun p : E × E × W ↦ p.2.1) U := by fun_prop
    have h3 : ContDiffOn ℝ n (fun p : E × E × W ↦ p.2.2) U := by fun_prop
    exact h2.prodMk (contDiffOn_const.prodMk ((h1.clm_apply h2).clm_apply h3).neg)
  have hV1 : ContDiffOn ℝ 1 V U := hV.of_le (by exact_mod_cast hn)
  have hmaps : MapsTo θ (J ×ˢ U₀) U := fun q hq ↦
    ⟨hseg q.2 hq.2 q.1 (Ioo_subset_Icc_self hq.1), mem_univ _⟩
  have hθ₀ : ∀ x ∈ U₀, θ (0, x) = x := fun x hx ↦ by simp [θ, (hγ x hx).1]
  have hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J := fun x hx t ht ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ x.1 + t • x.2.1) x.2.1 t := by
      simpa using ((hasDerivAt_id t).smul_const x.2.1).const_add x.1
    exact (h1.prodMk ((hasDerivAt_const t x.2.1).prodMk ((hγ x hx).2 t ht))).hasDerivWithinAt
  have h0J : (0 : ℝ) ∈ J := ⟨by norm_num, by norm_num⟩
  have h1J : (1 : ℝ) ∈ J := ⟨by norm_num, by norm_num⟩
  have h01 : Icc (0 : ℝ) 1 ⊆ J := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hsmooth : ContDiffOn ℝ n θ (J ×ˢ U₀) :=
    ODE.contDiffOn_solutions hn hU hU₀ isOpen_Ioo ordConnected_Ioo hV hmaps hθ₀ hθ h0J
  have hd : ∀ s ∈ J, ∀ x ∈ U₀, DifferentiableAt ℝ (fun p ↦ θ (s, p)) x := fun s hs x hx ↦
    (ODE.hasFDerivAt_solutions_initial hU hU₀ isOpen_Ioo ordConnected_Ioo hV1 hmaps hθ₀ hθ h0J hs
      hx).differentiableAt
  -- The derivative of the transports at time `1` in the direction `(0, u, 0)`.
  have key : ∀ x ∈ U₀, ∀ u : E, (fderiv ℝ (fun p ↦ θ (1, p)) x (0, u, 0)).2.2 =
      -Ω (x.1 + x.2.1) u (γ x 1) := by
    intro x hx u
    let P : ℝ → E × E × W := fun s ↦ fderiv ℝ (fun p ↦ θ (s, p)) x (0, u, 0)
    have hP1 : ∀ s ∈ J, (P s).1 = s • u := fun s hs ↦ by
      have h1 := (hd s hs x hx).hasFDerivAt.fst
      have h2 : HasFDerivAt (fun p : E × E × W ↦ p.1 + s • p.2.1)
          (ContinuousLinearMap.fst ℝ E (E × W) + s • ((ContinuousLinearMap.fst ℝ E W).comp
            (ContinuousLinearMap.snd ℝ E (E × W)))) x :=
        hasFDerivAt_fst.add ((hasFDerivAt_fst.comp x hasFDerivAt_snd).const_smul s)
      simpa using congrArg (fun L ↦ L (0, u, 0)) (h1.unique h2)
    have hP2 : ∀ s ∈ J, (P s).2.1 = u := fun s hs ↦ by
      have h1 := (hd s hs x hx).hasFDerivAt.snd.fst
      have h2 : HasFDerivAt (fun p : E × E × W ↦ p.2.1)
          ((ContinuousLinearMap.fst ℝ E W).comp (ContinuousLinearMap.snd ℝ E (E × W))) x :=
        hasFDerivAt_fst.comp x hasFDerivAt_snd
      simpa using congrArg (fun L ↦ L (0, u, 0)) (h1.unique h2)
    have hP0 : P 0 = (0, u, 0) := by
      have h1 : (fun p ↦ θ (0, p)) =ᶠ[𝓝 x] id := by
        filter_upwards [hU₀.mem_nhds hx] with p hp using hθ₀ p hp
      simp only [P, h1.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
    refine variation_eq_of_flat hΩd hflat (γ := γ x) (q := fun s ↦ (P s).2.2)
      (fun s hs ↦ hseg x hx s (Ioo_subset_Icc_self (h01 hs))) (fun s hs ↦ (hγ x hx).2 s (h01 hs))
      (fun s hs ↦ ?_) (by simp [hP0])
    have h1 := ODE.hasDerivAt_fderiv_solutions_apply hU hU₀ isOpen_Ioo ordConnected_Ioo hV1 hmaps
      hθ₀ hθ h0J (h01 hs) hx (0, u, 0)
    have h2 : HasDerivAt (fun s ↦ (P s).2.2) (fderiv ℝ V (θ (s, x)) (P s)).2.2 s :=
      ((ContinuousLinearMap.snd ℝ E W).comp
        (ContinuousLinearMap.snd ℝ E (E × W))).hasFDerivAt.comp_hasDerivAt s h1
    refine h2.congr_deriv ?_
    rw [fderiv_transportField (hΩd _ (hmaps ⟨h01 hs, hx⟩).1), hP1 s (h01 hs), hP2 s (h01 hs)]
  -- The section is the transport at time `1` along the segments from `z₀`.
  have hx : ∀ y ∈ ball z₀ ρ, ((z₀, y - z₀, w₀) : E × E × W) ∈ U₀ := fun y hy ↦
    ⟨mem_ball_self hρ, mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp hy), mem_univ _⟩
  refine ⟨fun y ↦ (θ (1, (z₀, y - z₀, w₀))).2.2, ?_, ?_, ?_⟩
  · have h0 := hγ _ (hx z₀ (mem_ball_self hρ))
    have h1 := constant_of_has_deriv_right_zero (f := γ (z₀, z₀ - z₀, w₀)) (a := 0) (b := 1)
      (fun s hs ↦ (h0.2 s (h01 hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((h0.2 s (h01 (Ico_subset_Icc_self hs))).congr_deriv
        (by simp)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
    exact h1.trans h0.1
  · have hι : ContDiffOn ℝ n (fun y : E ↦ ((1 : ℝ), ((z₀, y - z₀, w₀) : E × E × W)))
        (ball z₀ ρ) := by fun_prop
    exact (contDiff_snd.comp contDiff_snd).comp_contDiffOn
      (hsmooth.comp hι fun y hy ↦ ⟨h1J, hx y hy⟩)
  · intro y hy u
    have h1 : HasFDerivAt (fun y : E ↦ ((z₀, y - z₀, w₀) : E × E × W))
        ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] W))) y :=
      (hasFDerivAt_const z₀ y).prodMk (((hasFDerivAt_id y).sub_const z₀).prodMk
        (hasFDerivAt_const w₀ y))
    have h2 := ((hd 1 h1J _ (hx y hy)).hasFDerivAt.comp y h1).snd.snd
    have h3 := key _ (hx y hy) u
    rw [add_sub_cancel] at h3
    exact (congrArg (fun L ↦ L u) h2.fderiv).trans h3

/-- **Local parallel frames of a flat connection.** Let `E` and `A` be finite-dimensional real
normed spaces, let `μ` be an associative continuous bilinear product on `A` and let `e ∈ A` satisfy
`μ(e, e) = e`, for example a unit of `μ`; no inequality between the norm and the product is
assumed. Let `D ⊆ E` be open, let `1 ≤ n ≤ ∞`, and let `α` be a `Cⁿ` map from `D` to the continuous
linear maps from `E` to `A` with
`Dα(y)(u)(v) - Dα(y)(v)(u) + μ(α(y)(u), α(y)(v)) - μ(α(y)(v), α(y)(u)) = 0` for all `y ∈ D` and
`u, v ∈ E`: a flat connection form with values in `A`. Then for every `z₀ ∈ D` there are a ball
around `z₀` contained in `D` and `Cⁿ` maps `G` and `K` from the ball to `A` with
`μ(K(y), G(y)) = e`, `DG(y)(u) = -μ(α(y)(u), G(y))` and `DK(y)(u) = μ(K(y), α(y)(u))` for all `y`
in the ball and `u ∈ E`. If `e` is a unit, `K(y)` is a left inverse of `G(y)`. -/
theorem exists_ball_parallel_frame {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (μ : A →L[ℝ] A →L[ℝ] A) (hμ : ∀ a b c, μ (μ a b) c = μ a (μ b c))
    {e : A} (he : μ e e = e) {n : ℕ∞} (hn : 1 ≤ n) {D : Set E} (hD : IsOpen D)
    {α : E → E →L[ℝ] A} (hα : ContDiffOn ℝ n α D)
    (hflat : ∀ y ∈ D, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u +
      (μ (α y u) (α y v) - μ (α y v) (α y u)) = 0) {z₀ : E} (hz₀ : z₀ ∈ D) :
    ∃ ρ > 0, ball z₀ ρ ⊆ D ∧ ∃ G K : E → A,
      ContDiffOn ℝ n G (ball z₀ ρ) ∧ ContDiffOn ℝ n K (ball z₀ ρ) ∧
      (∀ y ∈ ball z₀ ρ, μ (K y) (G y) = e) ∧
      (∀ y ∈ ball z₀ ρ, ∀ u, fderiv ℝ G y u = -μ (α y u) (G y)) ∧
      (∀ y ∈ ball z₀ ρ, ∀ u, fderiv ℝ K y u = μ (K y) (α y u)) := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have hd : ∀ ν : A →L[ℝ] A →L[ℝ] A, ∀ y ∈ D, ∀ u v,
      fderiv ℝ (fun y ↦ ν.comp (α y)) y u v = ν (fderiv ℝ α y u v) := fun ν y hy u v ↦ by
    have h1 := ((hα.contDiffAt (hD.mem_nhds hy)).differentiableAt hn0).hasFDerivAt
    have h2 := (((ContinuousLinearMap.compL ℝ E A (A →L[ℝ] A)) ν).hasFDerivAt.comp y h1).fderiv
    exact congrArg (fun T ↦ T u v) h2
  -- `G` is parallel for left multiplication by `α`, and `K` for minus right multiplication by `α`.
  obtain ⟨ρ₁, hρ₁, hρD, h₁⟩ := exists_ball_parallel_section hn hD
    (Ω := fun y ↦ μ.comp (α y)) (contDiffOn_const.clm_comp hα) (by
      intro y hy u v
      rw [hd μ y hy, hd μ y hy]
      refine ContinuousLinearMap.ext fun m ↦ ?_
      have h := congrArg (μ · m) (hflat y hy u v)
      simp only [map_add, map_sub, map_zero, add_apply, sub_apply, zero_apply, hμ] at h
      exact h) hz₀
  obtain ⟨ρ₂, hρ₂, -, h₂⟩ := exists_ball_parallel_section hn hD
    (Ω := fun y ↦ (-μ.flip).comp (α y)) (contDiffOn_const.clm_comp hα) (by
      intro y hy u v
      rw [hd _ y hy, hd _ y hy]
      refine ContinuousLinearMap.ext fun m ↦ ?_
      have h := congrArg (μ m) (hflat y hy u v)
      simp only [map_add, map_sub, map_zero, ← hμ] at h
      simp only [add_apply, sub_apply, neg_apply, zero_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, map_neg]
      rw [← neg_eq_zero, ← h]
      abel) hz₀
  obtain ⟨G, hG0, hGs, hG⟩ := h₁ e
  obtain ⟨K, hK0, hKs, hK⟩ := h₂ e
  have hb₁ : ball z₀ (min ρ₁ ρ₂) ⊆ ball z₀ ρ₁ := ball_subset_ball (min_le_left _ _)
  have hb₂ : ball z₀ (min ρ₁ ρ₂) ⊆ ball z₀ ρ₂ := ball_subset_ball (min_le_right _ _)
  have hG' : ∀ y ∈ ball z₀ (min ρ₁ ρ₂), ∀ u, fderiv ℝ G y u = -μ (α y u) (G y) :=
    fun y hy ↦ hG y (hb₁ hy)
  have hK' : ∀ y ∈ ball z₀ (min ρ₁ ρ₂), ∀ u, fderiv ℝ K y u = μ (K y) (α y u) :=
    fun y hy u ↦ (hK y (hb₂ hy) u).trans (neg_neg _)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, hb₁.trans hρD, G, K, hGs.mono hb₁, hKs.mono hb₂,
    fun y hy ↦ ?_, hG', hK'⟩
  have hKG : ∀ y ∈ ball z₀ (min ρ₁ ρ₂),
      HasFDerivAt (fun y ↦ μ (K y) (G y)) (0 : E →L[ℝ] A) y := by
    intro y hy
    have h1 := ((hGs.contDiffAt (isOpen_ball.mem_nhds (hb₁ hy))).differentiableAt hn0).hasFDerivAt
    have h2 := ((hKs.contDiffAt (isOpen_ball.mem_nhds (hb₂ hy))).differentiableAt hn0).hasFDerivAt
    refine (μ.hasFDerivAt_of_bilinear h2 h1).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [hG' y hy, hK' y hy, hμ]
  have h := (convex_ball z₀ (min ρ₁ ρ₂)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun y hy ↦ (hKG y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (fderivWithin_of_isOpen isOpen_ball hy).trans (hKG y hy).fderiv) hy
    (mem_ball_self (lt_min hρ₁ hρ₂))
  rw [h, hG0, hK0, he]

end FlatConnection
