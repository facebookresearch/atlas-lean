/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.Solution
import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.MaximumPoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# An interior estimate with a barrier for the sigma-2 equation

Let $u$ be a solution on the unit ball of $\mathbb{R}^4$, and let $w$ be a smooth function which
lies below $u$ on the boundary of a closed ball contained in the open unit ball. If the linearized
operator of $u$, applied to $w$, is nonnegative on this closed ball, then $(w - u)^6 \Delta u$ is
bounded at the points of the ball where $w > u$ (`exists_barrier_bound`).
-/

@[expose] public section

open Set Metric Filter ContDiff Laplacian
open scoped Topology RealInnerProductSpace

namespace MathlibExt.Analysis.PDE.SigmaTwo.Internal

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

local notation "𝔹" => ball (0 : ℝ⁴) 1

namespace IsSolution

variable {u : ℝ⁴ → ℝ} {Λ : ℝ} {x : ℝ⁴}

/-- For a solution, the derivative of `|Du|² / 2` along `v` at a point of the unit ball. -/
lemma line_grad (h : IsSolution u Λ) (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (hx : x ∈ 𝔹) (v : ℝ⁴) :
    HasDerivAt (fun s : ℝ => (∑ k, pd (e k) u (x + s • v) ^ 2) / 2)
      (∑ k, pd (e k) u x * pd v (pd (e k) u) x) 0 := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have s1 : ∀ v, ContDiffOn ℝ ∞ (pd v u) 𝔹 := fun v => contDiffOn_pd hU h.smooth v
  have h1 := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
    (hasDerivAt_line hU (s1 (e k)) hx v).pow 2).div_const 2
  simp only [zero_smul, add_zero] at h1
  convert h1 using 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- For a solution, the second derivative of `|Du|² / 2` along `v` at a point of the unit ball. -/
lemma line_grad_two (h : IsSolution u Λ) (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (hx : x ∈ 𝔹)
    (v : ℝ⁴) :
    HasDerivAt (fun s : ℝ => ∑ k, pd (e k) u (x + s • v) * pd v (pd (e k) u) (x + s • v))
      (∑ k, (pd v (pd (e k) u) x ^ 2 + pd (e k) u x * pd v (pd v (pd (e k) u)) x)) 0 := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have s1 : ∀ v, ContDiffOn ℝ ∞ (pd v u) 𝔹 := fun v => contDiffOn_pd hU h.smooth v
  have h1 := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
    (hasDerivAt_line hU (s1 (e k)) hx v).mul
      (hasDerivAt_line hU (contDiffOn_pd hU (s1 (e k)) v) hx v)
  simp only [zero_smul, add_zero] at h1
  convert h1 using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

-- The inequality at an interior maximum point of the test function
-- `6 log (w - u) + |Du|² / (2 Λ²) + log (Δ u)`.
private lemma barrier_max (h : IsSolution u Λ) (hΛ : 0 < Λ) (hx : x ∈ 𝔹) {w : ℝ⁴ → ℝ}
    (hw : ContDiff ℝ ∞ w) {V L : ℝ} (hv : 0 < w x - u x) (hvV : w x - u x ≤ V)
    (hL : ‖fderiv ℝ w x‖ ≤ L) {e : OrthonormalBasis (Fin 4) ℝ ℝ⁴} {l : Fin 4 → ℝ}
    (hl : ∀ i j, pd (e j) (pd (e i) u) x = if i = j then l i else 0)
    (hW : 0 ≤ ∑ i, (Δ u x - l i) * pd (e i) (pd (e i) w) x)
    (hmax : IsLocalMax (fun y => 6 * Real.log (w y - u y)
      + 1 / Λ ^ 2 * ((∑ k, pd (e k) u y ^ 2) / 2) + Real.log (Δ u y)) x) :
    (w x - u x) * Δ u x ≤
      144 * Λ ^ 2 + 1 + 13 * Λ ^ 2 * (12 * V + 18 * (L + Λ) ^ 2) := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have hw' : ContDiffOn ℝ ∞ w 𝔹 := hw.contDiffOn
  have hwu : ContDiffOn ℝ ∞ (fun y => w y - u y) 𝔹 := hw'.sub h.smooth
  have hT := h.pos x hx
  have hpos : ∀ᶠ y in 𝓝 x, y ∈ 𝔹 ∧ 0 < w y - u y := by
    refine Eventually.and (hU.mem_nhds hx) ?_
    exact (hwu.continuousOn.continuousAt (hU.mem_nhds hx)).eventually (lt_mem_nhds hv)
  -- the first and second derivatives of the test function along the direction `e i`
  have key : ∀ i, (6 * ((pd (e i) w x - pd (e i) u x) / (w x - u x))
      + 1 / Λ ^ 2 * (pd (e i) u x * l i) + (∑ j, pd (e i) (pd (e j) (pd (e j) u)) x) / Δ u x = 0)
      ∧ 6 * ((pd (e i) (pd (e i) w) x - l i) / (w x - u x)
          - ((pd (e i) w x - pd (e i) u x) / (w x - u x)) ^ 2)
        + 1 / Λ ^ 2 * (l i ^ 2 + ∑ k, pd (e k) u x * pd (e i) (pd (e i) (pd (e k) u)) x)
        + (pd (e i) (pd (e i) (Δ u)) x / Δ u x
          - ((∑ j, pd (e i) (pd (e j) (pd (e j) u)) x) / Δ u x) ^ 2) ≤ 0 := by
    intro i
    have h1 : ∀ᶠ y in 𝓝 x, HasDerivAt
        (fun s : ℝ => 6 * Real.log (w (y + s • e i) - u (y + s • e i))
          + 1 / Λ ^ 2 * ((∑ k, pd (e k) u (y + s • e i) ^ 2) / 2) + Real.log (Δ u (y + s • e i)))
        (6 * ((pd (e i) w y - pd (e i) u y) / (w y - u y))
          + 1 / Λ ^ 2 * (∑ k, pd (e k) u y * pd (e i) (pd (e k) u) y)
          + pd (e i) (Δ u) y / Δ u y) 0 := by
      filter_upwards [hpos] with y hy
      have a1 := ((hasDerivAt_line hU hw' hy.1 (e i)).fun_sub
        (hasDerivAt_line hU h.smooth hy.1 (e i))).log (by simpa using hy.2.ne')
      have a2 := (hasDerivAt_line hU h.smooth_lap hy.1 (e i)).log
        (by simpa using (h.pos y hy.1).ne')
      have a3 := ((a1.const_mul 6).fun_add
        ((h.line_grad e hy.1 (e i)).const_mul (1 / Λ ^ 2))).fun_add a2
      simpa only [zero_smul, add_zero] using a3
    have h2 : HasDerivAt (fun s : ℝ =>
        6 * ((pd (e i) w (x + s • e i) - pd (e i) u (x + s • e i))
            / (w (x + s • e i) - u (x + s • e i)))
          + 1 / Λ ^ 2 * (∑ k, pd (e k) u (x + s • e i) * pd (e i) (pd (e k) u) (x + s • e i))
          + pd (e i) (Δ u) (x + s • e i) / Δ u (x + s • e i))
        (6 * (((pd (e i) (pd (e i) w) x - pd (e i) (pd (e i) u) x) * (w x - u x)
            - (pd (e i) w x - pd (e i) u x) * (pd (e i) w x - pd (e i) u x)) / (w x - u x) ^ 2)
          + 1 / Λ ^ 2 * (∑ k, (pd (e i) (pd (e k) u) x ^ 2
            + pd (e k) u x * pd (e i) (pd (e i) (pd (e k) u)) x))
          + (pd (e i) (pd (e i) (Δ u)) x * Δ u x - pd (e i) (Δ u) x * pd (e i) (Δ u) x)
            / Δ u x ^ 2) 0 := by
      have a1 := ((hasDerivAt_line hU (contDiffOn_pd hU hw' (e i)) hx (e i)).fun_sub
        (hasDerivAt_line hU (contDiffOn_pd hU h.smooth (e i)) hx (e i))).fun_div
        ((hasDerivAt_line hU hw' hx (e i)).fun_sub (hasDerivAt_line hU h.smooth hx (e i)))
        (by simpa using hv.ne')
      have a2 := (hasDerivAt_line hU (contDiffOn_pd hU h.smooth_lap (e i)) hx (e i)).fun_div
        (hasDerivAt_line hU h.smooth_lap hx (e i)) (by simpa using hT.ne')
      have a3 := ((a1.const_mul 6).fun_add
        ((h.line_grad_two e hx (e i)).const_mul (1 / Λ ^ 2))).fun_add a2
      simpa only [zero_smul, add_zero] using a3
    obtain ⟨h3, h4⟩ := max_test hmax h1 h2
    rw [h.pd_lap e hx] at h3 h4
    simp only [hl, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h3
    refine ⟨h3, le_of_eq_of_le ?_ h4⟩
    have h5 : ∑ k, (pd (e i) (pd (e k) u) x ^ 2
        + pd (e k) u x * pd (e i) (pd (e i) (pd (e k) u)) x)
        = l i ^ 2 + ∑ k, pd (e k) u x * pd (e i) (pd (e i) (pd (e k) u)) x := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [hl]
    rw [h5]
    simp only [hl, ite_true]
    have := hv.ne'
    have := hT.ne'
    field_simp
  refine (h.jet hx hl).barrier_point hv hvV hΛ rfl (fun k => pd (e k) u x)
    (fun i => pd (e i) w x - pd (e i) u x) (fun i => pd (e i) (pd (e i) w) x)
    (fun k => ((fderiv ℝ u x).unit_le_opNorm _ (e.norm_eq_one k).le).trans (h.grad_le x hx))
    (fun i => ?_) hW
    (fun i => (key i).1) (fun i => (key i).2)
  calc |pd (e i) w x - pd (e i) u x| ≤ |pd (e i) w x| + |pd (e i) u x| := abs_sub _ _
    _ ≤ L + Λ :=
        add_le_add (((fderiv ℝ w x).unit_le_opNorm _ (e.norm_eq_one i).le).trans hL)
          (((fderiv ℝ u x).unit_le_opNorm _ (e.norm_eq_one i).le).trans (h.grad_le x hx))

private noncomputable def barrierConst (Λ V L : ℝ) : ℝ :=
  V ^ 5 * (144 * Λ ^ 2 + 1 + 13 * Λ ^ 2 * (12 * V + 18 * (L + Λ) ^ 2)) * Real.exp 1

private lemma barrier_aux (h : IsSolution u Λ) (hΛ : 0 < Λ) {y : ℝ⁴} {r : ℝ}
    (hsub : closedBall y r ⊆ 𝔹) {w : ℝ⁴ → ℝ} (hw : ContDiff ℝ ∞ w) {V L : ℝ}
    (hV : ∀ x ∈ closedBall y r, w x - u x ≤ V)
    (hL : ∀ x ∈ closedBall y r, ‖fderiv ℝ w x‖ ≤ L)
    (hW : ∀ x ∈ closedBall y r, ∀ (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (l : Fin 4 → ℝ),
      (∀ i j, pd (e j) (pd (e i) u) x = if i = j then l i else 0) →
        0 ≤ ∑ i, (Δ u x - l i) * pd (e i) (pd (e i) w) x)
    (hbd : ∀ x ∈ sphere y r, w x < u x) (hx : x ∈ closedBall y r) (hxw : u x < w x) :
    (w x - u x) ^ 6 * Δ u x ≤ barrierConst Λ V L := by
  have hU : IsOpen 𝔹 := isOpen_ball
  set E : ℝ⁴ → ℝ := fun z => Real.exp (1 / Λ ^ 2 * (‖fderiv ℝ u z‖ ^ 2 / 2)) with hE
  set G : ℝ⁴ → ℝ := fun z => (max (w z - u z) 0) ^ 6 * E z * Δ u z with hG
  have hEc : ContinuousOn E 𝔹 := by
    have : ContinuousOn (fderiv ℝ u) 𝔹 :=
      (h.smooth.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn
    fun_prop
  have hGc : ContinuousOn G (closedBall y r) := by
    refine ContinuousOn.mono ?_ hsub
    refine (ContinuousOn.mul ?_ hEc).mul h.smooth_lap.continuousOn
    exact ((hw.continuous.continuousOn.sub h.smooth.continuousOn).sup continuousOn_const).pow 6
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall y r).exists_isMaxOn ⟨x, hx⟩ hGc
  have hTx := h.pos x (hsub hx)
  have hT₀ := h.pos x₀ (hsub hx₀)
  have hGx : (w x - u x) ^ 6 * Δ u x ≤ G x := by
    have h1 : 1 ≤ E x := Real.one_le_exp (by positivity)
    have h2 : 0 < w x - u x := by linarith
    simp only [hG, max_eq_left h2.le]
    calc (w x - u x) ^ 6 * Δ u x = (w x - u x) ^ 6 * 1 * Δ u x := by ring
      _ ≤ (w x - u x) ^ 6 * E x * Δ u x := by gcongr
  have hGxpos : 0 < G x := lt_of_lt_of_le (by
    have h2 : 0 < w x - u x := by linarith
    positivity) hGx
  have hG₀ : G x ≤ G x₀ := hmax hx
  -- the maximum is attained where `w > u`, hence in the open ball
  have hv₀ : 0 < w x₀ - u x₀ := by
    by_contra hcon
    push Not at hcon
    have : G x₀ = 0 := by simp [hG, max_eq_right hcon]
    linarith
  have hx₀b : x₀ ∈ ball y r := by
    rcases (mem_closedBall.mp hx₀).lt_or_eq with h1 | h1
    · exact h1
    · have := hbd x₀ h1
      linarith
  obtain ⟨e, l, hl⟩ := h.exists_eigenbasis (hsub hx₀)
  -- the logarithm of the test function has a local maximum
  have hlog : ∀ z ∈ 𝔹, 0 < w z - u z → Real.log (G z) = 6 * Real.log (w z - u z)
      + 1 / Λ ^ 2 * ((∑ k, pd (e k) u z ^ 2) / 2) + Real.log (Δ u z) := fun z hz hvz => by
    have hgrad : ∑ k, pd (e k) u z ^ 2 = ‖fderiv ℝ u z‖ ^ 2 := (e.norm_dual (fderiv ℝ u z)).symm
    simp only [hG, hE, max_eq_left hvz.le]
    rw [Real.log_mul (by positivity) (h.pos z hz).ne', Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, hgrad]
    norm_num
  have hwu : ContDiffOn ℝ ∞ (fun y => w y - u y) 𝔹 := hw.contDiffOn.sub h.smooth
  have hlocmax : IsLocalMax (fun z => 6 * Real.log (w z - u z)
      + 1 / Λ ^ 2 * ((∑ k, pd (e k) u z ^ 2) / 2) + Real.log (Δ u z)) x₀ := by
    have h1 : ∀ᶠ z in 𝓝 x₀, 0 < w z - u z :=
      (hwu.continuousOn.continuousAt (hU.mem_nhds (hsub hx₀))).eventually (lt_mem_nhds hv₀)
    filter_upwards [h1, isOpen_ball.mem_nhds hx₀b] with z hz1 hz2
    have hz3 : z ∈ closedBall y r := ball_subset_closedBall hz2
    rw [← hlog z (hsub hz3) hz1, ← hlog x₀ (hsub hx₀) hv₀]
    have hzT := h.pos z (hsub hz3)
    refine Real.log_le_log ?_ (hmax hz3)
    simp only [hG, max_eq_left hz1.le]
    positivity
  have hmain := h.barrier_max hΛ (hsub hx₀) hw hv₀ (hV x₀ hx₀) (hL x₀ hx₀) hl
    (hW x₀ hx₀ e l hl) hlocmax
  have hE₀ : E x₀ ≤ Real.exp 1 := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : ‖fderiv ℝ u x₀‖ ^ 2 ≤ Λ ^ 2 := by
      have := h.grad_le x₀ (hsub hx₀)
      gcongr
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg Λ]
  have hvV := hV x₀ hx₀
  have hV0 : 0 < V := hv₀.trans_le hvV
  calc (w x - u x) ^ 6 * Δ u x ≤ G x₀ := hGx.trans hG₀
    _ = (w x₀ - u x₀) ^ 5 * ((w x₀ - u x₀) * Δ u x₀) * E x₀ := by
        simp only [hG, max_eq_left hv₀.le]
        ring
    _ ≤ barrierConst Λ V L := by
        rw [barrierConst]
        gcongr

end IsSolution

-- A barrier is a smooth function `w` with `w < u` on the boundary of a closed ball in the unit
-- ball such that the linearized operator of `u`, applied to `w`, is nonnegative on the closed ball.
-- On this ball, `w - u` is at most `V`, and the derivative of `w` has norm at most `L`.
/-- Let `u` be a solution and `w` smooth, with `w < u` on the boundary of a closed ball in the unit
ball. If `w - u ≤ V`, `‖Dw‖ ≤ L` and the linearized operator of `u`, applied to `w`, is nonnegative
on this closed ball, then `(w - u) ^ 6 * Δ u ≤ C(Λ, V, L)` at its points where `u < w`. -/
lemma exists_barrier_bound {Λ : ℝ} (hΛ : 0 < Λ) (V L : ℝ) :
    ∃ C : ℝ, ∀ (u w : ℝ⁴ → ℝ) (y : ℝ⁴) (r : ℝ),
      IsSolution u Λ → closedBall y r ⊆ 𝔹 → ContDiff ℝ ∞ w →
      (∀ x ∈ closedBall y r, w x - u x ≤ V) →
      (∀ x ∈ closedBall y r, ‖fderiv ℝ w x‖ ≤ L) →
      (∀ x ∈ closedBall y r, ∀ (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (l : Fin 4 → ℝ),
        (∀ i j, pd (e j) (pd (e i) u) x = if i = j then l i else 0) →
          0 ≤ ∑ i, (Δ u x - l i) * pd (e i) (pd (e i) w) x) →
      (∀ x ∈ sphere y r, w x < u x) →
      ∀ x ∈ closedBall y r, u x < w x → (w x - u x) ^ 6 * Δ u x ≤ C :=
  ⟨IsSolution.barrierConst Λ V L, fun _ _ _ _ h hsub hw hV hL hW hbd _ hx hxw =>
    h.barrier_aux hΛ hsub hw hV hL hW hbd hx hxw⟩

end MathlibExt.Analysis.PDE.SigmaTwo.Internal
