/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.Solution
import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.Barrier
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Solutions of the sigma-2 equation close to a quadratic polynomial

Let $u$ be a solution, and let $Q(x) = c + L(x - y) + B(x - y, x - y) / 2$ be a quadratic polynomial
with $|u - Q| \le \varepsilon r^2$ on a closed ball of radius $r$ about $y$ which is contained in
the open unit ball. If $\varepsilon > 0$ is so small in terms of the quadratic part that
$96 \varepsilon (4 \|B\| + 64 \varepsilon) \le 1$, then the Laplacian of $u$ on the closed ball of
radius $r / 4$ about $y$ is bounded by a constant which depends only on $L$, $B$, $r$, $\varepsilon$
and the $C^1$ bound of $u$ (`exists_laplacian_bound_of_close`).
-/

@[expose] public section

open Set Metric Filter ContDiff Laplacian
open scoped Topology RealInnerProductSpace

namespace MathlibExt.Analysis.PDE.SigmaTwo.Internal

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

local notation "𝔹" => ball (0 : ℝ⁴) 1

/-- The quadratic polynomial `c + L (x - y) + B (x - y) (x - y) / 2 + a * ‖x - y‖ ^ 2` in `x`. -/
noncomputable def quadPoly (y : ℝ⁴) (c : ℝ) (L : ℝ⁴ →L[ℝ] ℝ) (B : ℝ⁴ →L[ℝ] ℝ⁴ →L[ℝ] ℝ) (a : ℝ)
    (x : ℝ⁴) : ℝ :=
  c + L (x - y) + B (x - y) (x - y) / 2 + a * ‖x - y‖ ^ 2

variable {y : ℝ⁴} {c : ℝ} {L : ℝ⁴ →L[ℝ] ℝ} {B : ℝ⁴ →L[ℝ] ℝ⁴ →L[ℝ] ℝ} {a : ℝ}

/-- The polynomial `quadPoly y c L B a` is smooth. -/
lemma contDiff_quadPoly : ContDiff ℝ ∞ (quadPoly y c L B a) := by
  unfold quadPoly
  have h1 : ContDiff ℝ ∞ fun x : ℝ⁴ => x - y := contDiff_id.sub contDiff_const
  have h2 : ContDiff ℝ ∞ fun x : ℝ⁴ => ‖x - y‖ ^ 2 := h1.norm_sq ℝ
  have h3 : ContDiff ℝ ∞ fun x : ℝ⁴ => B (x - y) := B.contDiff.comp h1
  have h4 : ContDiff ℝ ∞ fun x : ℝ⁴ => B (x - y) (x - y) := h3.clm_apply h1
  have h5 : ContDiff ℝ ∞ fun x : ℝ⁴ => L (x - y) := L.contDiff.comp h1
  exact ((contDiff_const.add h5).add (h4.div_const 2)).add (contDiff_const.mul h2)

private lemma norm_line_sq (z v : ℝ⁴) (s : ℝ) :
    ‖z + s • v‖ ^ 2 = ‖z‖ ^ 2 + s * (2 * ⟪z, v⟫) + s ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The derivative of `quadPoly y c L B a` at `x` in the direction `v`. -/
lemma pd_quadPoly (x v : ℝ⁴) : pd v (quadPoly y c L B a) x =
    L v + (B v (x - y) + B (x - y) v) / 2 + 2 * a * ⟪x - y, v⟫ := by
  refine HasDerivAt.unique
    (hasDerivAt_line isOpen_univ contDiff_quadPoly.contDiffOn (mem_univ x) v) ?_
  have h1 : (fun s : ℝ => quadPoly y c L B a (x + s • v)) = fun s : ℝ =>
      quadPoly y c L B a x
        + s * (L v + (B v (x - y) + B (x - y) v) / 2 + 2 * a * ⟪x - y, v⟫)
        + s ^ 2 * (B v v / 2 + a * ‖v‖ ^ 2) := by
    funext s
    simp only [quadPoly]
    rw [show x + s • v - y = (x - y) + s • v by abel, norm_line_sq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [h1]
  have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const
    (L v + (B v (x - y) + B (x - y) v) / 2 + 2 * a * ⟪x - y, v⟫)).const_add
      (quadPoly y c L B a x)).fun_add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (B v v / 2 + a * ‖v‖ ^ 2))
  simpa using h2

/-- In the direction `v`, `quadPoly y c L B a` has second derivative `B v v + 2 * a * ‖v‖ ^ 2`. -/
lemma pd_pd_quadPoly (x v : ℝ⁴) :
    pd v (pd v (quadPoly y c L B a)) x = B v v + 2 * a * ‖v‖ ^ 2 := by
  refine HasDerivAt.unique (hasDerivAt_line isOpen_univ
    (contDiffOn_pd isOpen_univ contDiff_quadPoly.contDiffOn v) (mem_univ x) v) ?_
  have h1 : (fun s : ℝ => pd v (quadPoly y c L B a) (x + s • v)) = fun s : ℝ =>
      pd v (quadPoly y c L B a) x + s * (B v v + 2 * a * ‖v‖ ^ 2) := by
    funext s
    simp only [pd_quadPoly]
    rw [show x + s • v - y = (x - y) + s • v by abel, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [h1]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (B v v + 2 * a * ‖v‖ ^ 2)).const_add
    (pd v (quadPoly y c L B a) x)

private lemma norm_fderiv_quadPoly_le (x : ℝ⁴) : ‖fderiv ℝ (quadPoly y c L B a) x‖ ≤
    ‖L‖ + ‖B‖ * ‖x - y‖ + 2 * |a| * ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : fderiv ℝ (quadPoly y c L B a) x v = pd v (quadPoly y c L B a) x := rfl
  rw [h1, pd_quadPoly, Real.norm_eq_abs]
  have h2 : |L v| ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
  have h3 : |B v (x - y)| ≤ ‖B‖ * ‖v‖ * ‖x - y‖ := B.le_opNorm₂ v (x - y)
  have h4 : |B (x - y) v| ≤ ‖B‖ * ‖x - y‖ * ‖v‖ := B.le_opNorm₂ (x - y) v
  have h5 : |⟪x - y, v⟫| ≤ ‖x - y‖ * ‖v‖ := abs_real_inner_le_norm _ _
  have h6 : |2 * a * ⟪x - y, v⟫| ≤ 2 * |a| * (‖x - y‖ * ‖v‖) := by
    rw [abs_mul, abs_mul, abs_two]
    gcongr
  have h7 : |(B v (x - y) + B (x - y) v) / 2| ≤ ‖B‖ * ‖x - y‖ * ‖v‖ := by
    rw [abs_div, abs_two]
    have := abs_add_le (B v (x - y)) (B (x - y) v)
    linarith
  calc |L v + (B v (x - y) + B (x - y) v) / 2 + 2 * a * ⟪x - y, v⟫|
      ≤ |L v| + |(B v (x - y) + B (x - y) v) / 2| + |2 * a * ⟪x - y, v⟫| := abs_add_three _ _ _
    _ ≤ (‖L‖ + ‖B‖ * ‖x - y‖ + 2 * |a| * ‖x - y‖) * ‖v‖ := by linarith

-- The linearized operator at one point, applied to the Hessian at another point.
private lemma IsSolution.cross_term {u : ℝ⁴ → ℝ} {Λ : ℝ} {x : ℝ⁴} (h : IsSolution u Λ)
    (hx : x ∈ 𝔹) {z : ℝ⁴} (hz : z ∈ 𝔹) {e : OrthonormalBasis (Fin 4) ℝ ℝ⁴} {l : Fin 4 → ℝ}
    (hl : ∀ i j, pd (e j) (pd (e i) u) x = if i = j then l i else 0) :
    Δ u x / Δ u z ≤ ∑ i, (Δ u x - l i) * pd (e i) (pd (e i) u) z := by
  have hj := (h.jet hx hl).toHessianEigenvalues
  have hTx := h.pos x hx
  have hTz := h.pos z hz
  have hTz1 := h.one_le_lap hz
  set M : Fin 4 → ℝ := fun i => pd (e i) (pd (e i) u) z with hM
  have h1 : ∑ i, (Δ u x - l i) * M i = Δ u x * Δ u z - ∑ i, l i * M i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h.lap_eq e hz]
  have h2 : ∑ i, M i ^ 2 ≤ Δ u z ^ 2 - 2 := by
    have h3 := h.eqn z hz e
    have h4 : ∑ i, M i ^ 2 ≤ ∑ i, ∑ j, pd (e j) (pd (e i) u) z ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (f := fun j => pd (e j) (pd (e i) u) z ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  have h3 : ∑ i, l i ^ 2 ≤ Δ u x ^ 2 := by linarith [hj.eqn]
  have h4 : (∑ i, l i * M i) ^ 2 ≤ (Δ u x * (Δ u z - 1 / Δ u z)) ^ 2 := by
    calc (∑ i, l i * M i) ^ 2 ≤ (∑ i, l i ^ 2) * ∑ i, M i ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ Δ u x ^ 2 * (Δ u z ^ 2 - 2) := by
          have : 0 ≤ ∑ i, M i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
          gcongr
      _ ≤ Δ u x ^ 2 * (Δ u z - 1 / Δ u z) ^ 2 := by
          have h5 : (Δ u z - 1 / Δ u z) ^ 2 = Δ u z ^ 2 - 2 + (1 / Δ u z) ^ 2 := by
            field_simp
            ring
          have h6 : 0 ≤ (1 / Δ u z) ^ 2 := sq_nonneg _
          gcongr
          linarith
      _ = _ := by ring
  have h5 : 0 ≤ Δ u z - 1 / Δ u z := by
    have : 1 / Δ u z ≤ 1 := by rw [div_le_one hTz]; exact hTz1
    linarith
  have h6 := abs_le_of_sq_le_sq h4 (by positivity)
  have h7 := (_root_.abs_le.mp h6).2
  rw [h1]
  have h8 : Δ u x * (Δ u z - 1 / Δ u z) = Δ u x * Δ u z - Δ u x / Δ u z := by
    field_simp
  linarith

-- If `ε` is small in terms of `B` (`hB`), closeness within `ε r ^ 2` to a quadratic polynomial on a
-- closed ball of radius `r` in the unit ball bounds the Laplacian on the concentric ball of radius
-- `r / 4`. The constant depends on the solution only through `Λ`, and it does not depend on the
-- centre of the ball or on the constant term.
/-- Let `r, ε > 0` and `hB`. If a solution `u` is `ε * r ^ 2`-close to a quadratic with coefficients
`L`, `B` on `closedBall y r ⊆ ball 0 1`, then `Δ u ≤ C(Λ, r, ε, L, B)` on `closedBall y (r / 4)`. -/
lemma exists_laplacian_bound_of_close {Λ r ε : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) (hε : 0 < ε)
    (L : ℝ⁴ →L[ℝ] ℝ) (B : ℝ⁴ →L[ℝ] ℝ⁴ →L[ℝ] ℝ) (hB : 96 * ε * (4 * ‖B‖ + 64 * ε) ≤ 1) :
    ∃ C : ℝ, ∀ (u : ℝ⁴ → ℝ) (y : ℝ⁴) (c : ℝ), IsSolution u Λ → closedBall y r ⊆ 𝔹 →
      (∀ x ∈ closedBall y r,
        |u x - (c + L (x - y) + B (x - y) (x - y) / 2)| ≤ ε * r ^ 2) →
      ∀ x ∈ closedBall y (r / 4), Δ u x ≤ C := by
  obtain ⟨C₀, hC₀⟩ := exists_barrier_bound hΛ (4 * ε * r ^ 2) (‖L‖ + ‖B‖ * r + 16 * ε * r)
  refine ⟨C₀ / (ε * r ^ 2) ^ 6, fun u y c h hsub hclose x hx => ?_⟩
  have hU : IsOpen 𝔹 := isOpen_ball
  have hdist : ∀ x ∈ closedBall y r, ‖x - y‖ ≤ r := fun x hx => by
    rwa [mem_closedBall, dist_eq_norm] at hx
  -- a point where the Hessian of `u` is bounded above
  obtain ⟨z, hzB, hz⟩ : ∃ z ∈ 𝔹, ∀ v : ℝ⁴, ‖v‖ = 1 → pd v (pd v u) z ≤ B v v + 16 * ε := by
    have hc : ContinuousOn (fun x => u x - quadPoly y c L B (8 * ε) x) (closedBall y r) :=
      (h.smooth.continuousOn.mono hsub).sub contDiff_quadPoly.continuous.continuousOn
    obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall y r).exists_isMaxOn
      ⟨y, mem_closedBall_self hr.le⟩ hc
    have hyz : u y - quadPoly y c L B (8 * ε) y ≤ u z - quadPoly y c L B (8 * ε) z :=
      hmax (mem_closedBall_self hr.le)
    have h1 := (abs_le.mp (hclose y (mem_closedBall_self hr.le))).1
    have h2 := (abs_le.mp (hclose z hz)).2
    have hzr : ‖z - y‖ < r := by
      have hy0 : quadPoly y c L B (8 * ε) y = c := by simp [quadPoly]
      have hy1 : c + L (y - y) + B (y - y) (y - y) / 2 = c := by simp
      rw [hy0] at hyz
      rw [hy1] at h1
      rw [quadPoly] at hyz
      by_contra hcon
      push Not at hcon
      have h3 : r ^ 2 ≤ ‖z - y‖ ^ 2 := by gcongr
      have h4 : 0 < ε * r ^ 2 := by positivity
      have h5 : ε * r ^ 2 ≤ ε * ‖z - y‖ ^ 2 := by gcongr
      linarith
    have hzb : z ∈ ball y r := by rwa [mem_ball, dist_eq_norm]
    refine ⟨z, hsub hz, fun v hv => ?_⟩
    have hlm : IsLocalMax (fun x => u x - quadPoly y c L B (8 * ε) x) z :=
      (hmax.of_subset ball_subset_closedBall).isLocalMax (isOpen_ball.mem_nhds hzb)
    have h3 := (max_test (v := v) hlm
      (P1 := fun x => pd v u x - pd v (quadPoly y c L B (8 * ε)) x)
      (P2 := pd v (pd v u) z - pd v (pd v (quadPoly y c L B (8 * ε))) z)
      (by
        filter_upwards [hU.mem_nhds (hsub hz)] with x hx
        exact (hasDerivAt_line hU h.smooth hx v).fun_sub
          (hasDerivAt_line hU contDiff_quadPoly.contDiffOn hx v))
      ((hasDerivAt_line hU (contDiffOn_pd hU h.smooth v) (hsub hz) v).fun_sub
        (hasDerivAt_line hU (contDiffOn_pd hU contDiff_quadPoly.contDiffOn v) (hsub hz) v))).2
    rw [pd_pd_quadPoly, hv] at h3
    linarith
  have hTz := h.pos z hzB
  have hTz2 : Δ u z ≤ 4 * ‖B‖ + 64 * ε := by
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    rw [h.lap_eq e hzB]
    calc ∑ i, pd (e i) (pd (e i) u) z ≤ ∑ _i : Fin 4, (‖B‖ + 16 * ε) := by
          refine Finset.sum_le_sum fun i _ => (hz (e i) (e.norm_eq_one i)).trans ?_
          have := (le_abs_self _).trans (B.le_opNorm₂ (e i) (e i))
          rw [e.norm_eq_one, mul_one, mul_one] at this
          linarith
      _ = 4 * ‖B‖ + 64 * ε := by
          rw [Fin.sum_const, nsmul_eq_mul]
          push_cast
          ring
  -- the barrier
  set w : ℝ⁴ → ℝ := quadPoly y (c + 3 * ε * r ^ 2) L B (-(8 * ε)) with hw
  have hwu : ∀ x, w x - u x = 3 * ε * r ^ 2 - 8 * ε * ‖x - y‖ ^ 2
      - (u x - (c + L (x - y) + B (x - y) (x - y) / 2)) := fun x => by
    rw [hw, quadPoly]
    ring
  have hrsub : closedBall y (r / 4) ⊆ closedBall y r := closedBall_subset_closedBall (by linarith)
  have hxr := hrsub hx
  have hx4 : ‖x - y‖ ≤ r / 4 := by rwa [mem_closedBall, dist_eq_norm] at hx
  have hεr : 0 < ε * r ^ 2 := by positivity
  have hlow : ε * r ^ 2 ≤ w x - u x := by
    rw [hwu]
    have h1 := (abs_le.mp (hclose x hxr)).2
    have h2 : ‖x - y‖ ^ 2 ≤ (r / 4) ^ 2 := by gcongr
    have h3 : ε * ‖x - y‖ ^ 2 ≤ ε * (r / 4) ^ 2 := by gcongr
    linarith
  have hmain := hC₀ u w y r h hsub contDiff_quadPoly
    (fun x' hx' => by
      rw [hwu]
      have h1 := (abs_le.mp (hclose x' hx')).1
      have h2 : 0 ≤ 8 * ε * ‖x' - y‖ ^ 2 := by positivity
      linarith)
    (fun x' hx' => by
      refine (norm_fderiv_quadPoly_le x').trans ?_
      have h1 := hdist x' hx'
      have h2 : |-(8 * ε)| = 8 * ε := by rw [abs_neg, abs_of_pos (by positivity)]
      rw [h2]
      have h3 : ‖B‖ * ‖x' - y‖ ≤ ‖B‖ * r := by gcongr
      have h4 : ε * ‖x' - y‖ ≤ ε * r := by gcongr
      linarith)
    (fun x' hx' e l hl => by
      have hx'B := hsub hx'
      have h1 := h.cross_term hx'B hzB hl
      have hj := (h.jet hx'B hl).toHessianEigenvalues
      have hTx := h.pos x' hx'B
      have h2 : ∑ i, (Δ u x' - l i) * pd (e i) (pd (e i) u) z
          ≤ ∑ i, (Δ u x' - l i) * (pd (e i) (pd (e i) w) x' + 32 * ε) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hj.f_pos i).le
        rw [hw, pd_pd_quadPoly, e.norm_eq_one]
        have := hz (e i) (e.norm_eq_one i)
        linarith
      have h3 : ∑ i, (Δ u x' - l i) * (pd (e i) (pd (e i) w) x' + 32 * ε)
          = ∑ i, (Δ u x' - l i) * pd (e i) (pd (e i) w) x' + 96 * ε * Δ u x' := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hj.sum_f]
        ring
      have h4 : 96 * ε * Δ u x' ≤ Δ u x' / Δ u z := by
        rw [le_div_iff₀ hTz]
        have h5 : 96 * ε * Δ u z ≤ 1 := le_trans (by gcongr) hB
        calc 96 * ε * Δ u x' * Δ u z = Δ u x' * (96 * ε * Δ u z) := by ring
          _ ≤ Δ u x' * 1 := by gcongr
          _ = Δ u x' := mul_one _
      linarith)
    (fun x' hx' => by
      have h0 : ‖x' - y‖ = r := by rwa [mem_sphere, dist_eq_norm] at hx'
      have h1 := (abs_le.mp (hclose x' (sphere_subset_closedBall hx'))).1
      have h2 := hwu x'
      rw [h0] at h2
      linarith)
    x hxr (by linarith)
  rw [le_div_iff₀ (by positivity)]
  calc Δ u x * (ε * r ^ 2) ^ 6 ≤ Δ u x * (w x - u x) ^ 6 := by
        have := h.pos x (hsub hxr)
        gcongr
    _ = (w x - u x) ^ 6 * Δ u x := mul_comm _ _
    _ ≤ C₀ := hmain

end MathlibExt.Analysis.PDE.SigmaTwo.Internal
