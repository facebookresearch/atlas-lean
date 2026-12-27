/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Local solutions of inhomogeneous holomorphic linear differential equations -/

public noncomputable section

namespace MathlibExt.Analysis.Complex

open Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private def iteratePrimitive (A : ℂ → E →L[ℂ] E) (b : ℂ → E) (c : ℂ) : ℕ → ℂ → E
  | 0 => fun z ↦ Complex.wedgeIntegral c z b
  | n + 1 => fun z ↦ Complex.wedgeIntegral c z (fun w ↦ A w (iteratePrimitive A b c n w))

private lemma solveOnBall {A : ℂ → E →L[ℂ] E} {b : ℂ → E} {c : ℂ} {r M N : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hN : 0 ≤ N) (hsmall : M * r < 1)
    (hA : DifferentiableOn ℂ A (ball c r)) (hb : DifferentiableOn ℂ b (ball c r))
    (hAb : ∀ z ∈ ball c r, ‖A z‖ ≤ M) (hbb : ∀ z ∈ ball c r, ‖b z‖ ≤ N) :
    ∃ y : ℂ → E, ∀ z ∈ ball c r, HasDerivAt y (A z (y z) + b z) z := by
  let u := iteratePrimitive A b c
  let v : ℕ → ℂ → E := fun n ↦ match n with
    | 0 => b
    | k + 1 => fun w ↦ A w (u k w)
  have hd (n : ℕ) (z : ℂ) (hz : z ∈ ball c r) : HasDerivAt (u n) (v n z) z := by
    induction n generalizing z with
    | zero => exact hb.isConservativeOn.hasDerivAt_wedgeIntegral hb.continuousOn hz
    | succ n ih =>
      have h : DifferentiableOn ℂ (fun w ↦ A w (u n w)) (ball c r) :=
        hA.clm_apply (fun w hw ↦ (ih w hw).differentiableAt.differentiableWithinAt)
      exact h.isConservativeOn.hasDerivAt_wedgeIntegral h.continuousOn hz
  have hc (n : ℕ) : u n c = 0 := by cases n <;> simp [u, iteratePrimitive, Complex.wedgeIntegral]
  let q := M * r
  have hq : 0 ≤ q := mul_nonneg hM hr.le
  have hbound (n : ℕ) : ∀ z ∈ ball c r, ‖u n z‖ ≤ (N * r) * q ^ n := by
    induction n with
    | zero =>
      intro z hz
      have H := (convex_ball c r).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w hw ↦ (hd 0 w hw).hasDerivWithinAt) hbb (mem_ball_self hr) hz
      rw [hc, sub_zero] at H
      simpa using H.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hz).le hN)
    | succ n ih =>
      intro z hz
      have bound (w : ℂ) (hw : w ∈ ball c r) : ‖v (n + 1) w‖ ≤ M * ((N * r) * q ^ n) :=
        ((A w).le_opNorm _).trans (mul_le_mul (hAb w hw) (ih w hw) (norm_nonneg _) hM)
      have H := (convex_ball c r).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w hw ↦ (hd (n + 1) w hw).hasDerivWithinAt) bound (mem_ball_self hr) hz
      rw [hc, sub_zero] at H
      calc ‖u (n + 1) z‖ ≤ (M * ((N * r) * q ^ n)) * r := H.trans
             (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hz).le (by positivity))
           _ = _ := by dsimp [q]; ring
  have hsum := (summable_geometric_of_lt_one hq hsmall).mul_left (N * r)
  have hu (n : ℕ) : DifferentiableOn ℂ (u n) (ball c r) :=
    fun z hz ↦ (hd n z hz).differentiableAt.differentiableWithinAt
  let y := fun z ↦ ∑' n, u n z
  have hy := Complex.differentiableOn_tsum_of_summable_norm hsum hu isOpen_ball hbound
  refine ⟨y, fun z hz ↦ ?_⟩
  have hD := Complex.hasSum_deriv_of_summable_norm hsum hu isOpen_ball hbound hz
  have hterm : HasSum (fun n ↦ u n z) (y z) :=
    (Summable.of_norm_bounded hsum (fun n ↦ hbound n z hz)).hasSum
  have htail : HasSum (fun n ↦ deriv (u (n + 1)) z) (A z (y z)) :=
    ((A z).hasSum hterm).congr_fun (fun n ↦ (hd (n + 1) z hz).deriv)
  have hval := hD.unique ((hasSum_nat_add_iff 1).mp htail)
  have he : deriv y z = A z (y z) + b z := by simpa [y, (hd 0 z hz).deriv, v] using hval
  exact he ▸ (hy.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

/-- **Local solvability of inhomogeneous linear holomorphic ODEs.** Let $E$ be a complex Banach
space, and let $A$ be a holomorphic family of bounded linear operators on $E$ and $b$ a holomorphic
$E$-valued forcing term on an open subset $U \subseteq \mathbb{C}$. Then around every point
$c \in U$ there is an open disk $B(c, r) \subseteq U$ ($r > 0$) on which the linear differential
equation $y'(z) = A(z)\,y(z) + b(z)$ has a holomorphic solution $y$.

Source: derived here (Picard successive approximations on a small disk). -/
theorem exists_local_linear_ode_solution {A : ℂ → E →L[ℂ] E} {b : ℂ → E}
    {U : Set ℂ} (hU : IsOpen U) (hA : DifferentiableOn ℂ A U) (hb : DifferentiableOn ℂ b U)
    {c : ℂ} (hc : c ∈ U) : ∃ r > 0, ball c r ⊆ U ∧
      ∃ y : ℂ → E, ∀ z ∈ ball c r, HasDerivAt y (A z (y z) + b z) z := by
  let M := ‖A c‖ + 1
  let N := ‖b c‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have ea : ∀ᶠ z in 𝓝 c, ‖A z‖ < M := ((hA.continuousOn.continuousAt (hU.mem_nhds hc)).norm)
    (Iio_mem_nhds (show ‖A c‖ < M by dsimp [M]; linarith))
  have eb : ∀ᶠ z in 𝓝 c, ‖b z‖ < N := ((hb.continuousOn.continuousAt (hU.mem_nhds hc)).norm)
    (Iio_mem_nhds (show ‖b c‖ < N by dsimp [N]; linarith))
  have eU : ∀ᶠ z in 𝓝 c, z ∈ U := hU.mem_nhds hc
  obtain ⟨s, hs, H⟩ := Metric.eventually_nhds_iff_ball.mp (eU.and (ea.and eb))
  let r := min s (1 / (2 * M))
  have hr : 0 < r := lt_min hs (by positivity)
  have H' {z : ℂ} (hz : z ∈ ball c r) := H z (ball_subset_ball (min_le_left ..) hz)
  have hsmall : M * r < 1 := by
    have h := (le_div_iff₀ (show 0 < 2 * M by positivity)).mp (min_le_right s (1 / (2 * M)))
    dsimp [r]; nlinarith
  refine ⟨r, hr, fun z hz ↦ (H' hz).1, solveOnBall hr hM.le hN.le hsmall
    (hA.mono fun z hz ↦ (H' hz).1) (hb.mono fun z hz ↦ (H' hz).1)
    (fun z hz ↦ (H' hz).2.1.le) (fun z hz ↦ (H' hz).2.2.le)⟩

end MathlibExt.Analysis.Complex
