/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Comparing orthogonal projections onto two lines

The operator norm of the difference of the projections equals the distance of either unit
spanning vector to the other line. It can also be read off from the distances between the
vectors and their negatives. No completeness or finite-dimensionality assumption is needed.
-/

public section

open InnerProductSpace Set Real
open scoped RealInnerProductSpace

namespace LineProjectionGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E}

private theorem residual (hu : ‖u‖ = 1) (z : E) (t : ℝ) :
    ‖z - t • u‖ ^ 2 = ‖z‖ ^ 2 - 2*t*⟪u, z⟫_ℝ + t^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u z, norm_smul, hu, mul_one,
    Real.norm_eq_abs, sq_abs]; ring

private theorem estimate (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (z : E) :
    ‖(rankOne ℝ u u - rankOne ℝ v v) z‖ ^ 2 ≤ (1 - ⟪u, v⟫_ℝ ^ 2) * ‖z‖ ^ 2 := by
  let c := ⟪u, v⟫_ℝ
  let a := ⟪u, z⟫_ℝ
  let b := ⟪v, z⟫_ℝ
  have hh : ⟪v - c • u, z - a • u⟫_ℝ = b - c*a := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u v, real_inner_self_eq_norm_sq, hu]
    dsimp [a, b, c]; ring
  have H := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (v - c • u) (z - a • u)) 2
  rw [hh, sq_abs, mul_pow, residual hu, residual hu, hv] at H
  have he : ‖(rankOne ℝ u u - rankOne ℝ v v) z‖ ^ 2 = a^2 - 2*a*b*c + b^2 := by
    rw [sub_apply, rankOne_apply, rankOne_apply, norm_sub_sq_real, real_inner_smul_left,
      real_inner_smul_right, norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    dsimp [a, b, c]; ring
  rw [he]; change (b-c*a)^2 ≤ (1^2 - 2*c*c + c^2) * (‖z‖^2 - 2*a*a + a^2) at H
  change _ ≤ (1 - c^2) * ‖z‖^2; nlinarith only [H]

/-- **Exact operator norm of the difference of two line projections.**
In a real inner product space let $u,v$ be unit vectors and write $P_u,P_v$ for orthogonal
projection onto their respective lines. Then $\|P_u-P_v\|=\sqrt{1-\langle u,v\rangle^2}$.
The norm is attained on both $u$ and $v$, including when the two lines coincide.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.6(a,b), p. 32, asks for the norms of scalar-to-vector and dot-product maps in Euclidean
space. The difference formula for their projection composites and norm attainment are derived here.
-/
theorem projection_norm (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let A := (ℝ ∙ u).starProjection - (ℝ ∙ v).starProjection
    ‖A‖ = √(1 - ⟪u, v⟫_ℝ ^ 2) ∧ ‖A u‖ = ‖A‖ ∧ ‖A v‖ = ‖A‖ := by
  let A := (ℝ ∙ u).starProjection - (ℝ ∙ v).starProjection
  let D := √(1 - ⟪u, v⟫_ℝ ^ 2)
  have hc : |⟪u, v⟫_ℝ| ≤ 1 := by simpa [hu, hv] using abs_real_inner_le_norm u v
  have hs : D^2 = 1 - ⟪u, v⟫_ℝ ^ 2 := sq_sqrt (by
    nlinarith [sq_le_sq₀ (abs_nonneg _) zero_le_one |>.mpr hc, sq_abs ⟪u, v⟫_ℝ])
  have hD : 0 ≤ D := sqrt_nonneg _
  have eqP (w : E) (hw : ‖w‖ = 1) : (ℝ ∙ w).starProjection = rankOne ℝ w w := by
    ext z; exact Submodule.starProjection_unit_singleton ℝ hw z
  have upper : ‖A‖ ≤ D := by
    apply A.opNorm_le_bound hD; intro z
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).mp
    rw [mul_pow, hs]; simpa only [A, eqP u hu, eqP v hv] using estimate hu hv z
  have au : ‖A u‖ = D := by
    apply (sq_eq_sq₀ (norm_nonneg _) hD).mp
    change ‖((ℝ ∙ u).starProjection - (ℝ ∙ v).starProjection) u‖ ^ 2 = _
    rw [sub_apply, Submodule.starProjection_unit_singleton ℝ hu,
      Submodule.starProjection_unit_singleton ℝ hv, real_inner_self_eq_norm_sq, hu, one_pow,
      one_smul, residual hv, hu, real_inner_comm u v, hs]; ring
  have av : ‖A v‖ = D := by
    apply (sq_eq_sq₀ (norm_nonneg _) hD).mp
    change ‖((ℝ ∙ u).starProjection - (ℝ ∙ v).starProjection) v‖ ^ 2 = _
    rw [sub_apply, Submodule.starProjection_unit_singleton ℝ hu,
      Submodule.starProjection_unit_singleton ℝ hv, real_inner_self_eq_norm_sq, hv, one_pow,
      one_smul, norm_sub_rev, residual hu, hv, hs]; ring
  have lower := A.le_opNorm u; rw [au, hu, mul_one] at lower
  exact ⟨le_antisymm upper lower, au.trans (le_antisymm upper lower).symm,
    av.trans (le_antisymm upper lower).symm⟩

/-- **The projection gap is a least residual, with a unique optimal coefficient.**
For real unit vectors $u,v$, the smallest distance from $u$ to a multiple $tv$ equals
$\|P_u-P_v\|$, where the operators project onto the lines of $u,v$. A coefficient $t$ attains
this minimum if and only if $t=\langle v,u\rangle$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.6, p. 32, poses the two Euclidean rank-one factor norm computations. Identifying their
projection difference with this minimum is derived here. -/
theorem least_residual (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let g := ‖(ℝ ∙ u).starProjection - (ℝ ∙ v).starProjection‖
    IsLeast (range (fun t : ℝ => ‖u - t • v‖)) g ∧ ∀ t : ℝ, ‖u - t • v‖ = g ↔ t = ⟪v, u⟫_ℝ := by
  let A := (ℝ ∙ u).starProjection - (ℝ ∙ v).starProjection
  have he : ‖u - ⟪v, u⟫_ℝ • v‖ = ‖A‖ := by
    have := (projection_norm hu hv).2.1
    simpa only [A, sub_apply, Submodule.starProjection_unit_singleton ℝ hu,
      Submodule.starProjection_unit_singleton ℝ hv, real_inner_self_eq_norm_sq, hu, one_pow,
      one_smul] using this
  have h (t : ℝ) : ‖u - t • v‖^2 = ‖A‖^2 + (t - ⟪v, u⟫_ℝ)^2 := by
    rw [← he, residual hv, residual hv]; ring
  refine ⟨⟨⟨_, he⟩, ?_⟩, fun t => ⟨fun ht => ?_, fun ht => ht ▸ he⟩⟩
  · rintro _ ⟨t, rfl⟩; exact (sq_le_sq₀ (norm_nonneg A) (norm_nonneg _)).mp
      (by linarith [h t, sq_nonneg (t - ⟪v, u⟫_ℝ)])
  · change ‖u - t • v‖ = ‖A‖ at ht
    have H := h t; rw [ht] at H; nlinarith

/-- **The projection gap is half the product of the two chord lengths.**
For real unit vectors $u,v$, with line projections $P_u,P_v$, one has
$2\|P_u-P_v\|=\|u-v\|\,\|u+v\|$. In particular the shorter chord
$d=\min(\|u-v\|,\|u+v\|)$ satisfies $\|P_u-P_v\|\le d\le\sqrt{2}\|P_u-P_v\|$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.6, p. 32, asks for norms of the two factors of a line projection in Euclidean space.
The chord identity and the comparison for unoriented unit vectors are derived here. -/
theorem chord_comparison (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let g := ‖(ℝ ∙ u).starProjection - (ℝ ∙ v).starProjection‖
    let d := min ‖u-v‖ ‖u+v‖
    2*g = ‖u-v‖ * ‖u+v‖ ∧ g ≤ d ∧ d ≤ √2*g := by
  let g := ‖(ℝ ∙ u).starProjection - (ℝ ∙ v).starProjection‖
  have hn : 0 ≤ g := norm_nonneg _
  have hc : |⟪u, v⟫_ℝ| ≤ 1 := by simpa [hu, hv] using abs_real_inner_le_norm u v
  have hs : g^2 = 1 - ⟪u, v⟫_ℝ^2 := by
    rw [show g = _ from (projection_norm hu hv).1]; apply sq_sqrt
    nlinarith [sq_le_sq₀ (abs_nonneg _) zero_le_one |>.mpr hc, sq_abs ⟪u, v⟫_ℝ]
  have hp := norm_add_sq_real u v; rw [hu, hv] at hp
  have hm := norm_sub_sq_real u v; rw [hu, hv] at hm
  have prod : 2*g = ‖u-v‖ * ‖u+v‖ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, hs, hp, hm]; ring
  refine ⟨prod, ?_, ?_⟩
  · apply le_min <;> apply (sq_le_sq₀ hn (norm_nonneg _)).mp
    · nlinarith only [hs, hm, sq_nonneg (1 - ⟪u, v⟫_ℝ)]
    · nlinarith only [hs, hp, sq_nonneg (1 + ⟪u, v⟫_ℝ)]
  · have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rcases le_total 0 ⟪u, v⟫_ℝ with h | h
    · apply (min_le_left ..).trans
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) hn)).mp; rw [mul_pow, hr, hs]
      nlinarith [hm, mul_nonneg h (sub_nonneg.mpr ((le_abs_self _).trans hc))]
    · apply (min_le_right ..).trans
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) hn)).mp; rw [mul_pow, hr, hs]
      have h' : 0 ≤ 1 + ⟪u, v⟫_ℝ := by linarith [neg_le_of_abs_le hc]
      nlinarith only [hp, mul_nonneg (neg_nonneg.mpr h) h']

end LineProjectionGap
