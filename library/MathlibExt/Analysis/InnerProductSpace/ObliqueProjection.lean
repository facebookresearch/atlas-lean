/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Norms of oblique projections

An idempotent continuous linear map `Q` of a real inner product space `E` projects `E` onto its
range `U` along its kernel; it is the orthogonal projection `Π` onto `U` only when its kernel is
`Uᗮ`. This file compares the two.

* Since `Q` fixes `U`, `x - Q x = (1 - Q) (x - Π x)`, so `‖x - Q x‖ ≤ ‖1 - Q‖ ‖x - Π x‖`, and
  `‖1 - Q‖` is the least such constant.
* `‖Q‖ = ‖1 - Q‖` when `U` is neither `{0}` nor `E`.
* If the kernel of `Q` is `Wᗮ`, then `‖Q‖` is the least `c` with `‖u‖ ≤ c ‖Π_W u‖` on `U`.

## Main statements

* `isLeast_norm_one_sub`: the three statements above.

## Implementation notes

For `‖Q‖ ≤ ‖1 - Q‖`, write `y = u + v` with `u = Q y` and `v = y - Q y`, both nonzero. The vector
`x = (‖v‖ / ‖u‖) u + (‖u‖ / ‖v‖) v` has the norm of `y`, and `(1 - Q) x = (‖u‖ / ‖v‖) v` has norm
`‖u‖ = ‖Q y‖`.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.ObliqueProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- A projection fixes the points of its range.
private theorem apply_apply {Q : E →L[ℝ] E} (hQ : IsIdempotentElem Q) (y : E) : Q (Q y) = Q y :=
  congrArg (fun f : E →L[ℝ] E => f y) hQ.eq

-- A nonzero projection has norm at least `1`.
private theorem one_le_norm {R : E →L[ℝ] E} (hR : IsIdempotentElem R) (h : R ≠ 0) : 1 ≤ ‖R‖ := by
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 h
  have h2 := R.le_opNorm (R z)
  rw [apply_apply hR] at h2
  exact (le_mul_iff_one_le_left (norm_pos_iff.2 hz)).1 h2

-- A projection other than the identity has norm at most that of the complementary projection.
private theorem norm_le_norm_one_sub {R : E →L[ℝ] E} (hR : IsIdempotentElem R) (h : 1 - R ≠ 0) :
    ‖R‖ ≤ ‖1 - R‖ := by
  refine R.opNorm_le_bound (norm_nonneg _) fun y => ?_
  by_cases hu : R y = 0
  · rw [hu, norm_zero]
    positivity
  by_cases hv : y - R y = 0
  · rw [(sub_eq_zero.1 hv).symm]
    have := one_le_norm hR.one_sub h
    nlinarith [norm_nonneg y]
  have hu' : 0 < ‖R y‖ := norm_pos_iff.2 hu
  have hv' : 0 < ‖y - R y‖ := norm_pos_iff.2 hv
  set a := ‖y - R y‖ / ‖R y‖
  set b := ‖R y‖ / ‖y - R y‖
  have ha : a * ‖R y‖ = ‖y - R y‖ := div_mul_cancel₀ _ hu'.ne'
  have hb : b * ‖y - R y‖ = ‖R y‖ := div_mul_cancel₀ _ hv'.ne'
  have hab : a * b = 1 := by
    simp only [a, b]
    field_simp
  have h1 : (1 - R) (a • R y + b • (y - R y)) = b • (y - R y) := by
    simp [apply_apply hR]
  have h2 : ‖a • R y + b • (y - R y)‖ = ‖y‖ := by
    have hy : y = R y + (y - R y) := by abel
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    conv_rhs => rw [hy]
    rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_of_nonneg (by positivity : 0 ≤ a),
      Real.norm_of_nonneg (by positivity : 0 ≤ b)]
    linear_combination (‖R y‖ * a + ‖y - R y‖) * ha + (b * ‖y - R y‖ + ‖R y‖) * hb +
      2 * inner ℝ (R y) (y - R y) * hab
  calc ‖R y‖ = ‖b • (y - R y)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hb]
    _ = ‖(1 - R) (a • R y + b • (y - R y))‖ := by rw [h1]
    _ ≤ ‖1 - R‖ * ‖a • R y + b • (y - R y)‖ := (1 - R).le_opNorm _
    _ = ‖1 - R‖ * ‖y‖ := by rw [h2]

/-- **Norms of oblique projections.** Let $E$ be a real inner product space, $U$ a subspace of $E$
on which the orthogonal projection $\Pi$ exists (for instance a complete subspace), and $Q$ a
continuous linear map of $E$ with $Q^2 = Q$ and range $U$. Write $\lVert A \rVert$ for the
operator norm of a continuous linear map $A$ of $E$ and $1$ for the identity. Then:

1. $\lVert x - Qx \rVert \le \lVert 1 - Q \rVert \, \lVert x - \Pi x \rVert$ for every $x$, and
   $\lVert 1 - Q \rVert$ is the least constant $\kappa \ge 0$ with
   $\lVert x - Qx \rVert \le \kappa \lVert x - \Pi x \rVert$ for every $x$;
2. if $U \ne \{0\}$ and $U \ne E$, then $\lVert Q \rVert = \lVert 1 - Q \rVert$;
3. if the kernel of $Q$ is the orthogonal complement $W^\perp$ of a subspace $W$ on which the
   orthogonal projection $\Pi_W$ exists, then $\lVert Q \rVert$ is the least constant $c \ge 0$
   with $\lVert u \rVert \le c \lVert \Pi_W u \rVert$ for every $u \in U$.

Source: item 1 is the argument of [B. Scherrer, *Should one compute the Temporal Difference fix
point or minimize the Bellman Residual? The unified oblique projection view* (§4, proof of
Proposition 3, p. 5)][scherrer2010oblique]; items 2 and 3 are derived here. Background for item 2:
D. B. Szyld, *The many proofs of an identity on the norm of oblique projections*, Numerical
Algorithms 42(3–4), 309–323, 2006 (not read; unverified). -/
theorem isLeast_norm_one_sub (U : Submodule ℝ E) [U.HasOrthogonalProjection] {Q : E →L[ℝ] E}
    (hQ : IsIdempotentElem Q) (hU : LinearMap.range (Q : E →ₗ[ℝ] E) = U) :
    IsLeast {κ : ℝ | 0 ≤ κ ∧ ∀ x, ‖x - Q x‖ ≤ κ * ‖x - U.starProjection x‖} ‖1 - Q‖ ∧
    (U ≠ ⊥ → U ≠ ⊤ → ‖Q‖ = ‖1 - Q‖) ∧
    ∀ (W : Submodule ℝ E) [W.HasOrthogonalProjection], LinearMap.ker (Q : E →ₗ[ℝ] E) = Wᗮ →
      IsLeast {c : ℝ | 0 ≤ c ∧ ∀ u ∈ U, ‖u‖ ≤ c * ‖W.starProjection u‖} ‖Q‖ := by
  have hfix : ∀ u ∈ U, Q u = u := fun u hu => by
    rw [← hU] at hu
    obtain ⟨y, rfl⟩ := hu
    exact apply_apply hQ y
  have hmem : ∀ y, Q y ∈ U := fun y => hU ▸ LinearMap.mem_range_self _ y
  refine ⟨⟨⟨norm_nonneg _, fun x => ?_⟩, fun κ ⟨hκ, h⟩ => ?_⟩, fun h0 h1 => ?_,
    fun W _ hW => ⟨⟨norm_nonneg _, fun u hu => ?_⟩, fun c ⟨hc, h⟩ => ?_⟩⟩
  · -- `x - Q x = (1 - Q) (x - Π x)`
    have e : x - Q x = (1 - Q) (x - U.starProjection x) := by
      simp [hfix _ (U.starProjection_apply_mem x)]
    rw [e]
    exact (1 - Q).le_opNorm _
  · refine (1 - Q).opNorm_le_bound hκ fun y => ?_
    have hy : ‖y - U.starProjection y‖ ≤ ‖y‖ := by
      have h0 := U.starProjection_inner_eq_zero y (U.starProjection y)
        (U.starProjection_apply_mem y)
      have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
      rw [sub_add_cancel] at hp
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        (by nlinarith [sq_nonneg ‖U.starProjection y‖])
    calc ‖(1 - Q) y‖ = ‖y - Q y‖ := by simp
      _ ≤ κ * ‖y - U.starProjection y‖ := h y
      _ ≤ κ * ‖y‖ := mul_le_mul_of_nonneg_left hy hκ
  · -- `Q ≠ 0` and `Q ≠ 1`
    have hQ0 : Q ≠ 0 := fun hQ0 => h0 (by
      rw [← hU, hQ0]
      exact LinearMap.range_zero)
    have hQ1 : 1 - Q ≠ 0 := fun hQ1 => h1 (by
      rw [← hU, ← sub_eq_zero.1 hQ1]
      exact LinearMap.range_id)
    refine le_antisymm (norm_le_norm_one_sub hQ hQ1) ?_
    have := norm_le_norm_one_sub hQ.one_sub (by rwa [sub_sub_cancel])
    rwa [sub_sub_cancel] at this
  · -- `u = Q u = Q (Π_W u)`, since `u - Π_W u ∈ Wᗮ = ker Q`
    have hk : u - W.starProjection u ∈ LinearMap.ker (Q : E →ₗ[ℝ] E) :=
      hW ▸ W.sub_starProjection_mem_orthogonal u
    have e : Q (W.starProjection u) = u := by
      rw [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe, hfix u hu, sub_eq_zero] at hk
      exact hk.symm
    calc ‖u‖ = ‖Q (W.starProjection u)‖ := by rw [e]
      _ ≤ ‖Q‖ * ‖W.starProjection u‖ := Q.le_opNorm _
  · refine Q.opNorm_le_bound hc fun x => ?_
    have hk : x - Q x ∈ Wᗮ := hW ▸ (by
      rw [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe, apply_apply hQ, sub_self])
    have e : W.starProjection (Q x) = W.starProjection x := by
      have := (W.starProjection_apply_eq_zero_iff).2 hk
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
    calc ‖Q x‖ ≤ c * ‖W.starProjection (Q x)‖ := h _ (hmem x)
      _ = c * ‖W.starProjection x‖ := by rw [e]
      _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_left (W.norm_starProjection_apply_le x) hc

end MathlibExt.Analysis.InnerProductSpace.ObliqueProjection
