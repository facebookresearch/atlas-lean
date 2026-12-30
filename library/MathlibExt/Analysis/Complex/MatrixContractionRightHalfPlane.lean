/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Bounded holomorphic matrix functions with contractive boundary values

Let `T` be a matrix-valued function, bounded and holomorphic on the open right half-plane and
continuous up to the imaginary axis. If `T (y * I)` is a contraction for every real `y`
(`T (y * I) * (T (y * I))ᴴ ≤ 1`), then `T z` is a contraction on the closed right half-plane:
`T z * (T z)ᴴ ≤ 1`. Unitary boundary values `T (y * I) * (T (y * I))ᴴ = 1` are a special case.

By continuity, `T` is also bounded on the closed right half-plane. The `L²` operator norm of `T`
is at most `1` on the imaginary axis and bounded on the closed right half-plane, hence on the
nonnegative real ray, so the Phragmén–Lindelöf principle for the right half-plane gives
`‖T z‖ ≤ 1` for `z` in the closed right half-plane, which is equivalent to `T z * (T z)ᴴ ≤ 1` in
the Loewner order. The growth estimate is the boundedness on the closed right half-plane used in
the proof. For an empty index type the statement is trivial, since all such matrices are equal.

## Main results

* `Matrix.mul_conjTranspose_le_one_of_unitary_imaginary_axis`: the contraction bound.
-/

@[expose] public section

open Complex Filter Set
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace Matrix

/-- A finite square matrix function, bounded on the open right half-plane, holomorphic on
`{0 < re z}` and continuous on its closure, with contractive values
`T (y * I) * (T (y * I))ᴴ ≤ 1` on the imaginary axis, satisfies `T z * (T z)ᴴ ≤ 1` for every
`z` with `0 ≤ re z`. Unitary boundary values `T (y * I) * (T (y * I))ᴴ = 1` and boundedness on
the closed right half-plane are a special case. -/
theorem mul_conjTranspose_le_one_of_unitary_imaginary_axis {n : Type} [Fintype n]
    [DecidableEq n] (T : ℂ → Matrix n n ℂ)
    (hT : DiffContOnCl ℂ T {z : ℂ | 0 < z.re})
    (hbounded : Bornology.IsBounded (T '' {z : ℂ | 0 < z.re}))
    (hunitary : ∀ y : ℝ, T (y * I) * (T (y * I)).conjTranspose ≤ 1) :
    ∀ z : ℂ, 0 ≤ z.re → T z * (T z).conjTranspose ≤ 1 := by
  intro z hz
  rcases isEmpty_or_nonempty n with hn | hn
  · exact le_of_eq (Subsingleton.elim _ _)
  replace hbounded : Bornology.IsBounded (T '' {z : ℂ | 0 ≤ z.re}) := by
    have hcl : closure {z : ℂ | 0 < z.re} = {z : ℂ | 0 ≤ z.re} := by simp
    rw [← hcl]
    exact hbounded.closure.subset (hT.continuousOn.image_closure)
  have hnorm_bounded : ∃ C : ℝ, ∀ w : ℂ, 0 ≤ w.re → ‖T w‖ ≤ C := by
    rcases (isBounded_iff_forall_norm_le.mp hbounded) with ⟨C, hC⟩
    exact ⟨C, fun w hw => hC (T w) ⟨w, hw, rfl⟩⟩
  have hgrowth : ∃ c < (2 : ℝ), ∃ B,
      T =O[Bornology.cobounded ℂ ⊓ Filter.principal {w : ℂ | 0 < w.re}]
        fun w => Real.exp (B * ‖w‖ ^ c) := by
    refine ⟨0, by norm_num, 0, ?_⟩
    rcases hnorm_bounded with ⟨C, hC⟩
    refine Asymptotics.IsBigO.of_bound (max C 0) ?_
    rw [Filter.eventually_inf_principal]
    filter_upwards [] with w hw
    simp only [zero_mul, Real.exp_zero]
    simpa using (hC w hw.le).trans (le_max_left C 0)
  have him : ∀ y : ℝ, ‖T (y * I)‖ ≤ (1 : ℝ) := by
    intro y
    have hnn : 0 ≤ T (y * I) * star (T (y * I)) := mul_star_self_nonneg _
    have hle : T (y * I) * star (T (y * I)) ≤ 1 := by
      simpa [Matrix.star_eq_conjTranspose] using hunitary y
    have h1 : ‖T (y * I) * star (T (y * I))‖ ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ hnn).2 hle
    rw [CStarRing.norm_self_mul_star] at h1
    nlinarith [norm_nonneg (T (y * I))]
  have hreal : Filter.IsBoundedUnder (fun a b : ℝ => a ≤ b) Filter.atTop
      (fun x : ℝ => ‖T (x : ℂ)‖) := by
    rcases hnorm_bounded with ⟨C, hC⟩
    refine ⟨C, Filter.eventually_map.2 ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    exact hC (x : ℂ) (by simpa using hx)
  have hnorm : ‖T z‖ ≤ (1 : ℝ) :=
    PhragmenLindelof.right_half_plane_of_bounded_on_real hT hgrowth hreal him hz
  rw [Matrix.le_iff]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_one.sub (Matrix.isHermitian_mul_conjTranspose_self (T z))
  · intro v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec]
    apply sub_nonneg.mpr
    rw [← Matrix.mulVec_mulVec v (T z) (T z).conjTranspose]
    rw [Matrix.dotProduct_mulVec]
    have heq : Matrix.vecMul (star v) (T z) = star (Matrix.mulVec (T z).conjTranspose v) := by
      simpa only [Matrix.conjTranspose_conjTranspose] using
        (Matrix.star_mulVec (T z).conjTranspose v).symm
    rw [heq]
    let x : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm v
    have hv := Matrix.l2_opNorm_mulVec (T z).conjTranspose x
    have hx : ‖x‖ ^ 2 = RCLike.re (star v ⬝ᵥ v) := by
      rw [@norm_sq_eq_re_inner ℂ _ _ _ _]
      change RCLike.re (v ⬝ᵥ star v) = _
      rw [dotProduct_comm]
    have hAx : ‖(EuclideanSpace.equiv n ℂ).symm (Matrix.mulVec (T z).conjTranspose v)‖ ^ 2 =
        RCLike.re (star (Matrix.mulVec (T z).conjTranspose v) ⬝ᵥ
          (Matrix.mulVec (T z).conjTranspose v)) := by
      rw [@norm_sq_eq_re_inner ℂ _ _ _ _]
      change RCLike.re ((Matrix.mulVec (T z).conjTranspose v) ⬝ᵥ
        star (Matrix.mulVec (T z).conjTranspose v)) = _
      rw [dotProduct_comm]
    rw [RCLike.le_iff_re_im]
    constructor
    · rw [← hx, ← hAx]
      exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 <| hv.trans <| by
        rw [Matrix.l2_opNorm_conjTranspose]
        nlinarith [norm_nonneg x]
    · have hleft : RCLike.im (star (Matrix.mulVec (T z).conjTranspose v) ⬝ᵥ
          (Matrix.mulVec (T z).conjTranspose v)) = 0 := by
        simpa only [Matrix.one_mulVec] using
          (Matrix.isHermitian_one.im_star_dotProduct_mulVec_self
            (Matrix.mulVec (T z).conjTranspose v))
      have hright : RCLike.im (star v ⬝ᵥ v) = 0 := by
        simpa only [Matrix.one_mulVec] using
          (Matrix.isHermitian_one.im_star_dotProduct_mulVec_self v)
      rw [hleft, hright]

end Matrix
