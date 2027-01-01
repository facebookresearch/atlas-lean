/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.IntegralFrames
public import MathlibExt.Dynamics.IndefiniteValues.PlaneReduction
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Bounded representatives in dimension three

In a frame with a positive lower bound on lengths of nonzero integer combinations,
choose a primitive column within a factor of `√2` of the minimum in the sup norm.
Project parallel to that column onto a coordinate plane chosen using its largest entry.
Rounding the discarded coordinate bounds the loss of length. Apply plane
reduction and lift the two new columns by the same rounding procedure.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- All images of nonzero integer columns have sup norm at least `η`. -/
def Separated (η : ℝ) (g : M3) : Prop :=
  ∀ z : Z3, z ≠ 0 → η ≤ ‖g.mulVec (realCol z)‖

private theorem first_lower {g : M3} {η : ℝ} (h : Separated η g) : η ≤ ‖g.col 0‖ := by
  rw [← Matrix.mulVec_single_one]
  have he : (Pi.single 0 1 : V3) = realCol ![1,0,0] := by
    funext i
    fin_cases i <;> simp [realCol]
  rw [he]
  exact h _ (by decide)

/-- A change of frame preserves a given lower bound on nonzero lengths. -/
theorem Separated.change {g f : M3} {η : ℝ} (h : Separated η g) (hf : Change f) :
    Separated η (g * f) := by
  intro z hz
  obtain ⟨w, hw, he⟩ := hf.nonzero hz
  rw [← Matrix.mulVec_mulVec, he]
  exact h _ hw

private theorem near_column {g : M3} {η : ℝ} (hη : 0 < η) (h : Separated η g) :
    ∃ γ : M3, Change γ ∧ Separated (2 * ‖(g * γ).col 0‖ / 3) (g * γ) := by
  let s := {x | ∃ z : Z3, z ≠ 0 ∧ x = ‖g.mulVec (realCol z)‖ ^ 2}
  have hs : s.Nonempty := ⟨_, ![1,0,0], by decide, rfl⟩
  have hl : ∀ x ∈ s, η ^ 2 ≤ x := by
    rintro _ ⟨z, hz, rfl⟩
    exact pow_le_pow_left₀ hη.le (h z hz) _
  obtain ⟨_, ⟨z, hz, rfl⟩, hmin⟩ := near_minimum hs (sq_pos_of_pos hη) hl
  obtain ⟨d, γ, hd, hγ, he⟩ := extend_column hz
  refine ⟨γ, hγ, fun u hu => ?_⟩
  obtain ⟨w, hw, he'⟩ := hγ.nonzero hu
  have h1 := hmin _ ⟨w, hw, rfl⟩
  rw [he, Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs] at h1
  rw [Matrix.col_mul_eq_mulVec_col, ← Matrix.mulVec_mulVec, he']
  have h2 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  have h3 := le_mul_of_one_le_left (norm_nonneg (g.mulVec (γ.col 0))) h2
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 2, norm_nonneg (g.mulVec (realCol w))]

private def slope (g : M3) (j : Fin 3) := g 0 j / g 0 0

private def proj (g : M3) (i j : Fin 3) := g i j - g i 0 * slope g j

private theorem proj_det {g : M3} (ha : g 0 0 ≠ 0) :
    g 0 0 * (proj g 1 1 * proj g 2 2 - proj g 1 2 * proj g 2 1) = g.det := by
  rw [Matrix.det_fin_three]
  unfold proj slope
  field_simp
  ring

private def shift (g : M3) (m n : ℤ) := -round (coord (slope g 1) (slope g 2) m n)

private theorem lift_bound {g : M3} (h : ∀ i, |g i 0| ≤ |g 0 0|) (m n : ℤ) (i : Fin 3) :
    |g i 0 * shift g m n + g i 1 * m + g i 2 * n| ≤
      |g 0 0| / 2 + |coord (proj g i 1) (proj g i 2) m n| := by
  let x := coord (slope g 1) (slope g 2) m n
  rw [show g i 0 * shift g m n + g i 1 * m + g i 2 * n =
    g i 0 * (x - round x) + coord (proj g i 1) (proj g i 2) m n by
      simp only [shift, Int.cast_neg, x, proj, coord]
      ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply add_le_add_left
  linarith [h i, mul_le_mul_of_nonneg_left (abs_sub_round x) (abs_nonneg (g i 0))]

private theorem proj_coord {g : M3} (ha : g 0 0 ≠ 0) (m n : ℤ) (i : Fin 3) :
    |coord (proj g i 1) (proj g i 2) m n| ^ 2 ≤
      lengthSq (proj g 1 1) (proj g 1 2) (proj g 2 1) (proj g 2 2) m n := by
  rw [sq_abs]
  unfold lengthSq
  fin_cases i
  · have he (j) : proj g 0 j = 0 := by unfold proj slope; field_simp; ring
    change coord (proj g 0 1) (proj g 0 2) m n ^ 2 ≤ _
    rw [he, he, show coord 0 0 m n = 0 by simp [coord], zero_pow (by decide : 2 ≠ 0)]
    positivity
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

private theorem thick_proj {g : M3} (ha : g 0 0 ≠ 0) (h : ∀ i, |g i 0| ≤ |g 0 0|)
    (hs : Separated (2 * |g 0 0| / 3) g) :
    Thick (|g 0 0| / 6) (proj g 1 1) (proj g 1 2) (proj g 2 1) (proj g 2 2) := by
  intro m n hmn
  have hz : (![shift g m n, m, n] : Z3) ≠ 0 := by
    intro he
    rcases hmn with hm | hn
    · exact hm (congrFun he 1)
    · exact hn (congrFun he 2)
  have hn := hs _ hz
  by_contra! hlt
  apply (not_lt.mpr hn)
  apply (pi_norm_lt_iff (by positivity)).mpr
  intro i
  simp [Real.norm_eq_abs, Matrix.mulVec, dotProduct, Fin.sum_univ_three, realCol]
  have hc := (proj_coord ha m n i).trans_lt hlt
  have hd := lift_bound h m n i
  nlinarith [abs_nonneg (g 0 0)]

private theorem proj_bounds {D a η d : ℝ} (hη : 0 < η) (ha : η ≤ a) (hd : a * |d| = D)
    (hmin : (a / 6) ^ 2 ≤ 2 * |d|) :
    a ≤ 72 * D / η ^ 2 ∧ 2 * |d| / (a / 6) ≤ 12 * D / η ^ 2 := by
  have hp := hη.trans_le ha
  have h1 := pow_le_pow_left₀ hη.le ha 2
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans
      (show a ^ 2 ≤ 72 * |d| by linarith)) hp.le]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg d), congrArg (· * a) hd]

private theorem pivot_reduction {g : M3} {η D : ℝ}
    (hη : 0 < η) (ha : η ≤ |g 0 0|) (hd : |g.det| = D)
    (h : ∀ i, |g i 0| ≤ |g 0 0|) (hs : Separated (2 * |g 0 0| / 3) g) :
    ∃ γ : M3, Change γ ∧ ∀ i j, |(g * γ) i j| ≤ 72 * D / η ^ 2 := by
  have hp := hη.trans_le ha
  have ha' := abs_pos.mp hp
  have hd' := congrArg abs (proj_det ha')
  rw [abs_mul, hd] at hd'
  obtain ⟨hmin, i, j, k, l, hdet, h1, h2⟩ :=
    reduce_plane (by positivity) (thick_proj ha' h hs)
  obtain ⟨h3, h4⟩ := proj_bounds hη ha hd' hmin
  have hh (m n : ℤ)
      (hmn : lengthSq (proj g 1 1) (proj g 1 2) (proj g 2 1) (proj g 2 2) m n ≤
        (2 * |proj g 1 1 * proj g 2 2 - proj g 1 2 * proj g 2 1| / (|g 0 0| / 6)) ^ 2)
      (r : Fin 3) :
      |g r 0 * shift g m n + g r 1 * m + g r 2 * n| ≤ 72 * D / η ^ 2 := by
    have hc := (proj_coord ha' m n r).trans hmn
    have hc' := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hc
    apply (lift_bound h m n r).trans
    have he : 72 * D / η ^ 2 = 6 * (12 * D / η ^ 2) := by ring
    linarith
  refine ⟨_, change_liftPlane hdet (shift g i j) (shift g k l), fun r c => ?_⟩
  fin_cases c
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, liftPlane] using (h r).trans h3
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, liftPlane] using hh i j h1 r
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, liftPlane] using hh k l h2 r

private theorem reorder_pivot {g : M3} {η D : ℝ}
    (hη : 0 < η) (ha : η ≤ ‖g.col 0‖) (hd : |g.det| = D)
    (hs : Separated (2 * ‖g.col 0‖ / 3) g) :
    ∃ γ : M3, Change γ ∧ ∀ i j, |(g * γ) i j| ≤ 72 * D / η ^ 2 := by
  obtain ⟨p, _, hp⟩ := Finset.univ.exists_max_image (fun i => |g i 0|) Finset.univ_nonempty
  have he : ‖g.col 0‖ = |g p 0| := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      exact fun i => hp i (Finset.mem_univ i)
    · exact norm_le_pi_norm (g.col 0) p
  let e := Equiv.swap (0 : Fin 3) p
  let f := g.submatrix e id
  have h0 : f 0 0 = g p 0 := by simp [f, e]
  have hf : Separated (2 * |f 0 0| / 3) f := by
    intro z hz
    rw [h0, ← he]
    apply (hs z hz).trans
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    obtain ⟨r, rfl⟩ := e.surjective i
    exact norm_le_pi_norm (f.mulVec (realCol z)) r
  have hd' : |f.det| = D := (Matrix.abs_det_submatrix_equiv_equiv e (Equiv.refl _) g).trans hd
  have hp' : ∀ i, |f i 0| ≤ |f 0 0| := fun i => by rw [h0]; exact hp _ (Finset.mem_univ _)
  obtain ⟨γ, hγ, hb⟩ := pivot_reduction hη (by rwa [h0, ← he]) hd' hp' hf
  refine ⟨γ, hγ, fun i j => ?_⟩
  obtain ⟨r, rfl⟩ := e.surjective i
  exact hb r j

/-- For any positive separation `η` and fixed absolute determinant `D`,
a single compact set meets the orbit of each `η`-separated frame of absolute
determinant `D` under integral changes of determinant one on the right. -/
theorem compact_representatives {η : ℝ} (hη : 0 < η) (D : ℝ) :
    ∃ C : Set M3, IsCompact C ∧ ∀ g : M3, |g.det| = D → Separated η g →
      ∃ γ : M3, Change γ ∧ g * γ ∈ C := by
  let B := 72 * D / η ^ 2
  refine ⟨(Set.Icc (-B) B).matrix, isCompact_Icc.matrix, fun g hd hs => ?_⟩
  obtain ⟨γ, hγ, hmin⟩ := near_column hη hs
  obtain ⟨f, hf, hb⟩ := reorder_pivot hη (first_lower (hs.change hγ))
    (by rw [Matrix.det_mul, hγ.det, mul_one, hd]) hmin
  refine ⟨γ * f, hγ.mul hf, ?_⟩
  rw [← mul_assoc]
  exact Set.mem_matrix.mpr fun i j => abs_le.mp (hb i j)

end MathlibExt.Dynamics.IndefiniteValues
