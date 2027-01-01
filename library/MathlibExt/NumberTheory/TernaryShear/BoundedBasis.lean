/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.LatticeBoxes
import MathlibExt.Probability.Statistics.Survival.CoxAsymptoticsVector
import Mathlib.Tactic.Linarith

/-!
# Bounded lattice representatives in three dimensions

Start with three independent integral columns with bounded images. While
their absolute determinant exceeds one, replace a column by an integer
point of the half-open parallelepiped to decrease it strictly. Each step
costs at most a factor of three in the bound on the images.
-/

@[expose] public noncomputable section

open Matrix Set Metric
open scoped Matrix.Norms.Elementwise

namespace MathlibExt.NumberTheory.TernaryShear

private theorem point {R : IMat} (hd : R.det ≠ 0) (hu : ¬ IsUnit R) :
    ∃ (x : IVec) (v : Vec) (i : Fin 3), over R *ᵥ v = embed x ∧
      (∀ j, 0 ≤ v j ∧ v j < 1) ∧ 0 < v i := by
  let A := (over R)⁻¹
  let S : IMat := Matrix.of fun i j => ⌊A i j⌋
  have hr : IsUnit (over R).det := by rw [det_over, isUnit_iff_ne_zero]; exact_mod_cast hd
  have hs : A ≠ over S := by
    intro h
    have he : R * S = 1 := by
      apply over_injective
      rw [map_mul, ← h, map_one]
      exact Matrix.mul_nonsing_inv _ hr
    exact hu (isUnit_of_mul_isUnit_left (show IsUnit (R * S) by rw [he]; exact isUnit_one))
  obtain ⟨i, j, hij⟩ := not_forall.mp (mt Matrix.ext hs) |>.imp fun _ => not_forall.mp
  let v : Vec := fun k => A k j - (S k j : ℝ)
  have hv (k) : 0 ≤ v k ∧ v k < 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  refine ⟨Pi.single j 1 - R *ᵥ S.col j, v, i, ?_, hv, lt_of_le_of_ne (hv i).1 ?_⟩
  · have he : v = A *ᵥ Pi.single j 1 - embed (S.col j) := by
      rw [mulVec_single_one]
      rfl
    have h1 : embed (Pi.single j 1) = Pi.single j 1 := by
      ext k
      simp [embed, Pi.single_apply]
    rw [he, mulVec_sub, mulVec_mulVec, show over R * A = 1 from mul_nonsing_inv _ hr,
      one_mulVec, embed_sub, h1, embed_mul]
  · exact (sub_ne_zero.mpr hij).symm

/-- Replacing column `i` by an integral column with real coordinates
`v` relative to the old columns multiplies the determinant by `v i`, by
`Matrix.det_updateCol_sum`. -/
private theorem replacement_det (R : IMat) (x : IVec) (v : Vec) (i : Fin 3)
    (hv : over R *ᵥ v = embed x) :
    ((R.updateCol i x).det : ℝ) = v i * R.det := by
  have he : over (R.updateCol i x) = (over R).updateCol i (embed x) :=
    Matrix.map_updateCol (Int.castRingHom ℝ)
  rw [← det_over, he, ← hv, ← det_over R]
  convert Matrix.det_updateCol_sum (over R) i v using 1
  congr 2
  ext j
  simp [mulVec, dotProduct, mul_comm]

/-- For a matrix of integral columns with image entries bounded by `L`,
replacing a column by an integral column with coefficients in `[0, 1)`
relative to the old ones leaves image entries bounded by `3 * L`. Apply
`MathlibExt.Probability.Statistics.CoxAsymptoticsVector.norm_mulVec_le`
to the replacement column. -/
private theorem replacement_bound {L : ℝ} {R : IMat} {g : Mat} (h : ‖g * over R‖ ≤ L)
    {x : IVec} {v : Vec} (hv : over R *ᵥ v = embed x)
    (hb : ∀ j, 0 ≤ v j ∧ v j < 1) (i : Fin 3) :
    ‖g * over (R.updateCol i x)‖ ≤ 3 * L := by
  have hp := (norm_nonneg _).trans h
  have he : over (R.updateCol i x) = (over R).updateCol i (embed x) :=
    Matrix.map_updateCol (Int.castRingHom ℝ)
  rw [he, ← hv, mul_updateCol, mulVec_mulVec, Matrix.norm_le_iff (by positivity)]
  intro j k
  rw [updateCol_apply]
  split
  · have hv' : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => by
      rw [Real.norm_of_nonneg (hb l).1]
      exact (hb l).2.le
    have hm := MathlibExt.Probability.Statistics.CoxAsymptoticsVector.norm_mulVec_le
      (g * over R) hp (fun p q => by
        simpa only [Real.norm_eq_abs] using (Matrix.norm_le_iff hp).mp h p q) v
    exact (norm_le_pi_norm _ j).trans (hm.trans
      (by simpa using mul_le_of_le_one_right (show 0 ≤ (3 : ℝ) * L by positivity) hv'))
  · exact (Matrix.norm_apply_le_norm _).trans (by linarith)

private theorem reduce (g : Mat) (N : ℕ) (R : IMat) (hd : R.det ≠ 0)
    (hn : R.det.natAbs ≤ N) {L : ℝ} (h : ‖g * over R‖ ≤ L) :
    ∃ γ : Change, ‖g * basis γ‖ ≤ 3 ^ N * L := by
  induction N generalizing R L with
  | zero => simp [hd] at hn
  | succ N ih =>
    by_cases hu : IsUnit R
    · refine ⟨hu.unit, h.trans ?_⟩
      exact le_mul_of_one_le_left ((norm_nonneg _).trans h) (one_le_pow₀ (by norm_num))
    obtain ⟨x, v, i, hv, hb, hi⟩ := point hd hu
    let S := R.updateCol i x
    have he : |(S.det : ℝ)| = v i * |(R.det : ℝ)| := by
      rw [show (S.det : ℝ) = _ from replacement_det R x v i hv, abs_mul, abs_of_pos hi]
    have hp : 0 < |(R.det : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
    have hs : S.det ≠ 0 := by
      intro e
      have := he.symm ▸ mul_pos hi hp
      simp [e] at this
    have hlt : S.det.natAbs < R.det.natAbs := by
      have lt := he.trans_lt (mul_lt_of_lt_one_left hp (hb i).2)
      have : |S.det| < |R.det| := by exact_mod_cast lt
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at this
      exact_mod_cast this
    obtain ⟨γ, hγ⟩ := ih S hs (by omega) (replacement_bound h hv hb i)
    exact ⟨γ, by rwa [pow_succ, mul_assoc]⟩

/-- With positive absolute determinant `Δ` and separation `δ > 0`, all real
ternary frames have integral changes of basis into one compact set of frames
of the same absolute determinant. -/
theorem bounded_basis {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) :
    ∃ K : Set Mat, IsCompact K ∧ (∀ g ∈ K, |g.det| = Δ) ∧
      ∀ g : Mat, |g.det| = Δ → Separated δ g → ∃ γ : Change, g * basis γ ∈ K := by
  obtain ⟨L, hL⟩ := exists_gt (max δ (Δ / (δ / 4) ^ 2))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hL
  have hc := (continuous_id (X := Mat)).matrix_det
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Mat) L).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (B / Δ)
  refine ⟨closedBall 0 (3 ^ N * L) ∩ {g : Mat | |g.det| = Δ},
    (isCompact_closedBall _ _).inter_right (isClosed_eq hc.abs continuous_const),
    fun _ hg => hg.2, ?_⟩
  intro g hg hs
  have hn : g.det ≠ 0 := abs_pos.mp (hg.symm ▸ hΔ)
  obtain ⟨R, hd, hr⟩ := short_columns hδ h₁ hn hs (hg.symm ▸ (div_lt_iff₀ (by positivity)).mp h₂)
  have hb := hB (g * over R) (by rwa [mem_closedBall_zero_iff])
  change ‖(g * over R).det‖ ≤ B at hb
  rw [Real.norm_eq_abs, det_mul, abs_mul, hg, det_over] at hb
  have hi : R.det.natAbs ≤ N := by
    have hlt := hb.trans_lt ((div_lt_iff₀' hΔ).mp hN)
    have he : |R.det| < (N : ℤ) := by exact_mod_cast (lt_of_mul_lt_mul_left hlt hΔ.le)
    rw [← Int.natCast_natAbs] at he
    exact le_of_lt (by exact_mod_cast he)
  obtain ⟨γ, hγ⟩ := reduce g N R hd hi hr
  exact ⟨γ, mem_closedBall_zero_iff.mpr hγ, by
    change |(g * basis γ).det| = Δ
    rw [det_mul, abs_mul, det_basis, mul_one, hg]⟩

end MathlibExt.NumberTheory.TernaryShear
