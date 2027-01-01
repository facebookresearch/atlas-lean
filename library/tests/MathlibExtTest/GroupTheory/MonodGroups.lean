/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.MonodGroups

/-!
# Tests for Monod's groups of piecewise projective homeomorphisms
-/

@[expose] public section

namespace MathlibExtTest.GroupTheory.MonodGroups

open MathlibExt.GroupTheory.MonodGroupsWanted

/-- The projective action in the affine coordinate. -/
private theorem finitePoint_eq_iff {A : Subring ℝ} {m : Matrix.SpecialLinearGroup (Fin 2) A}
    {s t : ℝ} : finitePoint s = projectiveMap A m (finitePoint t) ↔
      (m 1 0 : ℝ) * t + m 1 1 ≠ 0 ∧ s * (m 1 0 * t + m 1 1) = m 0 0 * t + m 0 1 := by
  refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).trans ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨h, hs⟩ ↦ ?_⟩
  · have h0 := congrFun hr 0
    have h1 := congrFun hr 1
    simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct] at h0 h1
    exact ⟨right_ne_zero_of_mul_eq_one h1, by linear_combination (m 0 0 * t + m 0 1) * h1 -
      (m 1 0 * t + m 1 1) * h0⟩
  · refine ⟨(m 1 0 * t + m 1 1 : ℝ)⁻¹, funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
    · simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, ← hs]
      field_simp
    · simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, h]

-- Translation by one belongs to `H(A)` for every subring `A`.
private theorem translation_mem (A : Subring ℝ) : Homeomorph.addRight (1 : ℝ) ∈ monodGroups.H A := by
  have h (t : ℝ) : finitePoint (t + 1) = projectiveMap A
      ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩ (finitePoint t) :=
    finitePoint_eq_iff.2 (by simp)
  exact (monodGroups.mem_H A _).2 ⟨fun s t hst ↦ add_lt_add_left hst 1,
    ⟨∅, by simp, fun _ _ ↦ ⟨_, fun t _ _ ↦ h t⟩⟩, fun _ ↦ ⟨_, 1, one_pos, fun t _ ↦ h t⟩⟩

-- It is the restriction of an element of `G(A)` that fixes infinity.
example (A : Subring ℝ) : ∃ g ∈ monodGroups.G A, g infinity = infinity ∧
    ∀ t, g (finitePoint t) = finitePoint (t + 1) := by
  let g := (monodGroups.restriction A).symm ⟨_, translation_mem A⟩
  refine ⟨g, g.2.1, g.2.2, fun t ↦ ?_⟩
  rw [← monodGroups.restriction_apply, MulEquiv.apply_symm_apply]
  rfl

-- An orientation-reversing homeomorphism belongs to no `H(A)`.
example (A : Subring ℝ) : Homeomorph.neg ℝ ∉ monodGroups.H A := fun h ↦
  absurd (((monodGroups.mem_H A _).1 h).1 zero_lt_one) (by simp)

/-- The matrix `(2, 0; 0, 1/2)`, which acts on the real line as multiplication by four. -/
private noncomputable def scaling : Matrix.SpecialLinearGroup (Fin 2) (⊤ : Subring ℝ) :=
  ⟨!![⟨2, trivial⟩, 0; 0, ⟨1 / 2, trivial⟩], by ext; simp [Matrix.det_fin_two]⟩

private theorem finitePoint_four_mul (t : ℝ) :
    finitePoint (4 * t) = projectiveMap ⊤ scaling (finitePoint t) :=
  finitePoint_eq_iff.2 ⟨by norm_num [scaling], by simp [scaling]; ring⟩

-- Multiplication by four belongs to `H(ℝ)`.
example : Homeomorph.mulLeft₀ (4 : ℝ) four_ne_zero ∈ monodGroups.H ⊤ :=
  (monodGroups.mem_ambient _).2 ⟨fun s t hst ↦ mul_lt_mul_of_pos_left hst four_pos,
    ∅, by simp, fun _ _ ↦ ⟨scaling, fun t _ _ ↦ finitePoint_four_mul t⟩⟩

-- Multiplication by four does not belong to `H(ℤ)`.
example : Homeomorph.mulLeft₀ (4 : ℝ) four_ne_zero ∉ monodGroups.H ⊥ := by
  intro h
  obtain ⟨-, ⟨B, -, hB⟩, -⟩ := (monodGroups.mem_H _ _).1 h
  obtain ⟨M, hM⟩ := B.bddAbove
  have hlt {y b : ℝ} (hy : M + 1 ≤ y) (hb : b ∈ B) : b < y := by linarith [hM hb]
  have hnot {y : ℝ} (hy : M + 1 ≤ y) : y ∉ B := fun h ↦ (hlt hy h).false
  obtain ⟨m, hm⟩ := hB (M + 1) (hnot le_rfl)
  have key (y : ℝ) (hy : M + 1 ≤ y) : 4 * y * (m 1 0 * y + m 1 1) = m 0 0 * y + m 0 1 :=
    (finitePoint_eq_iff.1 (hm y (hnot hy) fun b hb ↦
      iff_of_false (hlt le_rfl hb).not_gt (hlt hy hb).not_gt)).2
  have h0 := key (M + 1) le_rfl
  have h1 := key (M + 2) (by linarith)
  have h2 := key (M + 3) (by linarith)
  have hc : (m 1 0 : ℝ) = 0 := by linear_combination (h0 - 2 * h1 + h2) / 8
  have ha : (m 0 0 : ℝ) = 4 * m 1 1 := by
    rw [hc] at h0 h1
    linear_combination h0 - h1
  have hdet : (m 0 0 : ℝ) * m 1 1 - m 0 1 * m 1 0 = 1 := by
    have := congrArg Subtype.val ((Matrix.det_fin_two _).symm.trans m.2)
    simpa using this
  obtain ⟨d, hd⟩ : ∃ d : ℤ, (d : ℝ) = m 1 1 := Subring.mem_bot.1 (m 1 1).2
  rw [ha, hc, ← hd, mul_zero, sub_zero, mul_assoc] at hdet
  have h4 : (4 : ℤ) ∣ 1 := ⟨d * d, by exact_mod_cast hdet.symm⟩
  norm_num at h4

/-- The homeomorphism equal to `t` for `t ≤ 0` and to `4 * t` for `0 ≤ t`. -/
private noncomputable def bend : ℝ ≃ₜ ℝ where
  toFun t := max t (4 * t)
  invFun t := min t (t / 4)
  left_inv t := by
    change min (max t (4 * t)) (max t (4 * t) / 4) = t
    rcases le_total t 0 with h | h
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
  right_inv t := by
    change max (min t (t / 4)) (4 * min t (t / 4)) = t
    rcases le_total t 0 with h | h
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring

-- A homeomorphism with a breakpoint at zero belongs to `H(ℝ)`.
example : bend ∈ monodGroups.H ⊤ := by
  refine (monodGroups.mem_ambient _).2 ⟨fun s t hst ↦ max_lt_max hst (by linarith), {0}, ?_,
    fun x hx ↦ ?_⟩
  · simp only [Finset.mem_singleton, forall_eq]
    refine ⟨scaling, by norm_num [scaling, abs_of_pos], ?_⟩
    rw [← finitePoint_four_mul, mul_zero]
  · rcases lt_or_gt_of_ne (by simpa using hx : x ≠ 0) with hx | hx
    · refine ⟨1, fun y _ hxy ↦ ?_⟩
      have hy : y < 0 := (hxy 0 (by simp)).1 hx
      rw [show bend y = y from max_eq_left (by linarith)]
      exact finitePoint_eq_iff.2 (by simp)
    · refine ⟨scaling, fun y _ hxy ↦ ?_⟩
      have hy : 0 ≤ y := not_lt.1 fun h ↦ hx.not_gt ((hxy 0 (by simp)).2 h)
      rw [show bend y = 4 * y from max_eq_right (by linarith)]
      exact finitePoint_four_mul y

end MathlibExtTest.GroupTheory.MonodGroups
