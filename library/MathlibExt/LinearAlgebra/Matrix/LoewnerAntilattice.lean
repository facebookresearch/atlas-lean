/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order

/-!
# Kadison's antilattice theorem for the Löwner order

A pair of Hermitian matrices has a greatest lower bound among all Hermitian matrices exactly when
one matrix is already a lower bound for the other. Restricting the lower bounds themselves to
positive semidefinite matrices would give a different assertion.

## Main results

* `Matrix.exists_isGLB_pair_iff_comparable`: existence of an infimum for a Hermitian pair.
-/

public section

namespace Matrix

open scoped MatrixOrder ComplexOrder

variable {K n : Type*} [RCLike K]

private def rowSquare (u : n → K) : Matrix n n K := vecMulVec (star u) u

private theorem rowSquare_nonneg (u : n → K) : 0 ≤ rowSquare u :=
  (posSemidef_vecMulVec_star_self u).nonneg

private theorem rowSquare_shrink (c : K) (hc : ‖c‖ ≤ 1) (u : n → K) :
    rowSquare (c • u) ≤ rowSquare u := by
  have h : rowSquare u - rowSquare (c • u) = (1 - ‖c‖ ^ 2) • rowSquare u := by
    ext i j
    change star (u i) * u j - star (c * u i) * (c * u j) =
      (1 - ‖c‖ ^ 2 : ℝ) • (star (u i) * u j)
    rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_sub, RCLike.ofReal_one, RCLike.ofReal_pow,
      ← RCLike.conj_mul c, ← RCLike.star_def, star_mul]
    ring
  apply Matrix.le_iff.mpr; rw [h]
  exact (posSemidef_vecMulVec_star_self u).smul (by nlinarith [norm_nonneg c])

-- Extract a nonzero row of a square-root factor. Its rank-one square is bounded by the full sum.
private theorem exists_rowSquare_le [Finite n] {P : Matrix n n K} (hp : 0 ≤ P) (hn : P ≠ 0) :
    ∃ u : n → K, u ≠ 0 ∧ rowSquare u ≤ P := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  have hs : P = ∑ i, rowSquare (X i) := by
    ext i j
    rw [hX, Matrix.sum_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  obtain ⟨i, hi⟩ : ∃ i, X i ≠ 0 := by
    by_contra! hall
    have hz : X = 0 := funext hall
    simp [hz, hX] at hn
  exact ⟨X i, hi, hs ▸ Finset.single_le_sum (fun j _ ↦ rowSquare_nonneg (X j)) (Finset.mem_univ i)⟩

private theorem common_test_vector [Fintype n] {u v : n → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ x : n → K, u ⬝ᵥ x ≠ 0 ∧ v ⬝ᵥ x ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, u ⬝ᵥ a ≠ 0 := not_forall.mp (fun h ↦ hu (dotProduct_eq_zero_iff.mp h))
  obtain ⟨b, hb⟩ : ∃ b, v ⬝ᵥ b ≠ 0 := not_forall.mp (fun h ↦ hv (dotProduct_eq_zero_iff.mp h))
  by_cases hva : v ⬝ᵥ a = 0
  · by_cases hub : u ⬝ᵥ b = 0
    · refine ⟨a + b, ?_, ?_⟩
      · simpa [dotProduct_add, hub] using ha
      · simpa [dotProduct_add, hva] using hb
    · exact ⟨b, hub, hb⟩
  · exact ⟨a, ha, hva⟩

private theorem rowSquare_eval [Fintype n] (u x : n → K) :
    RCLike.re (star x ⬝ᵥ rowSquare u *ᵥ x) = ‖u ⬝ᵥ x‖ ^ 2 := by
  rw [rowSquare, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, star_dotProduct_star,
    smul_eq_mul, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

-- Even disjoint supports do not make zero a greatest lower bound in the full Hermitian order.
private theorem lower_bound_not_nonpos [Finite n] {P Q : Matrix n n K} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hP : P ≠ 0) (hQ : Q ≠ 0) : ∃ H : Matrix n n K, H ≤ P ∧ H ≤ Q ∧ ¬H ≤ 0 := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨p, hp', hpP⟩ := exists_rowSquare_le hp hP
  obtain ⟨q, hq', hqQ⟩ := exists_rowSquare_le hq hQ
  obtain ⟨x, hpx, hqx⟩ := common_test_vector hp' hq'
  let r := min ‖p ⬝ᵥ x‖ ‖q ⬝ᵥ x‖
  have hr : 0 < r := lt_min (norm_pos_iff.mpr hpx) (norm_pos_iff.mpr hqx)
  let scale (a : K) := (r : K) / a
  have sc {a : K} (ha : a ≠ 0) (h : r ≤ ‖a‖) : ‖scale a‖ ≤ 1 := by
    change ‖(r : K) / a‖ ≤ 1
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hr, div_le_one (norm_pos_iff.mpr ha)]
    exact h
  let u := scale (p ⬝ᵥ x) • p
  let v := scale (q ⬝ᵥ x) • q
  have hu : rowSquare u ≤ P := (rowSquare_shrink _ (sc hpx (min_le_left ..)) _).trans hpP
  have hv : rowSquare v ≤ Q := (rowSquare_shrink _ (sc hqx (min_le_right ..)) _).trans hqQ
  have hux : u ⬝ᵥ x = (r : K) := by simp [u, scale, smul_dotProduct, hpx]
  have hvx : v ⬝ᵥ x = (r : K) := by simp [v, scale, smul_dotProduct, hqx]
  -- The two shrunk rows agree at x. Subtract their squared difference without losing the
  -- positive value at x; the other upper bound follows by completing the square.
  let H := (1 / 2 : ℝ) • rowSquare u - rowSquare (u - v)
  have half (w : n → K) : 0 ≤ (1 / 2 : ℝ) • rowSquare w :=
    ((posSemidef_vecMulVec_star_self w).smul (by norm_num : 0 ≤ (1 / 2 : ℝ))).nonneg
  have hHu : H ≤ rowSquare u := by
    apply sub_nonneg.mp
    have he : rowSquare u - H = (1 / 2 : ℝ) • rowSquare u + rowSquare (u - v) := by
      dsimp only [H]; module
    rw [he]; exact add_nonneg (half u) (rowSquare_nonneg _)
  have hHv : H ≤ rowSquare v := by
    apply sub_nonneg.mp
    have he : rowSquare v - H = (1 / 2 : ℝ) • rowSquare (u - (2 : K) • v) := by
      ext i j
      change star (v i) * v j - ((1 / 2 : ℝ) • (star (u i) * u j) -
        star (u i - v i) * (u j - v j)) =
        (1 / 2 : ℝ) • (star (u i - 2 * v i) * (u j - 2 * v j))
      simp only [star_sub, star_mul, star_ofNat, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_div,
        RCLike.ofReal_one, RCLike.ofReal_ofNat]
      ring
    rw [he]; exact half _
  refine ⟨H, hHu.trans hu, hHv.trans hv, fun hh ↦ ?_⟩
  have hneg : (-H).PosSemidef := by simpa using Matrix.le_iff.mp hh
  have he := hneg.re_dotProduct_nonneg x
  simp only [H, neg_mulVec, dotProduct_neg, map_neg, sub_mulVec, dotProduct_sub, map_sub,
    smul_mulVec, dotProduct_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
    rowSquare_eval, sub_dotProduct, hux, hvx, sub_self, norm_zero,
    RCLike.norm_ofReal, abs_of_pos hr] at he
  nlinarith [sq_pos_of_pos hr]

/-- **Kadison’s antilattice theorem for Hermitian matrices.** Two real symmetric or complex
Hermitian matrices have a greatest lower bound in the Löwner order among all Hermitian matrices
if and only if one is below the other in that order.

Source: N. Stott, *Maximal lower bounds in the Löwner order*, Proc. Amer. Math. Soc.
(early view, 2017), [DOI](https://doi.org/10.1090/proc/13785); read in
[arXiv:1612.05664v1](https://arxiv.org/pdf/1612.05664v1), Theorem 1.1, p. 2 (attributed to
Kadison), and the note on Hermitian forms, p. 3. -/
theorem exists_isGLB_pair_iff_comparable [Finite n] (A B : selfAdjoint (Matrix n n K)) :
    (∃ C, IsGLB {A, B} C) ↔ A ≤ B ∨ B ≤ A := by
  classical
  constructor
  · rintro ⟨C, hC⟩
    have ca : C ≤ A := hC.1 (by simp)
    have cb : C ≤ B := hC.1 (by simp)
    by_contra! hn
    let P : Matrix n n K := A.val - C.val
    let Q : Matrix n n K := B.val - C.val
    have hP : P ≠ 0 := by
      intro h; exact hn.1 ((Subtype.ext (sub_eq_zero.mp h) : A = C) ▸ cb)
    have hQ : Q ≠ 0 := by
      intro h; exact hn.2 ((Subtype.ext (sub_eq_zero.mp h) : B = C) ▸ ca)
    obtain ⟨H, hHP, hHQ, hh⟩ := lower_bound_not_nonpos
      (sub_nonneg.mpr (show C.val ≤ A.val from ca)) (sub_nonneg.mpr (show C.val ≤ B.val from cb))
      hP hQ
    have hHer : H.IsHermitian := by
      have h1 : P.IsHermitian := A.property.sub C.property
      have h2 : (P - H).IsHermitian := (Matrix.le_iff.mp hHP).isHermitian
      simpa only [sub_sub_cancel] using h1.sub h2
    let D : selfAdjoint (Matrix n n K) := ⟨H + C.val, hHer.add C.property⟩
    have da : D ≤ A := le_sub_iff_add_le.mp hHP
    have db : D ≤ B := le_sub_iff_add_le.mp hHQ
    have hd : D ≤ C := hC.2 (by simpa [lowerBounds] using And.intro da db)
    change H + C.val ≤ C.val at hd
    exact hh (add_le_iff_nonpos_left.mp hd)
  · rintro (h | h)
    · exact ⟨A, ⟨by simpa [lowerBounds] using h, fun _ hA ↦ hA (by simp)⟩⟩
    · exact ⟨B, ⟨by simpa [lowerBounds] using h, fun _ hB ↦ hB (by simp)⟩⟩

end Matrix
