/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.IntervalTotalNonnegativity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The two globally alternating vertices do not suffice

Remark 1.8 of Choudhury–Kannan–Khare gives a three-by-four box. Its two global checkerboards
have only nonnegative minors, yet the minor on columns 0, 1, 3 of another matrix in the box
is negative. Columns are numbered starting at zero here.
-/

namespace Matrix.IntervalTN.Examples
private abbrev Row := Fin 3
private abbrev Col := Fin 4
private abbrev ZM := Matrix Row Col ℤ
private abbrev RM := Matrix Row Col ℝ
private def A : ZM := !![3, 1, 0, 1; 2, 2, 0, 2; 1, 1, 0, 1]
private def B : ZM := !![4, 2, 0, 2; 3, 2, 0, 2; 1, 1, 0, 1]
private def W : ZM := !![3, 2, 0, 1; 3, 2, 0, 2; 1, 1, 0, 1]
private def liftM (D : ZM) : RM := fun i j ↦ (D i j : ℝ)
private def alt {n : ℕ} (i : Fin n) := i.val % 2 == 0
private def endpoint (s : Row → Bool) (t : Col → Bool) : RM := fun i j ↦
  if s i = t j then min (liftM A i j) (liftM B i j) else max (liftM A i j) (liftM B i j)
private def global (b : Bool) : ZM := fun i j ↦ if alt i = (alt j ^^ b) then A i j else B i j
private def nonneg3 (D : RM) := ∀ r ≤ 3, ∀ (I : Fin r ↪o Row) (J : Fin r ↪o Col),
  0 ≤ (D.submatrix I J).det
private lemma ordered (i : Row) (j : Col) : A i j ≤ B i j := by
  fin_cases i <;> fin_cases j <;> decide
private lemma global_eq (b : Bool) : endpoint alt (fun j ↦ alt j ^^ b) = liftM (global b) := by
  ext i j
  have h : ((A i j : ℤ) : ℝ) ≤ (B i j : ℤ) := by exact_mod_cast ordered i j
  simp only [endpoint, global, min_eq_left h, max_eq_right h, liftM]; split <;> rfl

private def d2 (D : ZM) (i j : Row) (a b : Col) := D i a * D j b - D i b * D j a
private def d3 (D : ZM) (i j k : Row) (a b c : Col) :=
  D i a * D j b * D k c - D i a * D j c * D k b - D i b * D j a * D k c +
  D i b * D j c * D k a + D i c * D j a * D k b - D i c * D j b * D k a
private lemma global_TN (b : Bool) : nonneg3 (endpoint alt (fun j ↦ alt j ^^ b)) := by
  rw [global_eq]; intro r hr I J
  interval_cases r
  · rw [det_isEmpty]; norm_num
  · rw [det_unique]; change 0 ≤ ((global b _ _ : ℤ) : ℝ)
    exact_mod_cast (show ∀ (d : Bool) (i : Row) (j : Col), 0 ≤ global d i j by
      intro d i j; cases d <;> fin_cases i <;> fin_cases j <;> decide) b (I default) (J default)
  · have h := (by decide +kernel : ∀ (b : Bool) (i j : Fin 3) (a c : Fin 4),
        i < j → a < c → 0 ≤ d2 (global b) i j a c)
      b _ _ _ _ (I.strictMono (by decide : (0 : Fin 2) < 1))
      (J.strictMono (by decide : (0 : Fin 2) < 1))
    simp only [det_fin_two, submatrix_apply, liftM]
    unfold d2 at h
    exact_mod_cast h
  · have h := (by decide +kernel : ∀ (b : Bool) (i j k : Fin 3) (a c d : Fin 4),
        i < j → j < k → a < c → c < d →
        0 ≤ d3 (global b) i j k a c d) b _ _ _ _ _ _
      (I.strictMono (by decide : (0 : Fin 3) < 1)) (I.strictMono (by decide : (1 : Fin 3) < 2))
      (J.strictMono (by decide : (0 : Fin 3) < 1))
      (J.strictMono (by decide : (1 : Fin 3) < 2))
    simp only [det_fin_three, submatrix_apply, liftM]
    unfold d3 at h
    exact_mod_cast h

private lemma witness_box (i : Row) (j : Col) :
    min (liftM A i j) (liftM B i j) ≤ liftM W i j ∧
    liftM W i j ≤ max (liftM A i j) (liftM B i j) := by
  dsimp only [liftM]
  have h : min (A i j) (B i j) ≤ W i j ∧ W i j ≤ max (A i j) (B i j) := by
    fin_cases i <;> fin_cases j <;> decide
  exact_mod_cast h
private lemma witness_minor : ((liftM W).submatrix ((OrderIso.refl Row).toOrderEmbedding)
    (Fin.succAboveOrderEmb (2 : Col))).det = -1 := by
  norm_num [det_fin_three, submatrix_apply, liftM, W, Fin.succAbove, Fin.succAboveOrderEmb]
private lemma not_all : ¬∀ s t, nonneg3 (endpoint s t) := by
  intro h
  have hW := (interval_iff_sign_vertices 3 (liftM A) (liftM B)).2 h (liftM W) witness_box
  have neg := hW 3 le_rfl ((OrderIso.refl Row).toOrderEmbedding) (Fin.succAboveOrderEmb (2 : Col))
  rw [witness_minor] at neg; norm_num at neg

example : (∀ b, nonneg3 (endpoint alt (fun j ↦ alt j ^^ b))) ∧ ¬∀ s t, nonneg3 (endpoint s t) :=
  ⟨global_TN, not_all⟩

-- Here the two endpoint matrices are not entrywise comparable, but the whole box is TN₂.
private abbrev F := Fin 2
private def P : Matrix F F ℝ := !![3, 1; 2, 3]
private def Q : Matrix F F ℝ := !![2, 2; 1, 4]
private def H (s t : F → Bool) : Matrix F F ℝ := fun i j ↦
  if s i = t j then min (P i j) (Q i j) else max (P i j) (Q i j)
private lemma small_pos (s t : F → Bool) (i j : F) : 0 ≤ H s t i j := by
  fin_cases i <;> fin_cases j <;> unfold H <;> split <;> norm_num [P, Q]
private lemma small_det (s t : F → Bool) : 0 ≤ (H s t).det := by
  rw [det_fin_two]; unfold H
  split_ifs <;> norm_num [P, Q]
example (C : Matrix F F ℝ)
    (hb : ∀ i j, min (P i j) (Q i j) ≤ C i j ∧ C i j ≤ max (P i j) (Q i j)) :
    0 ≤ C.det := by
  have all := (interval_iff_sign_vertices 2 P Q).2 (by
    intro s t r hr I J
    change 0 ≤ ((H s t).submatrix I J).det
    interval_cases r
    · rw [det_isEmpty]; norm_num
    · rw [det_unique]; exact small_pos s t _ _
    · have id2 (K : F ↪o F) : ⇑K = id := by
        have h := K.strictMono (by decide : (0 : F) < 1)
        have a := (K 0).isLt; have b := (K 1).isLt
        change (K 0).val < (K 1).val at h
        funext i; fin_cases i <;> apply Fin.ext
        · change (K 0).val = 0; omega
        · change (K 1).val = 1; omega
      rw [id2 I, id2 J]; exact small_det s t)
  exact all C hb 2 le_rfl (OrderIso.refl F).toOrderEmbedding (OrderIso.refl F).toOrderEmbedding

end Matrix.IntervalTN.Examples
