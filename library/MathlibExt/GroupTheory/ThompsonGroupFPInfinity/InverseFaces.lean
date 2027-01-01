/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.HalfLine
public import Mathlib.Order.Fin.Basic

/-!
# Cubes based at negative splits

The zero face removes a leaf and raises later leaf labels. The one face
removes the leaf without changing other labels and multiplies the base vertex
on the right by the inverse split at the leaf label plus its position.
-/

@[expose] public section

namespace ThompsonCubical

open ThompsonPL

/-- The labels of the splits making up an `n`-cube. -/
abbrev Label (n : ℕ) := Fin n ↪o ℕ

/-- Delete the `k`-th label; a zero face also shifts all higher labels by one. -/
def faceLabel {n : ℕ} (σ : Label (n + 1)) (k : Fin (n + 1)) (side : Bool) : Label n :=
  OrderEmbedding.ofStrictMono
    (fun r ↦ σ (k.succAbove r) + if side = false ∧ k.val ≤ r.val then 1 else 0) (by
      intro r s hrs
      have h := σ.strictMono (Fin.strictMono_succAbove k hrs)
      have hrs' : r.val < s.val := hrs
      dsimp only
      cases side <;> simp only [Bool.true_eq_false, true_and, false_and, ite_false, add_zero] <;>
      (try split_ifs) <;> omega)

/-- Right translation of the base vertex when taking a face. -/
def faceCoeff {n : ℕ} (σ : Label (n + 1)) (k : Fin (n + 1)) (side : Bool) : splitGroup :=
  if side then (splitGen (σ k + k.val))⁻¹ else 1

/-- A translated cube consists of its vertex and its increasing labels. -/
abbrev TranslatedCube (n : ℕ) := splitGroup × Label n

/-- One flipped face of a translated cube. -/
def face {n : ℕ} (k : Fin (n + 1)) (side : Bool) (c : TranslatedCube (n + 1)) :
    TranslatedCube n := (c.1 * faceCoeff c.2 k side, faceLabel c.2 k side)

private theorem skip_val {n : ℕ} (k : Fin (n + 1)) (r : Fin n) :
    (k.succAbove r).val = if r.val < k.val then r.val else r.val + 1 := by
  by_cases h : r.val < k.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (show r.castSucc < k from h), ite_eq_left h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (show k ≤ r.castSucc from Nat.le_of_not_gt h),
      ite_eq_right h]
    rfl

private theorem skip_pair {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) (r : Fin n) :
    j.succ.succAbove (i.succAbove r) = i.castSucc.succAbove (j.succAbove r) := by
  simpa only [Fin.succAbove_castSucc_of_le i j h, Fin.predAbove_castSucc_of_le j i h] using
    Fin.succAbove_succAbove_succAbove_predAbove i.castSucc j r

/-- Two face deletions give the same labels in either admissible order, for all four side pairs. -/
theorem faceLabel_interchange {n : ℕ} (σ : Label (n + 2)) {i j : Fin (n + 1)} (h : i ≤ j)
    (a b : Bool) : faceLabel (faceLabel σ j.succ b) i a =
      faceLabel (faceLabel σ i.castSucc a) j b := by
  ext r
  change σ (j.succ.succAbove (i.succAbove r)) + _ + _ =
    σ (i.castSucc.succAbove (j.succAbove r)) + _ + _
  rw [skip_pair h]
  simp only [skip_val, Fin.val_succ, Fin.val_castSucc]
  have hij : i.val ≤ j.val := h
  cases a <;> cases b <;>
    simp only [Bool.true_eq_false, true_and, false_and, ite_false, add_zero] <;>
    split_ifs <;> omega

private theorem coeff_interchange {n : ℕ} (σ : Label (n + 2)) {i j : Fin (n + 1)} (h : i ≤ j)
    (a b : Bool) : faceCoeff σ j.succ b * faceCoeff (faceLabel σ j.succ b) i a =
      faceCoeff σ i.castSucc a * faceCoeff (faceLabel σ i.castSucc a) j b := by
  have hij : i.val ≤ j.val := h
  have hlt : i.castSucc < j.succ := show i.val < j.val + 1 by omega
  have hσ := σ.strictMono hlt
  have low (s : Bool) : faceLabel σ j.succ s i = σ i.castSucc := by
    change σ (j.succ.succAbove i) + _ = _
    rw [Fin.succAbove_succ_of_le _ _ h]
    simp [show ¬j.val + 1 ≤ i.val by omega]
  have high (s : Bool) : faceLabel σ i.castSucc s j = σ j.succ + (if s then 0 else 1) := by
    change σ (i.castSucc.succAbove j) + _ = _
    rw [Fin.succAbove_castSucc_of_le _ _ h]
    cases s <;> simp [hij]
  cases a <;> cases b <;> simp only [faceCoeff, Bool.false_eq_true, ite_false, ite_true,
    low, high, one_mul, mul_one, Fin.val_castSucc, Fin.val_succ, add_zero]
  · congr 2
    omega
  · have hslide := splitGen_slide (i := σ i.castSucc + i.val) (j := σ j.succ + j.val) (by omega)
    rw [show σ j.succ + (j.val + 1) = σ j.succ + j.val + 1 by omega]
    simpa only [mul_inv_rev] using congrArg Inv.inv hslide.symm

/-- All four cubical identities, including the identity on group coefficients for two one faces. -/
theorem face_interchange {n : ℕ} (c : TranslatedCube (n + 2)) {i j : Fin (n + 1)} (h : i ≤ j)
    (a b : Bool) : face i a (face j.succ b c) = face j b (face i.castSucc a c) := by
  apply Prod.ext
  · simpa only [face, mul_assoc] using congrArg (c.1 * ·) (coeff_interchange c.2 h a b)
  · exact faceLabel_interchange c.2 h a b

end ThompsonCubical
