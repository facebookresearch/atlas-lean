/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ShiftedDyckHankel
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Path-sum checks for the first shifted Dyck Hankel matrix

Enumerate Mathlib's Dyck words, then walk their step lists. An up-step has weight one;
a down-step has the weight of its **departure** height. No polynomial or Hankel recurrence
is used to compute the moments.
-/

namespace ShiftedDyck.Examples

open DyckStep Matrix

/- All step lists of actual Dyck words of semilength `n`. -/
private def words (n : ℕ) : Finset (List DyckStep) :=
  Finset.univ.image fun p : {p : DyckWord // p.semilength = n} ↦ p.val.toList

private lemma card_words (n : ℕ) : (words n).card = catalan n := by
  rw [words, Finset.card_image_of_injective, Finset.card_univ,
    DyckWord.card_dyckWord_semilength_eq_catalan]
  exact fun _ _ h ↦ Subtype.ext (DyckWord.ext h)

private lemma mem_words {s : List DyckStep} {n : ℕ}
    (hu : s.count U = n) (hb : s.count U = s.count D)
    (hp : ∀ i : Fin (s.length + 1), (s.take i).count D ≤ (s.take i).count U) : s ∈ words n := by
  have hprefix (i : ℕ) : (s.take i).count D ≤ (s.take i).count U := by
    by_cases hi : i ≤ s.length
    · exact hp ⟨i, Nat.lt_succ_of_le hi⟩
    · simpa [List.take_of_length_le (by omega : s.length ≤ i)] using hb.ge
  exact Finset.mem_image.mpr ⟨⟨⟨s, hb, hprefix⟩, hu⟩, Finset.mem_univ _, rfl⟩

private lemma words_one : words 1 = {[U, D]} := by
  apply Finset.eq_of_superset_of_card_ge
  · simpa only [Finset.singleton_subset_iff] using
      (mem_words (s := [U, D]) (n := 1) rfl rfl (by decide))
  · rw [card_words, catalan_one]; decide

private lemma words_two : words 2 = {[U, D, U, D], [U, U, D, D]} := by
  apply Finset.eq_of_superset_of_card_ge
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    constructor <;> exact mem_words rfl rfl (by decide)
  · rw [card_words, catalan_two]; decide

private lemma words_three : words 3 =
    {[U, D, U, D, U, D], [U, D, U, U, D, D], [U, U, D, D, U, D],
     [U, U, D, U, D, D], [U, U, U, D, D, D]} := by
  apply Finset.eq_of_superset_of_card_ge
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨mem_words rfl rfl (by decide), mem_words rfl rfl (by decide),
      mem_words rfl rfl (by decide), mem_words rfl rfl (by decide), mem_words rfl rfl (by decide)⟩
  · rw [card_words, catalan_three]; decide

/- Product of step weights starting at `h`, zero for an illegal descent or nonzero endpoint. -/
private def weight (l : ℕ → ℤ) : ℕ → List DyckStep → ℤ
  | 0, [] => 1
  | _ + 1, [] => 0
  | h, U :: s => weight l (h + 1) s
  | 0, D :: _ => 0
  | h + 1, D :: s => l (h + 1) * weight l h s

/- Weighted Dyck moment, computed directly from the paths. -/
private def moment (l : ℕ → ℤ) (n : ℕ) : ℤ := ∑ s ∈ words n, weight l 0 s

private lemma moment_one (l : ℕ → ℤ) : moment l 1 = l 1 := by
  simp [moment, words_one, weight]

private lemma moment_two (l : ℕ → ℤ) : moment l 2 = l 1 * (l 1 + l 2) := by
  simp [moment, words_two, weight]
  ring

private lemma moment_three (l : ℕ → ℤ) :
    moment l 3 = l 1 * ((l 1 + l 2) ^ 2 + l 2 * l 3) := by
  simp [moment, words_three, weight]
  ring

/- The shift is in the subscript of the moment, not in the height weights. -/
private def shiftedHankel (l : ℕ → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ moment l (i.val + j.val + 1)

private lemma shiftedHankel_entries (l : ℕ → ℤ) :
    shiftedHankel l = !![moment l 1, moment l 2; moment l 2, moment l 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/- A return to ground from positive height must use a down-step from height one. -/
private lemma weight_succ_eq_zero (l : ℕ → ℤ) (hl : l 1 = 0) (s : List DyckStep) (h : ℕ) :
    weight l (h + 1) s = 0 := by
  induction s generalizing h with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | U => exact ih (h + 1)
    | D => cases h <;> simp [weight, hl, ih]

private lemma moment_succ_eq_zero (l : ℕ → ℤ) (hl : l 1 = 0) (n : ℕ) : moment l (n + 1) = 0 := by
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hs
  cases h : p.toList with
  | nil => simp [DyckWord.semilength, h] at hp
  | cons a s => cases a <;> simp [weight, weight_succ_eq_zero l hl]

example (l : ℕ → ℤ) (hl : l 1 = 0) : shiftedHankel l = 0 := by
  ext i j
  exact moment_succ_eq_zero l hl (i.val + j.val)

/- Direct elimination on the path sums, before specializing the three heights. -/
private lemma shiftedHankel_congruence (l : ℕ → ℤ) :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -(l 1 + l 2), 1]
    A * shiftedHankel l * A.transpose = !![l 1, 0; 0, l 1 * l 2 * l 3] := by
  dsimp only
  rw [shiftedHankel_entries, moment_one, moment_two, moment_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/- The three specified weights alone determine the matrix: in particular `l 0` is arbitrary. -/
private lemma shiftedHankel_two_three_five (l : ℕ → ℤ)
    (h₁ : l 1 = 2) (h₂ : l 2 = 3) (h₃ : l 3 = 5) :
    shiftedHankel l = !![2, 10; 10, 80] := by
  rw [shiftedHankel_entries, moment_one, moment_two, moment_three, h₁, h₂, h₃]
  rfl

/- Eliminate the off-diagonal entry with the monic row `(-5, 1)`. -/
private def Q : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -5, 1]

example (l : ℕ → ℤ) (h₁ : l 1 = 2) (h₂ : l 2 = 3) (h₃ : l 3 = 5) :
    Q * shiftedHankel l * Q.transpose = !![2, 0; 0, 30] := by
  rw [shiftedHankel_two_three_five l h₁ h₂ h₃]
  decide

example (l : ℕ → ℤ) (h₁ : l 1 = 2) (h₂ : l 2 = 3) (h₃ : l 3 = 5) :
    (shiftedHankel l).det = 60 := by
  rw [shiftedHankel_two_three_five l h₁ h₂ h₃, Matrix.det_fin_two]
  rfl

/- Flipping only the weight at height three changes the far pivot's sign. -/
example (l : ℕ → ℤ) (h₁ : l 1 = 2) (h₂ : l 2 = 3) (h₃ : l 3 = -5) :
    Q * shiftedHankel l * Q.transpose = !![2, 0; 0, -30] := by
  have h := shiftedHankel_congruence l
  rw [h₁, h₂, h₃] at h
  exact h

-- Link the binary-word sum in the theorem to the independent Dyck-word enumeration above.
private def weights : ℕ → ℤ
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | _ => 0

set_option maxRecDepth 8192 in
private lemma public_small :
    Matrix.hankelFin 2 (fun r ↦ ShiftedDyck.moment weights (r + 1)) =
      !![(2 : ℤ), 10; 10, 80] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

example : Matrix.hankelFin 2 (fun r ↦ ShiftedDyck.moment weights (r + 1)) = shiftedHankel weights :=
  public_small.trans (shiftedHankel_two_three_five weights rfl rfl rfl).symm

-- The explicit polynomial coefficient matrix at these weights is the eliminator used above.
example : (Matrix.of fun i j : Fin 2 ↦ (oddPolynomial weights i.val).coeff j.val) = Q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oddPolynomial, weights, Q, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_C, Polynomial.coeff_one]

-- The universal coefficient ring has one independent variable for each positive departure height.
private abbrev Universal := MvPolynomial ℕ ℤ
private noncomputable def formalWeight : ℕ → Universal
  | 0 => 0
  | h + 1 => MvPolynomial.X h

example (n : ℕ) :
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) Universal :=
      Matrix.of fun i j ↦ (oddPolynomial formalWeight i.val).coeff j.val
    B.IsLowerTriangular ∧ (∀ i, B i i = 1) ∧ B.det = 1 ∧
        B * hankelFin (n + 1) (fun r ↦ ShiftedDyck.moment formalWeight (r + 1)) * Bᵀ =
          diagonal (fun i ↦ ∏ h ∈ Finset.range (2 * i.val + 1), MvPolynomial.X h) :=
  ShiftedDyck.shifted_hankel_congruence formalWeight n

end ShiftedDyck.Examples
