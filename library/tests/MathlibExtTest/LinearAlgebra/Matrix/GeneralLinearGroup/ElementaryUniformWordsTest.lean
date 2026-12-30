/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementaryUniformWords
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

/-!
# Ordered elementary words over an infinite product

The residue classes of the natural number coordinate use different multiplication orders,
including the empty word. The diagonal entries detect their different cross terms.
-/

public section

namespace Matrix.GeneralLinearGroup.ElementaryUniformWordsTest

private def upper : OffDiagonalPair (Fin 2) := ⟨(0, 1), by decide⟩
private def lower : OffDiagonalPair (Fin 2) := ⟨(1, 0), by decide⟩

private def residueCoeff (r : ℕ) (a : ℤ) (i : ℕ) : ℤ := if i % 3 = r then a else 0

/-- The residue-dependent matrix, as a product of four actual transvections. -/
def g : GL (Fin 2) (ℕ → ℤ) :=
  elementaryWord [(upper, residueCoeff 0 1), (lower, residueCoeff 1 1),
    (lower, residueCoeff 0 1), (upper, residueCoeff 1 (-1))]

private theorem eval_zero (i : ℕ) (hi : i % 3 = 0) :
    mapRingHom (Pi.evalRingHom (fun _ : ℕ ↦ ℤ) i) g =
      elementaryWord [(upper, (1 : ℤ)), (lower, 1)] := by
  simp [g, elementaryWord, residueCoeff, hi]

private theorem eval_one (i : ℕ) (hi : i % 3 = 1) :
    mapRingHom (Pi.evalRingHom (fun _ : ℕ ↦ ℤ) i) g =
      elementaryWord [(lower, (1 : ℤ)), (upper, -1)] := by
  simp [g, elementaryWord, residueCoeff, hi]

private theorem eval_two (i : ℕ) (hi : i % 3 = 2) :
    mapRingHom (Pi.evalRingHom (fun _ : ℕ ↦ ℤ) i) g = 1 := by
  simp [g, elementaryWord, residueCoeff, hi]

/-- A common bound of two suffices, even though the two nontrivial classes use opposite orders. -/
theorem residue_matrix_mem : g ∈ elementarySubgroup (Fin 2) (ℕ → ℤ) := by
  apply (mem_elementarySubgroup_pi_iff_exists_length_le g).2
  refine ⟨2, fun i ↦ ?_⟩
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hi with h | h | h
  · exact ⟨[(upper, 1), (lower, 1)], by decide, (eval_zero i h).symm⟩
  · exact ⟨[(lower, 1), (upper, -1)], by decide, (eval_one i h).symm⟩
  · exact ⟨[], by decide, (eval_two i h).symm⟩

/-- The two ordered products have diagonal entries `(2, 1)` and `(1, 0)`, respectively. -/
theorem residue_matrix_diagonals (i : ℕ) :
    let M : Matrix (Fin 2) (Fin 2) ℤ := (mapRingHom (Pi.evalRingHom (fun _ : ℕ ↦ ℤ) i) g).val
    (M 0 0, M 1 1) = if i % 3 = 0 then (2, 1) else if i % 3 = 1 then (1, 0) else (1, 1) := by
  dsimp only
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hi with h | h | h
  · rw [eval_zero i h]
    norm_num [h, elementaryWord, upper, lower, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.single_apply]
  · rw [eval_one i h]
    norm_num [h, elementaryWord, upper, lower, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.single_apply]
  · rw [eval_two i h]
    norm_num [h, Matrix.one_apply]

/-- Empty coefficient families need no coordinate data. -/
theorem empty_family (x : GL (Fin 2) (Empty → ℤ)) :
    x ∈ elementarySubgroup (Fin 2) (Empty → ℤ) :=
  (mem_elementarySubgroup_pi_iff_exists_length_le x).2 ⟨0, fun i ↦ i.elim⟩

/-- In rank one there are no transvections: the criterion reduces to the identity. -/
theorem rank_one (x : GL (Fin 1) (ℕ → ℤ)) :
    x ∈ elementarySubgroup (Fin 1) (ℕ → ℤ) ↔ x = 1 := by
  constructor
  · intro hx
    obtain ⟨_, hw⟩ := (mem_elementarySubgroup_pi_iff_exists_length_le x).1 hx
    apply Units.ext
    apply Matrix.ext
    intro a b
    funext i
    obtain ⟨w, _, he⟩ := hw i
    cases w with
    | nil =>
      have hentry := (congrArg (fun y : GL (Fin 1) ℤ ↦ (y : Matrix (Fin 1) (Fin 1) ℤ) a b)
        he).symm
      change (x : Matrix (Fin 1) (Fin 1) (ℕ → ℤ)) a b i =
        (1 : Matrix (Fin 1) (Fin 1) (ℕ → ℤ)) a b i
      have hab : a = b := Subsingleton.elim _ _
      subst b
      simpa [coe_mapRingHom, Matrix.one_apply, elementaryWord, Pi.evalRingHom,
        Pi.evalMonoidHom] using hentry
    | cons p _ => exact (p.1.property (Subsingleton.elim _ _)).elim
  · rintro rfl
    exact one_mem _

/-- A rank-zero invertible matrix is elementary, witnessed by all empty words. -/
theorem rank_zero (x : GL (Fin 0) (ℕ → ℤ)) : x ∈ elementarySubgroup (Fin 0) (ℕ → ℤ) :=
  (mem_elementarySubgroup_pi_iff_exists_length_le x).2
    ⟨0, fun _ ↦ ⟨[], by decide, Units.ext (Matrix.ext fun a _ ↦ Fin.elim0 a)⟩⟩

end Matrix.GeneralLinearGroup.ElementaryUniformWordsTest
