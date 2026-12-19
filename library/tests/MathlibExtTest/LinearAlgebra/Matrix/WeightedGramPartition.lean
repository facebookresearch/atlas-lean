/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.WeightedGramPartition
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Weighted Gram partitions with unequal laws and empty label fibres -/

open Matrix Polynomial MathlibExt.Analysis.CStarAlgebra.KadisonSinger

namespace GramPartitionTest

private abbrev Two := Fin 2

-- The j-th column is the vector at vertex j for this label.
private def F : Two → Matrix Two Two ℂ := ![!![1, 1; 0, 1], !![1, 0; 1, 1]]

-- The two vertices have different, nonuniform laws on the same two labels.
private noncomputable def p : Two → Two → ℝ := ![![1 / 3, 2 / 3], ![3 / 4, 1 / 4]]

private noncomputable def fibre (A : Matrix Two Two ℂ) (c : Two → Two) (a : Two) :=
  (A.submatrix (Subtype.val : {j // c j = a} → _) Subtype.val).charpoly

private lemma fibre_all (A : Matrix Two Two ℂ) (c : Two → Two) (a : Two)
    (h : ∀ j, c j = a) : fibre A c a = A.charpoly :=
  Matrix.charpoly_reindex (Equiv.subtypeUnivEquiv h).symm A

private lemma fibre_empty (A : Matrix Two Two ℂ) (c : Two → Two) (a : Two)
    (h : ∀ j, c j ≠ a) : fibre A c a = 1 := by
  let : IsEmpty {j // c j = a} := ⟨fun j => h j j.property⟩
  exact Matrix.charpoly_isEmpty

private lemma fibre_single (A : Matrix Two Two ℂ) (c : Two → Two) (a i : Two)
    (h : ∀ j, c j = a ↔ j = i) : fibre A c a = X - C (A i i) := by
  let : Unique {j // c j = a} :=
    ⟨⟨⟨i, (h i).2 rfl⟩⟩, fun j => Subtype.ext ((h j).1 j.property)⟩
  simpa [fibre, Matrix.charpoly, Matrix.det_unique] using
    congrArg (fun j => A j j) ((h _).1 (default : {j // c j = a}).property)

private lemma sum_assignments (g : (Two → Two) → ℂ[X]) :
    ∑ c, g c = (g ![0, 0] + g ![0, 1]) + (g ![1, 0] + g ![1, 1]) := by
  rw [← (finTwoArrowEquiv Two).symm.sum_comp g, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rfl

-- Directly expand the four fibre products, independently of the mixed-polynomial theorem.
private lemma weighted_gram_rhs :
    X ^ (2 * 2 - 2) * ∑ c : Two → Two, (∏ j, (p j (c j) : ℂ)) • ∏ a,
      (((F a)ᴴ * F a).submatrix (Subtype.val : {j // c j = a} → _) Subtype.val).charpoly =
    X ^ 2 * (X ^ 2 - C (41 / 12 : ℂ) * X + C (5 / 2 : ℂ)) := by
  change X ^ 2 * ∑ c : Two → Two, (∏ j, (p j (c j) : ℂ)) •
    ∏ a, fibre ((F a)ᴴ * F a) c a = _
  rw [sum_assignments]
  simp only [Fin.prod_univ_two]
  rw [fibre_all _ ![0, 0] 0 (by decide), fibre_empty _ ![0, 0] 1 (by decide),
    fibre_single _ ![0, 1] 0 0 (by decide), fibre_single _ ![0, 1] 1 1 (by decide),
    fibre_single _ ![1, 0] 0 1 (by decide), fibre_single _ ![1, 0] 1 0 (by decide),
    fibre_empty _ ![1, 1] 0 (by decide), fibre_all _ ![1, 1] 1 (by decide)]
  apply congrArg (X ^ 2 * ·)
  apply Polynomial.funext
  intro z
  norm_num [Matrix.charpoly_fin_two, Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, F, p, Polynomial.smul_eq_C_mul]
  ring

-- The 4-dimensional mixed characteristic polynomial has exactly two dimension-padding roots.
-- The unpadded quadratic has constant term 5/2; at one the full polynomial evaluates to 1/12.
private noncomputable def covariance (j : Two) : Matrix (Two × Two) (Two × Two) ℂ :=
  let u (a : Two) (b : Two × Two) := if b.1 = a then F a b.2 j else 0
  ∑ a, (p j a : ℂ) • vecMulVec (u a) (star (u a))

example : mixedCharacteristicPolynomial covariance =
    X ^ 2 * (X ^ 2 - C (41 / 12 : ℂ) * X + C (5 / 2 : ℂ)) ∧
    (mixedCharacteristicPolynomial covariance).eval 1 = 1 / 12 := by
  have hp (j : Two) : ∑ a, p j a = 1 := by fin_cases j <;> norm_num [p, Fin.sum_univ_two]
  have h := mixedCharacteristicPolynomial_weighted_gram_partition (by decide : 2 ≤ 2 * 2) F p hp
  change mixedCharacteristicPolynomial covariance = _ at h
  have he := h.trans weighted_gram_rhs
  exact ⟨he, by rw [he]; norm_num⟩

private lemma weighted_point_mass {m q : ℕ} (c : Fin m → Fin q)
    (B : Fin q → Matrix (Fin m) (Fin m) ℂ) :
    weightedPartitionCharpoly (fun j a => if a = c j then (1 : ℂ) else 0) B =
      ∏ a, ((B a).submatrix (Subtype.val : {j // c j = a} → _) Subtype.val).charpoly := by
  classical
  unfold weightedPartitionCharpoly
  rw [Finset.sum_eq_single c]
  · simp
  · intro e _ hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hz : (∏ i, if e i = c i then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    simp [hz]
  · simp

-- Three columns land in a two-dimensional block; the other block is empty. Only the total
-- ambient dimension matters for the padding. The three-column Gram itself can be singular.
example (F : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ) :
    let u (j : Fin 3) (b : Fin 2 × Fin 2) := if b.1 = 0 then F 0 b.2 j else 0
    mixedCharacteristicPolynomial (fun j => vecMulVec (u j) (star (u j))) =
      X * ((F 0)ᴴ * F 0).charpoly := by
  intro u
  let c : Fin 3 → Fin 2 := fun _ => 0
  let p (_j : Fin 3) (a : Fin 2) : ℝ := if a = 0 then 1 else 0
  have hp (j : Fin 3) : ∑ a, p j a = 1 := by simp [p]
  have h := mixedCharacteristicPolynomial_weighted_gram_partition (by decide : 3 ≤ 2 * 2) F p hp
  dsimp only at h
  have hprob : (fun i a => (p i a : ℂ)) = (fun j a => if a = c j then (1 : ℂ) else 0) := by
    funext j a; fin_cases a <;> simp [p, c]
  rw [hprob, weighted_point_mass] at h
  have hf : (∏ a, (((F a)ᴴ * F a).submatrix
      (Subtype.val : {j // c j = a} → _) Subtype.val).charpoly) = ((F 0)ᴴ * F 0).charpoly := by
    rw [Fin.prod_univ_two]
    let e : {j // c j = 0} ≃ Fin 3 := Equiv.subtypeUnivEquiv fun _ => rfl
    have : IsEmpty {j // c j = 1} := ⟨fun j => Fin.zero_ne_one j.property⟩
    rw [charpoly_isEmpty (n := {j // c j = 1}), mul_one]
    change (Matrix.reindex e.symm e.symm ((F 0)ᴴ * F 0)).charpoly = ((F 0)ᴴ * F 0).charpoly
    exact charpoly_reindex e.symm ((F 0)ᴴ * F 0)
  rw [hf] at h
  simpa [p, u, Fin.sum_univ_two] using h

end GramPartitionTest
