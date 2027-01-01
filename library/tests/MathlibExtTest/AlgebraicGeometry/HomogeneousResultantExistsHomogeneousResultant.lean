/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HomogeneousResultantExistsHomogeneousResultant

/-!
# Tests for homogeneous resultant existence
-/

open MathlibExt.AlgebraicGeometry.HomogeneousResultant
open WantedExt.AlgebraicGeometry.HomogeneousResultantWanted
open MvPolynomial

private abbrev quadratic {m : ℕ} : Fin m → ℕ := fun _ ↦ 2

private theorem quadratic_pos {m : ℕ} (i : Fin m) : 0 < quadratic i := two_pos

private theorem square_homogeneous {k : Type} [CommRing k] (i : Fin 2) :
    ((X i : MvPolynomial (Fin 2) k) ^ 2).IsWeightedHomogeneous (fun _ ↦ (1 : ℕ)) 2 := by
  simpa using (isWeightedHomogeneous_X (R := k) (fun _ ↦ (1 : ℕ)) i).pow 2

-- The resultant of two binary quadrics is irreducible, normalized, and of degree two in the
-- coefficients of each form.
example : ∃ P : UniversalResultant.{0} 1 quadratic,
    Irreducible P.polynomial ∧
    P.polynomial.IsWeightedHomogeneous
      (fun a : CoefficientIndex 1 quadratic ↦ if a.1 = 0 then (1 : ℕ) else 0) 2 ∧
    P.polynomial.IsWeightedHomogeneous
      (fun a : CoefficientIndex 1 quadratic ↦ if a.1 = 1 then (1 : ℕ) else 0) 2 ∧
    eval (coefficients (d := quadratic) (fun i ↦ (X i : MvPolynomial (Fin 2) ℤ) ^ 2))
      P.polynomial = 1 := by
  obtain ⟨P⟩ := exists_homogeneousResultant 1 quadratic (fun _ ↦ quadratic_pos)
  refine ⟨P, P.irreducible, ?_, ?_, P.normalization⟩
  · have hs : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    simpa [hs] using P.blockDegree 0
  · have hs : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    simpa [hs] using P.blockDegree 1

-- The quadrics `x₀²` and `x₀ x₁` share the root `(0, 1)`, while `x₀²` and `x₁²` share none.
example (k : Type) [Field k] [IsAlgClosed k] :
    ∃ P : UniversalResultant.{0} 1 quadratic,
      eval₂ (Int.castRingHom k) (coefficients (d := quadratic)
        ![(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1]) P.polynomial = 0 ∧
      eval₂ (Int.castRingHom k)
        (coefficients (d := quadratic) (fun i ↦ (X i : MvPolynomial (Fin 2) k) ^ 2))
          P.polynomial ≠ 0 := by
  obtain ⟨P⟩ := exists_homogeneousResultant 1 quadratic (fun _ ↦ quadratic_pos)
  have hmixed : ∀ i, (![(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1] i).IsWeightedHomogeneous
      (fun _ ↦ (1 : ℕ)) (quadratic i) := by
    intro i
    fin_cases i
    · exact square_homogeneous 0
    · exact (isWeightedHomogeneous_X k (fun _ ↦ (1 : ℕ)) 0).mul
        (isWeightedHomogeneous_X k (fun _ ↦ (1 : ℕ)) 1)
  refine ⟨P, (P.vanishingCriterion k _ hmixed).2 ?_, ?_⟩
  · refine ⟨![0, 1], fun h ↦ ?_, fun i ↦ ?_⟩
    · simpa using congrFun h 1
    · fin_cases i <;> simp
  · intro h
    obtain ⟨x, hx, hz⟩ := (P.vanishingCriterion k _ square_homogeneous).1 h
    apply hx
    funext i
    simpa using hz i

-- One linear form in one variable: its resultant is the single coefficient.
example (k : Type) [Field k] [IsAlgClosed k] :
    ∃ P : UniversalResultant.{0} 0 (fun _ ↦ 1),
      eval₂ (Int.castRingHom k)
        (coefficients (d := fun _ ↦ 1) (fun _ ↦ (0 : MvPolynomial (Fin 1) k))) P.polynomial = 0 ∧
      eval₂ (Int.castRingHom k)
        (coefficients (d := fun _ ↦ 1) (fun i ↦ (X i : MvPolynomial (Fin 1) k)))
          P.polynomial ≠ 0 := by
  obtain ⟨P⟩ := exists_homogeneousResultant 0 (fun _ ↦ 1) (fun _ _ ↦ one_pos)
  refine ⟨P, (P.vanishingCriterion k _ (fun _ ↦ isWeightedHomogeneous_zero _ _ _)).2
    ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), by simp⟩, ?_⟩
  intro h
  obtain ⟨x, hx, hz⟩ := (P.vanishingCriterion k _
    (fun i ↦ isWeightedHomogeneous_X k (fun _ ↦ (1 : ℕ)) i)).1 h
  apply hx
  funext i
  simpa using hz i
