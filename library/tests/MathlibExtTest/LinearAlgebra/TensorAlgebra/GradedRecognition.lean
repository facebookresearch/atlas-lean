/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorAlgebra.GradedRecognition
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div

/-! # Recognizing a generator in degree three, and reading ordered final letters -/

open TensorAlgebra.Recognition TensorProduct DirectSum Function
open scoped TensorProduct
noncomputable section
namespace TensorRecognitionTest

private abbrev A := MvPolynomial Unit ℚ
private abbrev wt (_ : Unit) : ℕ := 3
private abbrev grade := MvPolynomial.weightedHomogeneousSubmodule ℚ wt
private instance instGradedTest : GradedAlgebra grade := MvPolynomial.weightedGradedAlgebra ℚ wt
private def vectorGrade (n : ℕ) : Submodule ℚ ℚ := if n = 3 then ⊤ else ⊥
private def inThree : ℚ →ₗ[ℚ] vectorGrade 3 :=
  LinearMap.id.codRestrict _ fun _ ↦ by simp [vectorGrade]
private instance instTestDecomposition : Decomposition vectorGrade :=
  Decomposition.ofLinearMap _ ((lof ℚ ℕ (vectorGrade ·) 3).comp inThree) (by
    apply LinearMap.ext; intro x; change coeLinearMap vectorGrade (lof ℚ ℕ _ 3 (inThree x)) = x
    rw [coeLinearMap_lof]; rfl) (by
    apply DirectSum.linearMap_ext; intro n
    by_cases h : n = 3
    · subst n; apply LinearMap.ext; intro x
      change lof ℚ ℕ (fun k ↦ ↥(vectorGrade k)) 3
        (inThree (coeLinearMap vectorGrade (lof ℚ ℕ _ 3 x))) = _
      rw [coeLinearMap_lof]; rfl
    · apply LinearMap.ext; intro x
      have ex : x = 0 := Subtype.ext
        ((Submodule.mem_bot ℚ).mp (by simpa [vectorGrade, h] using x.property))
      rw [ex]; simp)

private abbrev var := (MvPolynomial.X () : A)
private def gen : ℚ →ₗ[ℚ] A := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight var
private theorem p0 (p : A) : GradedAlgebra.proj grade 0 p = MvPolynomial.C (p.coeff 0) := by
  change ((MvPolynomial.weightedDecomposition ℚ wt).decompose' p 0 : A) = _
  rw [MvPolynomial.weightedDecomposition.decompose'_apply,
    MvPolynomial.weightedHomogeneousComponent_zero]
  decide
private theorem g0 : grade 0 = 1 := by
  ext p; rw [Submodule.mem_one]; constructor
  · intro hp; exact ⟨p.coeff 0, (p0 p).symm.trans (decompose_of_mem_same grade hp)⟩
  · rintro ⟨k, rfl⟩; exact MvPolynomial.isWeightedHomogeneous_C ..
private theorem v0 : vectorGrade 0 = ⊥ := by simp [vectorGrade]
private theorem homogeneous (n : ℕ) : Set.MapsTo gen (vectorGrade n) (grade n) := by
  intro r hr; by_cases e : n = 3
  · subst n; exact (grade 3).smul_mem r (MvPolynomial.isWeightedHomogeneous_X (R := ℚ) wt ())
  · have er : r = 0 := (Submodule.mem_bot ℚ).mp (by simpa [vectorGrade, e] using hr)
    rw [er, map_zero]; exact (grade n).zero_mem
private theorem tail (z : A ⊗[ℚ] ℚ) : last gen z = TensorProduct.rid ℚ A z * var := by
  induction z using TensorProduct.inductionOn with
  | tmul a r => simp [gen, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
private theorem tail_inj : Injective (last gen) := by
  intro a b h; rw [tail, tail] at h
  exact (TensorProduct.rid ℚ A).injective (mul_right_cancel₀ (MvPolynomial.X_ne_zero ()) h)
private theorem tail_image :
    LinearMap.range (last gen) = LinearMap.ker (GradedAlgebra.proj grade 0) := by
  ext p; rw [LinearMap.mem_ker, p0]; constructor
  · rintro ⟨z, rfl⟩; rw [tail]
    change MvPolynomial.C
      (MvPolynomial.constantCoeff ((TensorProduct.rid ℚ A z) * MvPolynomial.X ())) = 0
    simp
  · intro hc
    have hp : p.coeff 0 = 0 := by simpa using congrArg MvPolynomial.constantCoeff hc
    let e := MvPolynomial.uniqueAlgEquiv ℚ Unit
    have e0 : (e p).coeff 0 = 0 := by
      change (MvPolynomial.uniqueAlgEquiv ℚ Unit p).coeff 0 = 0
      rw [MvPolynomial.coeff_uniqueAlgEquiv]; simpa using hp
    let r := e.symm (e p).divX
    refine ⟨(TensorProduct.rid ℚ A).symm r, ?_⟩
    rw [tail, LinearEquiv.apply_symm_apply]; apply e.injective; rw [map_mul, e.apply_symm_apply]
    have ev : e var = Polynomial.X := by simp [e, var]
    rw [ev]; simpa [e0] using (e p).divX_mul_X_add

private def iso := gradedEquiv grade vectorGrade gen g0 v0 homogeneous tail_inj tail_image
-- Three copies of a degree-three generator reach weighted degree nine (not degree three).
example : iso (TensorAlgebra.ι ℚ 1 ^ 3) = var ^ 3 ∧ (var ^ 3 : A) ∈ grade 9 := by
  constructor
  · unfold iso; rw [map_pow, gradedEquiv_ι]; simp [gen]
  · have h := MvPolynomial.isWeightedHomogeneous_X (R := ℚ) wt ()
    change MvPolynomial.IsWeightedHomogeneous wt ((MvPolynomial.X () : A) ^ 3) 9
    simpa [wt, pow_succ] using (h.mul h).mul h

-- Splitting a noncommutative word selects its last letter, not its first.
example {W : Type*} [AddCommGroup W] [Module ℚ W] (a b c : W) :
    (wordEquiv (R := ℚ) (V := W)).symm
      (TensorAlgebra.ι ℚ a * TensorAlgebra.ι ℚ b * TensorAlgebra.ι ℚ c) =
        (0, (TensorAlgebra.ι ℚ a * TensorAlgebra.ι ℚ b) ⊗ₜ[ℚ] c) := wordEquiv_symm_append _ _

-- The two orders really differ, as detected by the second coordinate of the last letter.
example : let a : ℚ × ℚ := (1, 0); let b : ℚ × ℚ := (0, 1)
    TensorAlgebra.ι ℚ a * TensorAlgebra.ι ℚ b ≠ TensorAlgebra.ι ℚ b * TensorAlgebra.ι ℚ a := by
  intro a b h
  let T := TensorAlgebra ℚ (ℚ × ℚ)
  let read : (T ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℚ] T :=
    (TensorProduct.rid ℚ T).toLinearMap.comp (TensorProduct.map LinearMap.id (LinearMap.snd ℚ ℚ ℚ))
  have e := congrArg (fun t : T ↦ read ((wordEquiv (R := ℚ) (V := ℚ × ℚ)).symm t).2) h
  simp only [wordEquiv_symm_append, read, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, LinearMap.id_apply, LinearMap.snd_apply] at e
  change (1 : ℚ) • TensorAlgebra.ι ℚ a = (0 : ℚ) • TensorAlgebra.ι ℚ b at e
  rw [one_smul, zero_smul] at e
  have no := congrArg (TensorAlgebra.lift ℚ (LinearMap.fst ℚ ℚ ℚ)) e
  norm_num [a] at no

end TensorRecognitionTest
