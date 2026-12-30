/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.Exterior
public import MathlibExt.LinearAlgebra.ExteriorPower.Projection
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Integer matrix boundary and exterior involution controls
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace MathlibExtTest.Algebra.Homology.ChevalleyEilenberg.IntegerMatrixBoundarySigns

public abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
public abbrev E := ExteriorAlgebra ℤ Mat

public abbrev matrixLieRing : LieRing Mat := LieRing.ofAssociativeRing
attribute [local instance] matrixLieRing

public abbrev matrixLieAlgebra : LieAlgebra ℤ Mat := LieAlgebra.ofAssociativeAlgebra
attribute [local instance] matrixLieAlgebra

public def e01 : Mat := !![0, 1; 0, 0]
private def e10 : Mat := !![0, 0; 1, 0]
public def diagonalBracket : Mat := !![1, 0; 0, -1]
private def pairInputs : Fin 2 → Mat := ![e01, e10]

private theorem matrix_bracket : ⁅e01, e10⁆ = diagonalBracket := by
  change e01 * e10 - e10 * e01 = diagonalBracket
  decide

public def oneVector (x : Mat) : ⋀[ℤ]^1 Mat :=
  exteriorPower.ιMulti ℤ 1 (fun _ => x)

public def pair : ⋀[ℤ]^2 Mat := exteriorPower.ιMulti ℤ 2 pairInputs

@[simp]
private theorem oneVector_coe (x : Mat) : (oneVector x : E) = ExteriorAlgebra.ι ℤ x := by
  simp only [oneVector, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

@[simp]
private theorem pair_coe :
    (pair : E) = ExteriorAlgebra.ι ℤ e01 * ExteriorAlgebra.ι ℤ e10 := by
  simp [pair, pairInputs, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply]

private def degreeOneMatrix : E →ₗ[ℤ] Mat :=
  (exteriorPower.oneEquiv ℤ Mat).toLinearMap.comp (exteriorPower.projection ℤ Mat 1)

@[simp]
private theorem degreeOneMatrix_ι (x : Mat) :
    degreeOneMatrix (ExteriorAlgebra.ι ℤ x) = x := by
  change exteriorPower.oneEquiv ℤ Mat
    (exteriorPower.projection ℤ Mat 1 (ExteriorAlgebra.ι ℤ x)) = x
  rw [← oneVector_coe x, exteriorPower.projection_subtype_apply]
  simp only [oneVector, exteriorPower.oneEquiv_ιMulti]

/-- The ordered matrix-unit wedge has the negative diagonal commutator as boundary. -/
private theorem boundary_pair :
    ChevalleyEilenberg.boundary ℤ Mat (pair : E) =
      -ExteriorAlgebra.ι ℤ diagonalBracket := by
  rw [pair_coe, ChevalleyEilenberg.boundary_ι_mul_ι, matrix_bracket]

/-- The concrete exterior boundary is nonzero, detected by its degree-one projection. -/
public theorem integer_matrix_boundary_ne_zero :
    ChevalleyEilenberg.boundary ℤ Mat (pair : E) ≠ 0 := by
  intro hz
  rw [boundary_pair] at hz
  have h := congrArg degreeOneMatrix hz
  have hm : (-diagonalBracket : Mat) = 0 := by
    simpa only [map_neg, degreeOneMatrix_ι, map_zero] using h
  exact (by decide : (-diagonalBracket : Mat) ≠ 0) hm

/-- The actual degree-two differential has the same nonzero ordered value. -/
public theorem degree_two_differential_eq_negative :
    (((ChevalleyEilenberg.canonicalChainData ℤ Mat).complex).d 2 1).hom pair =
      -oneVector diagonalBracket := by
  rw [ChevalleyEilenberg.ChainData.complex_d_succ]
  apply Subtype.ext
  change (ChevalleyEilenberg.differential ℤ Mat 1 pair : E) =
    ((-oneVector diagonalBracket : ⋀[ℤ]^1 Mat) : E)
  simpa only [ChevalleyEilenberg.differential_coe, Submodule.coe_neg,
    oneVector_coe] using boundary_pair

/-- A concrete odd homogeneous element uses the canonical named implicit arguments. -/
public theorem degree_one_involute_eq_negative :
    CliffordAlgebra.involute (ExteriorAlgebra.ι ℤ e01) =
      -ExteriorAlgebra.ι ℤ e01 := by
  have h := ExteriorAlgebra.involute_of_mem_exteriorPower
    (A := ℤ) (M := Mat) (n := 1) (x := (oneVector e01 : E)) (oneVector e01).property
  simpa only [oneVector_coe, pow_one, neg_one_smul] using h

/-- The nonzero degree-two wedge has even involution sign over the integers. -/
public theorem degree_two_involute_eq_self :
    CliffordAlgebra.involute (pair : E) = (pair : E) := by
  have h := ExteriorAlgebra.involute_of_mem_exteriorPower
    (A := ℤ) (M := Mat) (n := 2) (x := (pair : E)) pair.property
  simpa only [pow_two, neg_mul_neg, one_mul, one_smul] using h

end MathlibExtTest.Algebra.Homology.ChevalleyEilenberg.IntegerMatrixBoundarySigns
