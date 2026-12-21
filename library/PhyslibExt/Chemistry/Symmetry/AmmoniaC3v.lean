/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.Symmetry.GroupRepresentations
public import MathlibExt.RepresentationTheory.PermutationFinThree
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Internal strain coordinates for an ideal pyramidal ammonia geometry

## i. Overview

Nitrogen is at the origin and the three hydrogen positions are the Cartesian unit
vectors. The hydrogen triangle is equilateral, and coordinate permutations realize
its C3v symmetry. This exact symmetry-class model does not specify ammonia's
experimental equilibrium angle or vibrational frequencies.

Writing `M_ij` for coordinate `i` of hydrogen `j`'s displacement relative to nitrogen,
the strain triples are `(M₀₀, M₁₁, M₂₂)` and
`(M₁₂ + M₂₁, M₀₂ + M₂₀, M₀₁ + M₁₀)`. The second triple is twice the
off-diagonal part of `(M + Mᵀ)/2`, indexed by the omitted axis. Their kernel is exactly
the rigid translations and rotations in the existing `InternalModeSpace` quotient.
The diagonal and off-diagonal triples each carry the same Cartesian permutation
representation. The statements allow arbitrary real mass parameters; positive
nitrogen and hydrogen masses give the physical interpretation.

## ii. Key results

* `ker_strainMap`: zero strain is exactly a rigid translation plus rotation.
* `internalModeEquiv_mk`: quotient coordinates are the strain of a displacement.
* `symmetry_compatible`: the concrete actions satisfy Atlas's point-group hypothesis.
* `internalCartesianEquiv_equivariant`: the actual quotient is two Cartesian copies.

## iii. Table of contents

* A. Geometry, strain and the rigid-motion quotient.
* B. Cartesian and nuclear permutation actions.
* C. Mass-centred compatibility and the internal representation.

## iv. References

[Purdue University, *Vibrational Modes of Ammonia*][purdue-ammonia-vibrations]
illustrates the two A1 modes and two doubly degenerate E pairs. The exact rational
geometry, strain coordinates and equivariant quotient proofs are derived here.
-/

@[expose] public section

noncomputable section

namespace Chemistry.Symmetry.AmmoniaC3v

open scoped Matrix

/-! ## A. Geometry, strain and the rigid-motion quotient -/

/-- Nitrogen at `0`, followed by the three Cartesian unit hydrogen positions. -/
def positions : Fin 4 → Fin 3 → ℝ :=
  ![0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Column `j` is the displacement of hydrogen `j` relative to nitrogen. -/
def relativeMatrix (u : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => u j.succ i - u 0 i

/-- The strain triples `(M₀₀, M₁₁, M₂₂)` and
`(M₁₂ + M₂₁, M₀₂ + M₂₀, M₀₁ + M₁₀)`, concatenated in this order, where
`M_ij` is coordinate `i` of hydrogen `j`'s displacement relative to nitrogen.
The second triple is twice the symmetric off-diagonal part, indexed by omitted axis. -/
def strainMap : (Fin 4 → Fin 3 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun u := ![relativeMatrix u 0 0, relativeMatrix u 1 1, relativeMatrix u 2 2,
    relativeMatrix u 1 2 + relativeMatrix u 2 1,
    relativeMatrix u 0 2 + relativeMatrix u 2 0,
    relativeMatrix u 0 1 + relativeMatrix u 1 0]
  map_add' u v := by
    ext k
    fin_cases k <;> simp [relativeMatrix] <;> ring
  map_smul' c u := by
    ext k
    fin_cases k <;> simp [relativeMatrix, smul_eq_mul] <;> ring

/-- A symmetric relative-displacement matrix realizes any six strain coordinates. -/
lemma strainMap_surjective : Function.Surjective strainMap := by
  intro v
  refine ⟨![0, ![v 0, v 5 / 2, v 4 / 2], ![v 5 / 2, v 1, v 3 / 2],
    ![v 4 / 2, v 3 / 2, v 2]], ?_⟩
  ext k
  fin_cases k <;> simp [strainMap, relativeMatrix]

/-- Zero strain means precisely a rigid translation plus an infinitesimal rotation.
The statement holds for every mass function because changing the rotation centre only
changes a rigid translation. -/
lemma ker_strainMap (m : Fin 4 → ℝ) :
    LinearMap.ker strainMap = translationSubspace 4 ⊔ rotationSubspace m positions := by
  apply le_antisymm
  · intro u hu
    have h := LinearMap.mem_ker.mp hu
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    simp [strainMap, relativeMatrix] at h0 h1 h2 h3 h4 h5
    let ω : Fin 3 → ℝ := ![u 2 2 - u 0 2, u 3 0 - u 0 0, u 1 1 - u 0 1]
    let t := u 0 + ω ⨯₃ centreOfMass m positions
    refine Submodule.mem_sup.mpr ⟨translationMap 4 t, ⟨t, rfl⟩,
      rotationMap m positions ω, ⟨ω, rfl⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [translationMap, rotationMap_apply, positions, ω, t, cross_apply,
        Matrix.vecHead, Matrix.vecTail] <;>
      linarith
  · apply sup_le
    · rintro _ ⟨v, rfl⟩
      apply LinearMap.mem_ker.mpr
      ext k
      fin_cases k <;> simp [strainMap, relativeMatrix, translationMap]
    · rintro _ ⟨ω, rfl⟩
      apply LinearMap.mem_ker.mpr
      ext k
      fin_cases k <;>
        simp [strainMap, relativeMatrix, rotationMap_apply, positions, cross_apply,
          Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Six exact coordinates on the existing rigid-motion quotient. -/
def internalModeEquiv (m : Fin 4 → ℝ) :
    InternalModeSpace m positions ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  (Submodule.quotEquivOfEq (translationSubspace 4 ⊔ rotationSubspace m positions)
    (LinearMap.ker strainMap) (ker_strainMap m).symm).trans
      (strainMap.quotKerEquivOfSurjective strainMap_surjective)

/-- The exact strain coordinates of a displacement class. -/
lemma internalModeEquiv_mk (m : Fin 4 → ℝ) (u : Fin 4 → Fin 3 → ℝ) :
    internalModeEquiv m (Submodule.Quotient.mk u) = strainMap u := by
  simp only [internalModeEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-! ## B. Cartesian and nuclear permutation actions -/

/-- Coordinate permutations are the six orthogonal symmetries of this pyramidal model. -/
def cartesianAction : Equiv.Perm (Fin 3) →* Matrix.orthogonalGroup (Fin 3) ℝ where
  toFun g := ⟨Matrix.permMatrixHom (n := Fin 3) (R := ℝ) g, by
    rw [Matrix.mem_orthogonalGroup_iff]
    change (g⁻¹).permMatrix ℝ * ((g⁻¹).permMatrix ℝ)ᵀ = 1
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
    simp⟩
  map_one' := Subtype.ext (map_one (Matrix.permMatrixHom (n := Fin 3) (R := ℝ)))
  map_mul' g h := Subtype.ext (map_mul (Matrix.permMatrixHom (n := Fin 3) (R := ℝ)) g h)

/-- The Cartesian action permutes the three coordinates contravariantly. -/
lemma cartesianAction_mulVec (g : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) :
    (cartesianAction g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v = v ∘ g.symm :=
  Matrix.permMatrix_mulVec _

/-- Every symmetry fixes the axis through nitrogen and the hydrogen centroid. -/
lemma cartesianAction_axis (g : Equiv.Perm (Fin 3)) :
    (cartesianAction g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (fun _ => 1) = fun _ => 1 := by
  rw [cartesianAction_mulVec]
  rfl

/-- Nitrogen is fixed and hydrogen labels are permuted by the same coordinate symmetry. -/
def nuclearPermutation (g : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) where
  toFun i := Fin.cases 0 (fun j => (g j).succ) i
  invFun i := Fin.cases 0 (fun j => (g⁻¹ j).succ) i
  left_inv i := by
    refine Fin.cases (by rfl) (fun j => ?_) i
    simp
  right_inv i := by
    refine Fin.cases (by rfl) (fun j => ?_) i
    simp

/-- Every coordinate symmetry fixes the nitrogen label zero. -/
@[simp]
lemma nuclearPermutation_zero (g : Equiv.Perm (Fin 3)) : nuclearPermutation g 0 = 0 := rfl

/-- A coordinate symmetry sends hydrogen label `j + 1` to `g(j) + 1`. -/
@[simp]
lemma nuclearPermutation_succ (g : Equiv.Perm (Fin 3)) (j : Fin 3) :
    nuclearPermutation g j.succ = (g j).succ := rfl

/-- The actual action on the four nuclei. -/
def nuclearAction : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 4) where
  toFun := nuclearPermutation
  map_one' := Equiv.ext fun i => by
    refine Fin.cases (by rfl) (fun j => ?_) i
    simp [nuclearPermutation]
  map_mul' g h := Equiv.ext fun i => by
    refine Fin.cases (by rfl) (fun j => ?_) i
    simp [nuclearPermutation, Equiv.Perm.mul_apply]

/-- Split the six coordinates into diagonal and off-diagonal Cartesian triples. -/
def strainCoordinatesEquiv : (Fin 6 → ℝ) ≃ₗ[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun v := (![v 0, v 1, v 2], ![v 3, v 4, v 5])
  invFun v := ![v.1 0, v.1 1, v.1 2, v.2 0, v.2 1, v.2 2]
  map_add' v w := by
    apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  map_smul' c v := by
    apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv v := by
    apply Prod.ext <;> ext i <;> fin_cases i <;> rfl

/-- The nitrogen position is the Cartesian origin. -/
@[simp]
lemma positions_zero : positions 0 = 0 := rfl

/-- Each hydrogen position is a Cartesian unit vector. -/
lemma positions_succ (i j : Fin 3) : positions i.succ j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [positions]

/-- The Cartesian and nuclear actions describe the same spatial symmetry. -/
lemma cartesianAction_positions (g : Equiv.Perm (Fin 3)) (i : Fin 4) :
    (cartesianAction g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ positions i =
      positions (nuclearAction g i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change (cartesianAction g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (0 : Fin 3 → ℝ) = 0
    simp
  · rw [cartesianAction_mulVec]
    ext k
    change positions j.succ (g.symm k) = positions (g j).succ k
    simp only [positions_succ, Equiv.symm_apply_eq]

/-! ## C. Mass-centred compatibility and the internal representation -/

/-- A nitrogen mass and three equal hydrogen masses. Physical masses are positive. -/
def masses (mN mH : ℝ) : Fin 4 → ℝ := ![mN, mH, mH, mH]

/-- The centre of mass lies on the fixed symmetry axis for equal hydrogen masses. -/
lemma centreOfMass_masses (mN mH : ℝ) :
    centreOfMass (masses mN mH) positions =
      fun _ => (∑ i, masses mN mH i)⁻¹ * mH := by
  ext j
  fin_cases j <;> simp [centreOfMass, masses, positions, Fin.sum_univ_succ, smul_eq_mul]

/-- Every Cartesian symmetry fixes this mass centre. -/
lemma cartesianAction_centreOfMass (mN mH : ℝ) (g : Equiv.Perm (Fin 3)) :
    (cartesianAction g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        centreOfMass (masses mN mH) positions = centreOfMass (masses mN mH) positions := by
  rw [centreOfMass_masses, cartesianAction_mulVec]
  rfl

/-- Exact compatibility with the mass-centred point-group hypothesis in Atlas. -/
lemma symmetry_compatible (mN mH : ℝ) (g : Equiv.Perm (Fin 3)) (i : Fin 4) :
    (cartesianAction g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (positions i - centreOfMass (masses mN mH) positions) =
      positions (nuclearAction g i) - centreOfMass (masses mN mH) positions := by
  rw [Matrix.mulVec_sub, cartesianAction_positions, cartesianAction_centreOfMass]

/-- The actual internal-mode representation on Atlas's existing rigid-motion quotient. -/
def internalRepresentation (mN mH : ℝ) :
    Representation ℝ (Equiv.Perm (Fin 3)) (InternalModeSpace (masses mN mH) positions) :=
  internalModeRepresentation cartesianAction nuclearAction (masses mN mH) positions
    (symmetry_compatible mN mH)

/-- The real Cartesian action of this molecular point group is the generic
permutation representation `ρ(g)v = v ∘ g.symm` of `Equiv.Perm (Fin 3)`. -/
abbrev cartesianRepresentation : Representation ℝ (Equiv.Perm (Fin 3)) (Fin 3 → ℝ) :=
  MathlibExt.RepresentationTheory.PermutationFinThree.permutationRepresentation

/-- The molecular Cartesian representation equals the generic real permutation action. -/
lemma cartesianRepresentation_eq : cartesianRepresentation =
    MathlibExt.RepresentationTheory.PermutationFinThree.permutationRepresentation := rfl

/-- The real Cartesian representation acts by the inverse coordinate permutation. -/
lemma cartesianRepresentation_apply (g : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) :
    cartesianRepresentation g v = v ∘ g.symm := rfl

/-- Coordinates identify the underlying internal-mode space with two Cartesian triples. -/
def internalCartesianEquiv (mN mH : ℝ) :
    InternalModeSpace (masses mN mH) positions ≃ₗ[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  (internalModeEquiv (masses mN mH)).trans strainCoordinatesEquiv

/-- On a displacement class, the two triples are its diagonal and off-diagonal strain. -/
lemma internalCartesianEquiv_mk (mN mH : ℝ) (u : Fin 4 → Fin 3 → ℝ) :
    internalCartesianEquiv mN mH (Submodule.Quotient.mk u) =
      strainCoordinatesEquiv (strainMap u) := by
  rw [internalCartesianEquiv, LinearEquiv.trans_apply, internalModeEquiv_mk]

/-- The relative displacement matrix transforms by simultaneous row and column permutation. -/
lemma relativeMatrix_displacement (g : Equiv.Perm (Fin 3)) (u : Fin 4 → Fin 3 → ℝ)
    (i j : Fin 3) :
    relativeMatrix (displacementRepresentation cartesianAction nuclearAction g u) i j =
      relativeMatrix u (g.symm i) (g.symm j) := by
  unfold relativeMatrix
  rw [displacementRepresentation_apply, displacementRepresentation_apply,
    cartesianAction_mulVec, cartesianAction_mulVec]
  rfl

/-- The diagonal and off-diagonal strain triples each transform as Cartesian coordinates. -/
lemma strain_displacement_equivariant (g : Equiv.Perm (Fin 3)) (u : Fin 4 → Fin 3 → ℝ) :
    strainCoordinatesEquiv (strainMap
        (displacementRepresentation cartesianAction nuclearAction g u)) =
      (cartesianRepresentation.prod cartesianRepresentation) g
        (strainCoordinatesEquiv (strainMap u)) := by
  change _ = (cartesianRepresentation g (strainCoordinatesEquiv (strainMap u)).1,
    cartesianRepresentation g (strainCoordinatesEquiv (strainMap u)).2)
  apply Prod.ext <;> ext k <;> fin_cases k <;>
    simp only [strainCoordinatesEquiv, Fin.isValue, strainMap, LinearMap.coe_mk,
      AddHom.coe_mk, relativeMatrix_displacement, LinearEquiv.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      cartesianRepresentation_apply, Function.comp_apply]
  all_goals
    have h01 : g.symm 0 ≠ g.symm 1 := fun h => (by decide : (0 : Fin 3) ≠ 1)
      (g.symm.injective h)
    have h02 : g.symm 0 ≠ g.symm 2 := fun h => (by decide : (0 : Fin 3) ≠ 2)
      (g.symm.injective h)
    have h12 : g.symm 1 ≠ g.symm 2 := fun h => (by decide : (1 : Fin 3) ≠ 2)
      (g.symm.injective h)
    generalize he0 : g.symm 0 = i0 at *
    generalize he1 : g.symm 1 = i1 at *
    generalize he2 : g.symm 2 = i2 at *
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
      simp_all only [Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ne_eq, Fin.reduceEq,
      not_false_eq_true, not_true_eq_false, Fin.zero_eta, one_ne_zero, zero_ne_one,
      Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, add_comm] <;>
      exact add_comm _ _

/-- For every real nitrogen mass `mN`, common hydrogen mass `mH`, coordinate permutation
`g` and internal displacement class `v`, the quotient by rigid translations and
rotations at nitrogen `0` and hydrogen positions `e₀,e₁,e₂` is carried by
`internalCartesianEquiv` to two triples acted on by `w ↦ w ∘ g.symm`. The two triples
are `(M₀₀, M₁₁, M₂₂)` and `(M₁₂ + M₂₁, M₀₂ + M₂₀, M₀₁ + M₁₀)`,
where `M_ij` is coordinate `i` of hydrogen `j`'s displacement relative to nitrogen.
The second triple is twice the off-diagonal part of `(M + Mᵀ)/2`, indexed by omitted axis.

Source: [Purdue University, *Vibrational Modes of Ammonia*][purdue-ammonia-vibrations]
illustrates the molecular symmetry labels. The exact equivariant quotient construction
for this rational geometry is derived here. -/
theorem internalCartesianEquiv_equivariant (mN mH : ℝ) (g : Equiv.Perm (Fin 3))
    (v : InternalModeSpace (masses mN mH) positions) :
    internalCartesianEquiv mN mH (internalRepresentation mN mH g v) =
      (cartesianRepresentation.prod cartesianRepresentation) g
        (internalCartesianEquiv mN mH v) := by
  refine Submodule.Quotient.induction_on
    (translationSubspace 4 ⊔ rotationSubspace (masses mN mH) positions) v ?_
  intro u
  simp only [internalRepresentation, internalModeRepresentation_mk,
    internalCartesianEquiv_mk]
  exact strain_displacement_equivariant g u

end Chemistry.Symmetry.AmmoniaC3v
