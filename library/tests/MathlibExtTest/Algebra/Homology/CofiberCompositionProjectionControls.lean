/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.HomotopyEquivalence
public import MathlibExtTest.Algebra.Homology.CofiberIntegerTensorLocalLoss

/-!
# A nonzero nullhomotopic composite and a noninvertible deformation projection

The free integer single complex is reused from `CofiberIntegerTensorLocalLoss`.
With both maps equal to its identity, the diagonal
cofiber map is the identity of a nonzero complex and is nullhomotopic. The
computed double-cofiber projection kills a nonzero vector in degree two,
so it is not a chain isomorphism despite its homotopy equivalence.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.CofiberCompositionProjectionControls

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.CofiberComposition CofiberIntegerTensorLocalLoss

/-- The degree-zero coordinate chart reuses the native single-complex isomorphism. -/
def degreeZeroIso : K.X 0 ≅ Z :=
  singleObjXSelf (V := C) (c := .down ℤ) (j := 0) (A := Z)

/-- The original free integer unit lies in degree zero of the single complex. -/
def sourceUnit : K.X 0 := degreeZeroIso.inv (1 : ℤ)

/-- The coordinate chart retains the integer unit. -/
theorem sourceUnit_read : degreeZeroIso.hom sourceUnit = (1 : ℤ) :=
  congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) degreeZeroIso.inv_hom_id

/-- The actual source unit is nonzero. -/
theorem sourceUnit_nonzero : sourceUnit ≠ 0 := by
  intro h
  have hr := sourceUnit_read
  rw [h, map_zero] at hr
  omega

/-- The shifted source inclusion gives a degree-one cofiber unit. -/
def cofiberUnit : (homotopyCofiber (𝟙 K)).X 1 :=
  homotopyCofiber.inlX (𝟙 K) 0 1 (by simp [ComplexShape.down_Rel]) sourceUnit

/-- The cofiber source projection reads the original integer unit. -/
theorem cofiberUnit_read :
    homotopyCofiber.fstX (𝟙 K) 1 0 (by simp [ComplexShape.down_Rel]) cofiberUnit = sourceUnit :=
  congrArg (fun f : K.X 0 ⟶ K.X 0 => f sourceUnit)
    (homotopyCofiber.inlX_fstX (𝟙 K) 0 1 (by simp [ComplexShape.down_Rel]))

/-- The chosen cofiber unit is nonzero. -/
theorem cofiberUnit_nonzero : cofiberUnit ≠ 0 := by
  intro h
  have hr := cofiberUnit_read
  rw [h, map_zero] at hr
  exact sourceUnit_nonzero hr.symm

/-- The diagonal map for the two identities is the actual cofiber identity. -/
theorem composite_id : composite (𝟙 K) (𝟙 K) = 𝟙 (homotopyCofiber (𝟙 K)) := by
  unfold composite
  have h : compositeSquare (𝟙 K) (𝟙 K) = 𝟙 (Arrow.mk (𝟙 K)) := by
    apply Arrow.hom_ext <;> rfl
  rw [h, homotopyCofiber.mapArrowHom_id]

/-- The actual diagonal chain map is nonzero. -/
theorem composite_nonzero : composite (𝟙 K) (𝟙 K) ≠ 0 := by
  rw [composite_id]
  intro h
  have hv := congrArg (fun f : homotopyCofiber (𝟙 K) ⟶ homotopyCofiber (𝟙 K) =>
    f.f 1 cofiberUnit) h
  change cofiberUnit = 0 at hv
  exact cofiberUnit_nonzero hv

/-- The nonzero diagonal map has its explicit nullhomotopy. -/
theorem nonzero_nullhomotopic_composite :
    composite (𝟙 K) (𝟙 K) ≠ 0 ∧ Nonempty (Homotopy (composite (𝟙 K) (𝟙 K)) 0) :=
  ⟨composite_nonzero, ⟨compositeNullHomotopy (𝟙 K) (𝟙 K)⟩⟩

/-- The oldest shifted coordinate gives a degree-two unit of the double cofiber. -/
def oldestUnit : (homotopyCofiber (first (𝟙 K) (𝟙 K))).X 2 :=
  homotopyCofiber.inlX (first (𝟙 K) (𝟙 K)) 1 2 (by simp [ComplexShape.down_Rel])
    (homotopyCofiber.inlX (𝟙 K) 0 1 (by simp [ComplexShape.down_Rel]) sourceUnit)

/-- The two source projections retain the oldest integer unit. -/
theorem oldestUnit_read :
    homotopyCofiber.fstX (𝟙 K) 1 0 (by simp [ComplexShape.down_Rel])
      (homotopyCofiber.fstX (first (𝟙 K) (𝟙 K)) 2 1
        (by simp [ComplexShape.down_Rel]) oldestUnit) = sourceUnit := by
  have h₁ := congrArg (fun f : (homotopyCofiber (𝟙 K)).X 1 ⟶
      (homotopyCofiber (𝟙 K)).X 1 => f cofiberUnit)
    (homotopyCofiber.inlX_fstX (first (𝟙 K) (𝟙 K)) 1 2
      (by simp [ComplexShape.down_Rel]))
  change homotopyCofiber.fstX (first (𝟙 K) (𝟙 K)) 2 1
      (by simp [ComplexShape.down_Rel]) oldestUnit = cofiberUnit at h₁
  rw [h₁]
  exact cofiberUnit_read

/-- The oldest double-cofiber unit is nonzero. -/
theorem oldestUnit_nonzero : oldestUnit ≠ 0 := by
  intro h
  have hr := oldestUnit_read
  rw [h, map_zero, map_zero] at hr
  exact sourceUnit_nonzero hr.symm

/-- The actual projection kills this nonzero oldest coordinate. -/
theorem projection_oldestUnit_zero : (projection (𝟙 K) (𝟙 K)).f 2 oldestUnit = 0 :=
  congrArg (fun f : K.X 0 ⟶ (homotopyCofiber (𝟙 K)).X 2 => f sourceUnit)
    (inlX_inlX_projection (𝟙 K) (𝟙 K) 0 1 2
      (by simp [ComplexShape.down_Rel]) (by simp [ComplexShape.down_Rel]))

/-- The deformation projection is not an isomorphism of complexes. -/
theorem projection_not_isIso : ¬ IsIso (projection (𝟙 K) (𝟙 K)) := by
  intro h
  letI := h
  letI : IsIso ((projection (𝟙 K) (𝟙 K)).f 2) := by
    change IsIso ((HomologicalComplex.eval C (.down ℤ) 2).map (projection (𝟙 K) (𝟙 K)))
    infer_instance
  have hi := (ModuleCat.mono_iff_injective ((projection (𝟙 K) (𝟙 K)).f 2)).1 inferInstance
  have he : (projection (𝟙 K) (𝟙 K)).f 2 oldestUnit =
      (projection (𝟙 K) (𝟙 K)).f 2 0 := by
    rw [projection_oldestUnit_zero, map_zero]
  exact oldestUnit_nonzero (hi he)

/-- The computed homotopy equivalence coexists with genuine degreewise information loss. -/
theorem homotopy_equivalence_without_chain_iso :
    Nonempty (HomotopyEquiv (homotopyCofiber (first (𝟙 K) (𝟙 K)))
      (homotopyCofiber (𝟙 K))) ∧ ¬ IsIso (projection (𝟙 K) (𝟙 K)) :=
  ⟨⟨doubleHomotopyEquiv (𝟙 K) (𝟙 K)⟩, projection_not_isIso⟩

end MathlibExtTest.CofiberCompositionProjectionControls
