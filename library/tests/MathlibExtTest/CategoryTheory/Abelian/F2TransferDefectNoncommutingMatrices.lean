/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.F2NonexactUnitTransferDefect

/-!
# Noncommuting coefficients on a nonzero higher lift defect

The two off-diagonal matrices act on the actual two-component
coefficient object. Their nilpotence proves noninvertibility, and the
original nonsplit integer class gives a nonzero lift defect. One ordered
matrix product fixes that class, whereas the reverse product kills it.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext F2UnitTransferDefect

namespace F2TransferDefectMatrices

abbrev Z : D := ModuleCat.of S (S × S)

private instance instGAdditive : G.Additive := by dsimp [G]; infer_instance
private instance instGLimits : PreservesFiniteLimits G := by dsimp [G]; infer_instance
private instance instGColimits : PreservesFiniteColimits G := by dsimp [G]; infer_instance

/-- The first inclusion of the original regular coefficient module. -/
def inl : M ⟶ Z := ModuleCat.ofHom ((LinearMap.id : S →ₗ[S] S).prod 0)

/-- The second inclusion of that same coefficient module. -/
def inr : M ⟶ Z := ModuleCat.ofHom ((0 : S →ₗ[S] S).prod LinearMap.id)

/-- The second projection gives the original-class readout. -/
def snd : Z ⟶ M := ModuleCat.ofHom (LinearMap.snd S S S)

/-- The first actual coefficient matrix sends (a,b) to (b,0). -/
def beta12 : Z ⟶ Z := ModuleCat.ofHom ((LinearMap.snd S S S).prod 0)

/-- The second actual coefficient matrix sends (a,b) to (0,a). -/
def beta21 : Z ⟶ Z := ModuleCat.ofHom ((0 : (S × S) →ₗ[S] S).prod (LinearMap.fst S S S))

lemma inr_snd : inr ≫ snd = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

lemma inr_beta12 : inr ≫ beta12 = inl := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

lemma inl_beta21 : inl ≫ beta21 = inr := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

lemma inr_beta21 : inr ≫ beta21 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

lemma inl_beta12 : inl ≫ beta12 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Each off-diagonal coefficient is a square-zero endomorphism. -/
lemma beta12_square : beta12 ≫ beta12 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The second coefficient matrix is also square-zero. -/
lemma beta21_square : beta21 ≫ beta21 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

lemma beta12_ne_zero : beta12 ≠ 0 := by
  intro h
  have hx := congrArg (fun f : Z ⟶ Z => (f.hom (0, 1)).1) h
  exact (by decide : (1 : S) ≠ 0) hx

lemma beta21_ne_zero : beta21 ≠ 0 := by
  intro h
  have hx := congrArg (fun f : Z ⟶ Z => (f.hom (1, 0)).2) h
  exact (by decide : (1 : S) ≠ 0) hx

/-- The nonzero square-zero coefficient is genuinely noninvertible. -/
lemma beta12_not_isIso : ¬ IsIso beta12 := by
  intro h
  letI : IsIso beta12 := h
  have h0 : beta12 = 0 := (cancel_epi beta12).mp (by
    simpa only [comp_zero] using beta12_square)
  exact beta12_ne_zero h0

/-- The other actual coefficient matrix is noninvertible for the same native reason. -/
lemma beta21_not_isIso : ¬ IsIso beta21 := by
  intro h
  letI : IsIso beta21 := h
  have h0 : beta21 = 0 := (cancel_epi beta21).mp (by
    simpa only [comp_zero] using beta21_square)
  exact beta21_ne_zero h0

/-- The first coefficient component of the original integer extension class. -/
def firstClass : Ext.{0} X (G.obj Z) 1 :=
  originalClass.comp (mk₀ (G.map inl)) (add_zero 1)

/-- The second coefficient component of the same original integer extension class. -/
def secondClass : Ext.{0} X (G.obj Z) 1 :=
  originalClass.comp (mk₀ (G.map inr)) (add_zero 1)

lemma secondClass_snd : secondClass.comp (mk₀ (G.map snd)) (add_zero 1) =
    originalClass := by
  simp only [secondClass, comp_assoc_of_second_deg_zero, mk₀_comp_mk₀,
    ← Functor.map_comp, inr_snd, Functor.map_id, comp_mk₀_id]

lemma secondClass_ne_zero : secondClass ≠ 0 := by
  intro h
  have hx := congrArg (fun a : Ext.{0} X (G.obj Z) 1 =>
    a.comp (mk₀ (G.map snd)) (add_zero 1)) h
  rw [secondClass_snd, zero_comp] at hx
  exact originalClass_ne_zero hx

private lemma vector_source_class_zero (a : Ext.{0} (F.obj X) Z 1) : a = 0 := by
  letI : Projective (F.obj X) := extended_source_projective
  exact eq_zero_of_projective a

/-- The second component remains a nonzero class in the actual transfer-image quotient. -/
lemma secondClass_defect_ne_zero :
    (secondClass : UnitTransferDefect F G η X Z 1) ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := (unitTransferDefect_zero_iff F G η secondClass).1 h
  rw [vector_source_class_zero a, map_zero] at ha
  exact secondClass_ne_zero ha.symm

lemma secondClass_beta12 : secondClass.comp (mk₀ (G.map beta12)) (add_zero 1) =
    firstClass := by
  simp only [secondClass, firstClass, comp_assoc_of_second_deg_zero, mk₀_comp_mk₀,
    ← Functor.map_comp, inr_beta12]

lemma firstClass_beta21 : firstClass.comp (mk₀ (G.map beta21)) (add_zero 1) =
    secondClass := by
  simp only [secondClass, firstClass, comp_assoc_of_second_deg_zero, mk₀_comp_mk₀,
    ← Functor.map_comp, inl_beta21]

lemma secondClass_beta21 : secondClass.comp (mk₀ (G.map beta21)) (add_zero 1) = 0 := by
  simp only [secondClass, comp_assoc_of_second_deg_zero, mk₀_comp_mk₀,
    ← Functor.map_comp, inr_beta21, Functor.map_zero, mk₀_zero, comp_zero]

lemma firstClass_beta12 : firstClass.comp (mk₀ (G.map beta12)) (add_zero 1) = 0 := by
  simp only [firstClass, comp_assoc_of_second_deg_zero, mk₀_comp_mk₀,
    ← Functor.map_comp, inl_beta12, Functor.map_zero, mk₀_zero, comp_zero]

/-- The first quotient component is nonzero because its other readout recovers the second. -/
lemma firstClass_defect_ne_zero :
    (firstClass : UnitTransferDefect F G η X Z 1) ≠ 0 := by
  intro h
  have hx := congrArg (unitTransferDefectCoefficientMap F G η beta21 1) h
  simp only [unitTransferDefectCoefficientMap_mk, firstClass_beta21, map_zero] at hx
  exact secondClass_defect_ne_zero hx

/-- The first coefficient map has a nonzero kernel class in the actual obstruction space. -/
lemma beta12_defect_not_injective :
    ¬ Function.Injective (unitTransferDefectCoefficientMap F G η beta12 1) := by
  intro h
  have hz : unitTransferDefectCoefficientMap F G η beta12 1
      (firstClass : UnitTransferDefect F G η X Z 1) =
      unitTransferDefectCoefficientMap F G η beta12 1
        (0 : UnitTransferDefect F G η X Z 1) := by
    simp only [unitTransferDefectCoefficientMap_mk, firstClass_beta12, map_zero]
  exact firstClass_defect_ne_zero (h hz)

/-- The second coefficient map also kills a proved nonzero quotient class. -/
lemma beta21_defect_not_injective :
    ¬ Function.Injective (unitTransferDefectCoefficientMap F G η beta21 1) := by
  intro h
  have hz : unitTransferDefectCoefficientMap F G η beta21 1
      (secondClass : UnitTransferDefect F G η X Z 1) =
      unitTransferDefectCoefficientMap F G η beta21 1
        (0 : UnitTransferDefect F G η X Z 1) := by
    simp only [unitTransferDefectCoefficientMap_mk, secondClass_beta21, map_zero]
  exact secondClass_defect_ne_zero (h hz)

/-- One ordered product fixes the nonzero second-component quotient class. -/
lemma first_order_fixes_class :
    unitTransferDefectCoefficientMap F G η beta21 1
      (unitTransferDefectCoefficientMap F G η beta12 1
        (secondClass : UnitTransferDefect F G η X Z 1)) =
      (secondClass : UnitTransferDefect F G η X Z 1) := by
  simp only [unitTransferDefectCoefficientMap_mk, secondClass_beta12, firstClass_beta21]

/-- The reverse ordered product kills that same nonzero quotient class. -/
lemma reverse_order_kills_class :
    unitTransferDefectCoefficientMap F G η beta12 1
      (unitTransferDefectCoefficientMap F G η beta21 1
        (secondClass : UnitTransferDefect F G η X Z 1)) = 0 := by
  simp only [unitTransferDefectCoefficientMap_mk, secondClass_beta21, map_zero]

/-- The actual coefficient endomorphisms fail to commute on the higher lift defect. -/
lemma defect_coefficient_maps_do_not_commute :
    (unitTransferDefectCoefficientMap F G η beta21 1).comp
        (unitTransferDefectCoefficientMap F G η beta12 1) ≠
      (unitTransferDefectCoefficientMap F G η beta12 1).comp
        (unitTransferDefectCoefficientMap F G η beta21 1) := by
  intro h
  have hx := congrArg (fun f : UnitTransferDefect F G η X Z 1 →+
    UnitTransferDefect F G η X Z 1 => f secondClass) h
  simp only [AddMonoidHom.comp_apply, first_order_fixes_class,
    reverse_order_kills_class] at hx
  exact secondClass_defect_ne_zero hx

end F2TransferDefectMatrices
