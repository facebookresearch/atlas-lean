/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexCoefficientSequenceRows
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual integer cokernel sequence and nonflat intrinsic short-exactness loss

Native cokernel projection completes multiplication by two on the
integers to an actual short exact row. Native single-complex embedding
retains that row. Tensor-right by ZMod two kills the original first
map while retaining a nonzero original source object. Thus both the
module row and its actual embedded complex row lose short exactness,
without an assumed preservation failure or a new complex factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace NativeIntegerCokernelSequenceTensorControl

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex

abbrev C := ModuleCat.{0} ℤ
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev T : C := ModuleCat.of ℤ (ZMod 2)
abbrev H : C ⥤ C := tensorRight T

/-- The original monic integer map is multiplication by two. -/
def twoMap : Z ⟶ Z := 𝟙 Z + 𝟙 Z

/-- Original multiplication by two is monic by cancellation in the integers. -/
instance twoMap_mono : Mono twoMap where
  right_cancellation := by
    intro P f g h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun a : P ⟶ Z => a.hom x) h
    change f.hom x + f.hom x = g.hom x + g.hom x at hx
    omega

/-- The original row uses the actual native cokernel projection. -/
def originalSequence : ShortComplex C :=
  ShortComplex.mk twoMap (cokernel.π twoMap) (cokernel.condition twoMap)

/-- Native cokernel exactness and original monicity earn the actual integer short exact row. -/
theorem originalSequence_shortExact : originalSequence.ShortExact := by
  refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstance }
  exact ShortComplex.exact_of_g_is_cokernel (cokernelIsCokernel twoMap)

/-- Actual tensor-right kills the original integer multiplication-by-two map. -/
theorem tensor_twoMap_zero : H.map twoMap = 0 := by
  rw [twoMap, H.map_add, H.map_id]
  apply (cancel_mono (λ_ T).hom).mp
  simp only [Preadditive.add_comp, Category.id_comp, Category.zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (λ_ T).hom.hom x + (λ_ T).hom.hom x = 0
  rw [← two_mul]
  norm_num

/-- The actual tensor image of the original integer source object is nonzero. -/
theorem tensor_integer_not_isZero : ¬ IsZero (H.obj Z) := by
  intro h
  have hu : (λ_ T).inv = 0 := h.eq_of_tgt _ _
  have hi : (𝟙 T) = (0 : T ⟶ T) := by
    rw [← (λ_ T).inv_hom_id, hu, Category.zero_comp]
  have hx := congrArg (fun f : T ⟶ T => f.hom (1 : ZMod 2)) hi
  change (1 : ZMod 2) = 0 at hx
  norm_num at hx

/-- The actual mapped first integer sequence map is not monic. -/
theorem tensor_twoMap_not_mono : ¬ Mono (H.map twoMap) := by
  intro h
  letI := h
  have hz : IsZero (H.obj Z) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_mono (H.map twoMap)).mp
    rw [tensor_twoMap_zero, Category.comp_zero, Category.zero_comp]
  exact tensor_integer_not_isZero hz

/-- The actual original integer sequence loses short exactness under the nonflat coefficient. -/
theorem tensor_originalSequence_not_shortExact :
    ¬ (originalSequence.map H).ShortExact := by
  intro h
  exact tensor_twoMap_not_mono h.mono_f

/-- Native single embedding retains the actual original integer row as a complex sequence. -/
abbrev originalComplexSequence : ShortComplex (CochainComplex C ℤ) :=
  originalSequence.map (single C (ComplexShape.up ℤ) 0)

/-- Native finite-limit and colimit preservation earns short exactness of the
embedded original row. -/
theorem originalComplexSequence_shortExact : originalComplexSequence.ShortExact :=
  originalSequence_shortExact.map_of_exact (single C (ComplexShape.up ℤ) 0)

/-- Native coefficient mapping retains the actual embedded original first map. -/
theorem tensor_originalComplexSequence_first_component :
    (((originalComplexSequence.map (H.mapHomologicalComplex (ComplexShape.up ℤ))).f).f 0) =
      H.map (singleObjXSelf (ComplexShape.up ℤ) 0 Z).hom ≫
        H.map twoMap ≫ H.map (singleObjXSelf (ComplexShape.up ℤ) 0 Z).inv := by
  change H.map (((single C (ComplexShape.up ℤ) 0).map twoMap).f 0) = _
  rw [single_map_f_self, H.map_comp, H.map_comp]

/-- The original embedded first component is zero after the actual tensor coefficient. -/
theorem tensor_originalComplexSequence_first_component_zero :
    (((originalComplexSequence.map (H.mapHomologicalComplex (ComplexShape.up ℤ))).f).f 0) = 0 := by
  rw [tensor_originalComplexSequence_first_component, tensor_twoMap_zero,
    Category.comp_zero, Category.zero_comp]

/-- The actual mapped original embedded source is nonzero at its native support degree. -/
theorem tensor_originalComplexSequence_source_at_zero_not_isZero :
    ¬ IsZero (((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((single C (ComplexShape.up ℤ) 0).obj Z)).X 0) := by
  intro h
  have hz : IsZero (H.obj Z) :=
    IsZero.of_iso h (H.mapIso (singleObjXSelf (ComplexShape.up ℤ) 0 Z)).symm
  exact tensor_integer_not_isZero hz

/-- Original embedded complex short exactness also fails under the actual nonflat coefficient. -/
theorem tensor_originalComplexSequence_not_shortExact :
    ¬ (originalComplexSequence.map (H.mapHomologicalComplex (ComplexShape.up ℤ))).ShortExact := by
  intro h
  have hzero := h.mono_f
  letI := hzero
  have hm : Mono
      (((originalComplexSequence.map (H.mapHomologicalComplex (ComplexShape.up ℤ))).f).f 0) :=
    inferInstance
  letI := hm
  have hz : IsZero (((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((single C (ComplexShape.up ℤ) 0).obj Z)).X 0) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_mono
      (((originalComplexSequence.map (H.mapHomologicalComplex (ComplexShape.up ℤ))).f).f 0)).mp
    rw [tensor_originalComplexSequence_first_component_zero,
      Category.comp_zero, Category.zero_comp]
  exact tensor_originalComplexSequence_source_at_zero_not_isZero hz

end NativeIntegerCokernelSequenceTensorControl
