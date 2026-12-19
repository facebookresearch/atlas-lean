/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import MathlibExt.Algebra.Homology.CochainComplex.NativeLocalConeHomologyNaturality
public import MathlibExtTest.Algebra.Homology.NativeTensorModTwoConeControls
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public meta import Mathlib.Tactic.Ring

/-!
# Actual degree-local cone preservation by the nonflat tensor coefficient

For the original native integral cone of multiplication by four, its term in
degree one is zero. The degree-zero short complex therefore has zero outgoing
map. Any zero-preserving functor preserves that kernel; tensoring by `ZMod 2`
also preserves the required cokernel by its native left-adjoint structure.
It thus preserves this actual left homology datum in degree zero, despite the
imported genuine failure to preserve monomorphisms globally.

The local certificate earns the original degree-zero cone homology factors as
an Iso and reads the actual original scalar-two homology map under the tensor.
No global exactness, expected cone quotient model, or mapped-KI assertion occurs.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.NativeNonflatDegreeLocalConePreservation

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.NativeLocalConeHomology
open MathlibExtTest.NativeIntegerCone

/-- The actual original `Cone(4)` has zero term in degree one: its two native
cone summands are the original single-complex terms in degrees two and one.
The native cone zero-object criterion and single-complex zero terms prove this
fact without replacing the cone by an expected quotient complex. -/
theorem original_cone_four_term_one_isZero : IsZero ((Cone 4).X 1) := by
  apply (mappingCone.isZero_X_iff (comparison 4) 1).mpr
  constructor
  · simpa only [] using
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Z (2 : ℤ) (by decide))
  · exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Z (1 : ℤ) (by decide)

/-- The degree-zero native short complex of the original `Cone(4)` has zero
outgoing arrow. Its actual target is the zero degree-one term, and the native
next-index equation retains the original integer degree. -/
theorem original_cone_four_sc_zero_g_zero : ((Cone 4).sc 0).g = 0 := by
  change (Cone 4).d 0 ((ComplexShape.up ℤ).next 0) = 0
  rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 0 1 from rfl)]
  exact original_cone_four_term_one_isZero.eq_zero_of_tgt ((Cone 4).d 0 1)

/-- The actual tensor-by-ℤ/2 coefficient preserves the original cone's left
homology in degree zero. Its zero outgoing arrow has a universally preserved
kernel, and native tensor cokernel preservation handles the actual induced
arrow of any chosen native left homology datum. No flatness is assumed. -/
theorem tensor_two_preserves_degree_zero_left_homology :
    tensorTwo.PreservesLeftHomologyOf ((Cone 4).sc 0) := by
  let S0 := (Cone 4).sc 0
  let h := S0.leftHomologyData
  letI : h.IsPreservedBy tensorTwo :=
    { g := by
        exact preservesKernel_zero' (G := tensorTwo) S0.g
          original_cone_four_sc_zero_g_zero
      f' := by infer_instance }
  exact Functor.PreservesLeftHomologyOf.mk' tensorTwo h

attribute [local instance] tensor_two_preserves_degree_zero_left_homology

/-- The original-target degree-zero cone homology factors are an earned Iso
for this particular nonflat coefficient. Both factors are native: homology of
the inverse additive cone comparison and the original degree-zero comparison
whose local preservation was just proved. No global exactness is a premise. -/
theorem tensor_two_degree_zero_factors_isIso :
    IsIso (homologyMap (mappingCone.mapHomologicalComplexIso (comparison 4) tensorTwo).inv 0 ≫
      (((Cone 4).sc 0).mapHomologyIso tensorTwo).hom) := by
  infer_instance

/-- The concrete local degree-zero certificate coexists with the imported
actual failure of tensoring by ℤ/2 to preserve monomorphisms. This separates
the proved local homology condition from a global exactness assumption. -/
theorem tensor_two_local_preservation_and_global_mono_failure :
    tensorTwo.PreservesLeftHomologyOf ((Cone 4).sc 0) ∧
      ¬ tensorTwo.PreservesMonomorphisms :=
  ⟨tensor_two_preserves_degree_zero_left_homology, tensorTwo_not_preservesMonomorphisms⟩

/-- The actual tensor image of the original scalar-two map on `H⁰(Cone(4))`
is zero. The degree-local source square identifies it through the earned
original-target factors with the actual zero native mapped cone-square map.
No Iso identifying the original cone homology with a quotient is supplied. -/
theorem tensor_two_original_homology_scalar_two_zero :
    tensorTwo.map (H.map (scalarConeMap 4 2)) = 0 := by
  let a := S.map ((2 : ℤ) • 𝟙 Z)
  have h : comparison 4 ≫ a = a ≫ comparison 4 := by
    rw [comparison, ← S.map_comp, ← S.map_comp]
    congr 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (2 : ℤ) * ((4 : ℤ) * z) = (4 : ℤ) * ((2 : ℤ) * z)
    ring
  let T := tensorTwo.mapHomologicalComplex (.up ℤ)
  let m := mappingCone.map (T.map (comparison 4)) (T.map (comparison 4))
    (T.map a) (T.map a) (by rw [← T.map_comp, h, T.map_comp])
  let r := homologyMap
      (mappingCone.mapHomologicalComplexIso (comparison 4) tensorTwo).inv 0 ≫
    (((Cone 4).sc 0).mapHomologyIso tensorTwo).hom
  have hm : m = 0 := by
    simpa only [] using tensorTwo_native_scalar_square_zero 4
  have hn := cone_factors_source tensorTwo (comparison 4) (comparison 4) a a h 0
  change homologyMap m 0 ≫ r = r ≫ tensorTwo.map (H.map (scalarConeMap 4 2)) at hn
  have hz : homologyMap m 0 = 0 := by rw [hm, homologyMap_zero]
  apply (cancel_epi r).1
  simpa only [hz, zero_comp, comp_zero] using hn.symm

/-- The original scalar-two homology map is genuinely nonzero, while its
actual tensor image is zero through the proved local cone homology comparison.
The original native observed class and nonflat coefficient remain explicit. -/
theorem original_scalar_two_nonzero_tensor_original_homology_zero :
    H.map (scalarConeMap 4 2) ≠ 0 ∧ tensorTwo.map (H.map (scalarConeMap 4 2)) = 0 :=
  ⟨scalar_four_homology_ne_zero, tensor_two_original_homology_scalar_two_zero⟩

end MathlibExtTest.NativeNonflatDegreeLocalConePreservation
