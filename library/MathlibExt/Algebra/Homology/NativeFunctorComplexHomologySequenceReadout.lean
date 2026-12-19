/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexHomologyReadoutIso
public import MathlibExt.Algebra.Homology.PointwiseShortComplexHomologyDetection

/-!
# Original homology sequences retain exactness through actual readout

An original zero-composite sequence of complex-valued family maps gives
the actual assembled homology sequence and the pointwise native
homology sequence. The earned three original readout isomorphisms give
their native short-complex isomorphism. Native exactness and evaluation
then characterize the actual original sequence, without any desired
sequence exactness or comparison square as a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}
  {F G K : J ⥤ HomologicalComplex D c}
  (a : F ⟶ G) (b : G ⟶ K) (h : a ≫ b = 0) (i : ι)

/-- Original zero composition is retained by the actual native assembled homology maps. -/
theorem ofFunctorMap_homology_comp_zero :
    homologyMap (ofFunctorMap a) i ≫ homologyMap (ofFunctorMap b) i = 0 := by
  have hab : ofFunctorMap a ≫ ofFunctorMap b = 0 := by
    apply hom_ext
    intro k
    apply NatTrans.ext
    funext j
    exact congrArg (fun u => (u.app j).f k) h
  rw [← homologyMap_comp, hab, homologyMap_zero]

/-- Original zero composition is retained by pointwise native homology family maps. -/
theorem originalFamily_homology_comp_zero :
    whiskerRight a (homologyFunctor D c i) ≫ whiskerRight b (homologyFunctor D c i) = 0 := by
  apply NatTrans.ext
  funext j
  change homologyMap (a.app j) i ≫ homologyMap (b.app j) i = 0
  rw [← homologyMap_comp]
  have hj : a.app j ≫ b.app j = 0 := congrArg (fun u => u.app j) h
  rw [hj, homologyMap_zero]

/-- The actual original assembled homology sequence retains the original zero-composite maps. -/
def ofFunctorHomologySequence : ShortComplex (J ⥤ D) :=
  ShortComplex.mk (homologyMap (ofFunctorMap a) i) (homologyMap (ofFunctorMap b) i)
    (ofFunctorMap_homology_comp_zero a b h i)

/-- The actual pointwise family homology sequence retains the same original native maps. -/
def originalFamilyHomologySequence : ShortComplex (J ⥤ D) :=
  ShortComplex.mk (whiskerRight a (homologyFunctor D c i))
    (whiskerRight b (homologyFunctor D c i)) (originalFamily_homology_comp_zero a b h i)

/-- Earned original readout components identify the actual two native homology sequences. -/
def ofFunctorHomologySequenceIso :
    ofFunctorHomologySequence a b h i ≅ originalFamilyHomologySequence a b h i :=
  ShortComplex.isoMk (ofFunctorHomologyIso F i) (ofFunctorHomologyIso G i)
    (ofFunctorHomologyIso K i)
    (ofFunctorHomologyIso_hom_naturality a i).symm
    (ofFunctorHomologyIso_hom_naturality b i).symm

/-- Actual sequence exactness is retained through the earned original readout isomorphism. -/
theorem ofFunctorHomologySequence_exact_iff :
    (ofFunctorHomologySequence a b h i).Exact ↔
      (originalFamilyHomologySequence a b h i).Exact :=
  ShortComplex.exact_iff_of_iso (ofFunctorHomologySequenceIso a b h i)

/-- The actual original homology sequence is exact exactly at every native family component. -/
theorem ofFunctorHomologySequence_exact_iff_components :
    (ofFunctorHomologySequence a b h i).Exact ↔ ∀ j : J,
      (ShortComplex.mk (homologyMap (a.app j) i) (homologyMap (b.app j) i)
        (by
          rw [← homologyMap_comp]
          have hj : a.app j ≫ b.app j = 0 := congrArg (fun u => u.app j) h
          rw [hj, homologyMap_zero])).Exact := by
  rw [ofFunctorHomologySequence_exact_iff]
  simpa only [] using ShortComplex.exact_iff_evaluations (originalFamilyHomologySequence a b h i)

/-- Original first-map monicity is retained through actual native sequence readout. -/
theorem ofFunctorHomologySequence_exact_mono_iff :
    (ofFunctorHomologySequence a b h i).Exact ∧ Mono (homologyMap (ofFunctorMap a) i) ↔
      (originalFamilyHomologySequence a b h i).Exact ∧
        Mono (whiskerRight a (homologyFunctor D c i)) :=
  ShortComplex.exact_and_mono_f_iff_of_iso (ofFunctorHomologySequenceIso a b h i)

/-- Original second-map epicity is retained through actual native sequence readout. -/
theorem ofFunctorHomologySequence_exact_epi_iff :
    (ofFunctorHomologySequence a b h i).Exact ∧ Epi (homologyMap (ofFunctorMap b) i) ↔
      (originalFamilyHomologySequence a b h i).Exact ∧
        Epi (whiskerRight b (homologyFunctor D c i)) :=
  ShortComplex.exact_and_epi_g_iff_of_iso (ofFunctorHomologySequenceIso a b h i)

end HomologicalComplex
