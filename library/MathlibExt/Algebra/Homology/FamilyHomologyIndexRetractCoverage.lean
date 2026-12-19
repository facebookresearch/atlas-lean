/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.FunctorCategory.IndexRetractCoverageIsomorphismReflection
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Homology reflection under actual retract coverage of index objects

For original functors F,G:J→HomologicalComplex D c and a natural map a,
apply the native degree-i homology functor. If each j is an actual retract
of a selected L(k), the covered homology components detect zero, mono,
epi and invertibility of this natural homology map. The complex shape and
all differentials remain original, with no index-object surjectivity or
comparison-model premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace HomologicalComplex

universe uK vK uJ vJ uD vD uI

variable {K : Type uK} [Category.{vK} K] {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}
  (L : K ⥤ J) (cover : ∀ j : J, ∃ k : K, Nonempty (Retract j (L.obj k)))
  {F G : J ⥤ HomologicalComplex D c} (a : F ⟶ G) (i : ι)

include cover

/-- **Actual retract-covered evaluations detect zero of the native family homology map.**
For L,cover,F,G,a and degree i as above, the natural map H_i(a) is zero
exactly when H_i(a_Lk) is zero for every selected k. Native homologyFunctor
supplies its actual components, and the index retract coverage theorem
recovers every original j component without assuming a homology chart Iso.

Source: derived here.
-/
theorem familyHomology_zero_iff_index_retract_covered :
    whiskerRight a (homologyFunctor D c i) = 0 ↔
      ∀ k : K, homologyMap (a.app (L.obj k)) i = 0 := by
  exact natTrans_zero_iff_retract_covered_components L cover
    (whiskerRight a (homologyFunctor D c i))

/-- **Actual retract-covered homology monomorphisms earn monicity of the family map.**
For the same original F,G,a and degree i, suppose every H_i(a_Lk) is mono.
Applying the native homology functor gives a natural transformation whose
covered components are exactly those maps. Native retract coverage earns
Mono of the full family homology map without a faithful restriction premise.

Source: derived here.
-/
theorem familyHomology_mono_of_index_retract_covered
    (h : ∀ k : K, Mono (homologyMap (a.app (L.obj k)) i)) :
    Mono (whiskerRight a (homologyFunctor D c i)) := by
  exact natTrans_mono_of_retract_covered_components L cover
    (whiskerRight a (homologyFunctor D c i)) h

/-- **Actual retract-covered homology epimorphisms earn epicity of the family map.**
For L,cover,F,G,a,i, suppose every H_i(a_Lk) is epi. The native homology
functor and retract coverage give Epi of H_i(a), retaining original source
and target homology objects and requiring no index-surjectivity hypothesis.

Source: derived here.
-/
theorem familyHomology_epi_of_index_retract_covered
    (h : ∀ k : K, Epi (homologyMap (a.app (L.obj k)) i)) :
    Epi (whiskerRight a (homologyFunctor D c i)) := by
  exact natTrans_epi_of_retract_covered_components L cover
    (whiskerRight a (homologyFunctor D c i)) h

/-- **Actual retract-covered homology isomorphisms earn invertibility of the family map.**
For the original family map a and degree i, assume all H_i(a_Lk) are
invertible. Native homologyFunctor keeps their actual components, and
isomorphism stability under the index retracts makes H_i(a) invertible.
No expected isomorphism of family homology is supplied as a premise.

Source: derived here.
-/
theorem familyHomology_isIso_of_index_retract_covered
    (h : ∀ k : K, IsIso (homologyMap (a.app (L.obj k)) i)) :
    IsIso (whiskerRight a (homologyFunctor D c i)) := by
  exact natTrans_isIso_of_retract_covered_components L cover
    (whiskerRight a (homologyFunctor D c i)) h

end HomologicalComplex
