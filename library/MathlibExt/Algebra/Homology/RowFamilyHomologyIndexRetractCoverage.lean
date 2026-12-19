/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.FunctorCategory.IndexRetractCoverageIsomorphismReflection
public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.Algebra.Homology.ShortComplex.Retract
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Native short-row homology reflection through index retract coverage

For original short-complex families F,G:J→ShortComplex D, each actual
index retract j◁L(k) gives a native retract of the row coefficient map.
Native homologyFunctor sends it to the corresponding homology-arrow
retract. Thus covered homology components detect zero/mono/epi/Iso of
the family map, without an index-surjectivity or exact-functor premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uK vK uJ vJ uD vD

variable {K : Type uK} [Category.{vK} K] {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (L : K ⥤ J) (cover : ∀ j : J, ∃ k : K, Nonempty (Retract j (L.obj k)))
  {F G : J ⥤ ShortComplex D} (a : F ⟶ G)

include cover

/-- **Actual retract-covered row homology components detect zero of the family coefficient.**
For L,cover,F,G,a, the native natural homology map is zero exactly when
homologyMap a_Lk is zero for every selected k. Native homologyFunctor
supplies the actual original components and the index retract coverage
criterion reflects them to every original index object.

Source: derived here.
-/
theorem rowFamilyHomology_zero_iff_index_retract_covered :
    whiskerRight a (homologyFunctor D) = 0 ↔
      ∀ k : K, homologyMap (a.app (L.obj k)) = 0 :=
  natTrans_zero_iff_retract_covered_components L cover (whiskerRight a (homologyFunctor D))

/-- **Actual retract-covered homology monomorphisms earn monicity of the row family map.**
For the same original families, assume each homologyMap a_Lk is mono.
Native homologyFunctor and coefficient retract coverage make the full
natural homology map mono, retaining original row endpoints and maps.

Source: derived here.
-/
theorem rowFamilyHomology_mono_of_index_retract_covered
    (h : ∀ k : K, Mono (homologyMap (a.app (L.obj k)))) :
    Mono (whiskerRight a (homologyFunctor D)) :=
  natTrans_mono_of_retract_covered_components L cover (whiskerRight a (homologyFunctor D)) h

/-- **Actual retract-covered homology epimorphisms earn epicity of the row family map.**
For L,cover,F,G,a, epicity of every selected homologyMap a_Lk gives Epi
of the native family homology transformation. No global faithful or
surjective index restriction is required.

Source: derived here.
-/
theorem rowFamilyHomology_epi_of_index_retract_covered
    (h : ∀ k : K, Epi (homologyMap (a.app (L.obj k)))) :
    Epi (whiskerRight a (homologyFunctor D)) :=
  natTrans_epi_of_retract_covered_components L cover (whiskerRight a (homologyFunctor D)) h

/-- **Actual retract-covered homology isomorphisms earn invertibility of the row family map.**
For original F,G,a, invertibility at each selected homologyMap a_Lk
makes the natural family homology map invertible by native retract
stability. The actual row complexes and homology objects remain unchanged.

Source: derived here.
-/
theorem rowFamilyHomology_isIso_of_index_retract_covered
    (h : ∀ k : K, IsIso (homologyMap (a.app (L.obj k)))) :
    IsIso (whiskerRight a (homologyFunctor D)) :=
  natTrans_isIso_of_retract_covered_components L cover (whiskerRight a (homologyFunctor D)) h

end CategoryTheory.ShortComplex
