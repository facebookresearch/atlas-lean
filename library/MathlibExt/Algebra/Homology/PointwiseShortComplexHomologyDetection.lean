/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Native evaluation detects original short-complex homology and exactness

Evaluation of a functor category is natively exact. Its existing local
homology comparison therefore identifies each actual evaluated homology
map with the corresponding original component. Native naturality and
cancellation prove zero-map detection; identity maps give object and
exactness detection. No pointwise comparison or exact row is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S T : ShortComplex (J ⥤ D)}

/-- Native exact evaluation detects zero of the actual original homology morphism. -/
theorem homologyMap_eq_zero_iff_evaluations (a : S ⟶ T) :
    homologyMap a = 0 ↔
      ∀ j : J, homologyMap (((evaluation J D).obj j).mapShortComplex.map a) = 0 := by
  constructor
  · intro h j
    let E := (evaluation J D).obj j
    have hn := mapHomologyIso_hom_naturality a E
    apply (cancel_mono (T.mapHomologyIso E).hom).mp
    exact hn.trans (by rw [h, E.map_zero, comp_zero, zero_comp])
  · intro h
    apply NatTrans.ext
    funext j
    let E := (evaluation J D).obj j
    have hn := mapHomologyIso_hom_naturality a E
    change E.map (homologyMap a) = E.map (0 : S.homology ⟶ T.homology)
    apply (cancel_epi (S.mapHomologyIso E).hom).mp
    exact hn.symm.trans (by rw [h j, zero_comp, E.map_zero, comp_zero])

/-- Native exact evaluation detects the original zero homology object of a diagram row. -/
theorem isZero_homology_iff_evaluations (S : ShortComplex (J ⥤ D)) :
    IsZero S.homology ↔ ∀ j : J, IsZero (S.map ((evaluation J D).obj j)).homology := by
  constructor
  · intro h j
    apply (IsZero.iff_id_eq_zero _).mpr
    have hm : homologyMap (𝟙 S) = 0 := by
      simpa only [homologyMap_id] using h.eq_of_src (𝟙 S.homology) 0
    have hj := (homologyMap_eq_zero_iff_evaluations (𝟙 S)).mp hm j
    simpa only [Functor.map_id, homologyMap_id] using hj
  · intro h
    apply (IsZero.iff_id_eq_zero _).mpr
    have hm : homologyMap (𝟙 S) = 0 :=
      (homologyMap_eq_zero_iff_evaluations (𝟙 S)).mpr (by
        intro j
        simpa only [Functor.map_id, homologyMap_id] using
          (h j).eq_of_src (𝟙 (S.map ((evaluation J D).obj j)).homology) 0)
    simpa only [homologyMap_id] using hm

/-- Original diagram-row exactness is detected by actual native evaluated rows. -/
theorem exact_iff_evaluations (S : ShortComplex (J ⥤ D)) :
    S.Exact ↔ ∀ j : J, (S.map ((evaluation J D).obj j)).Exact :=
  (exact_iff_isZero_homology S).trans
    ((isZero_homology_iff_evaluations S).trans
      (forall_congr' (fun j => (exact_iff_isZero_homology
        (S.map ((evaluation J D).obj j))).symm)))

end CategoryTheory.ShortComplex
