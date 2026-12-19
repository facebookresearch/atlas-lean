/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Filtration.LinearFullStepColimit

/-!
# Colimits after reindexing a full-step filtration

A linearly ordered reindexing that reaches a full step retains the original
colimit target. Its structure maps are the same original inclusions at the
reindexed cuts; no preservation-of-colimits premise is needed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v wI wJ

namespace CategoryTheory.Filtration

variable {C : Type u} [Category.{v} C]
  {I : Type wI} [LinearOrder I] {J : Type wJ} [LinearOrder J]
  (F : FilteredObject C I) (a : I) [IsIso (F.filtration.ι.app a)]
  (u : J ⥤ I) (j : J) (haj : a ≤ u.obj j)

/-- **Reached full step under reindexing.** The reindexed structure map at
$j$ is the original full inclusion at $u(j)$.

Source: derived here. -/
def reindexReachedFullStepIso :
    ((FilteredObject.reindexFunctor u).obj F).filtration.obj j ≅ F.X :=
  linearFullStepUpperIso F.filtration a (u.obj j) haj

/-- **Reindexed full-step colimit.** Reaching one original full step gives
the original target as the colimit of the complete reindexed diagram.

Source: derived here. -/
def reindexReachedFullStepIsColimit :
    IsColimit (linearFullStepCocone
      ((FilteredObject.reindexFunctor u).obj F).filtration) := by
  letI : IsIso (((FilteredObject.reindexFunctor u).obj F).filtration.ι.app j) := by
    change IsIso (reindexReachedFullStepIso F a u j haj).hom
    infer_instance
  exact linearFullStepCoconeIsColimit
    ((FilteredObject.reindexFunctor u).obj F).filtration j

/-- **Original reindexed inclusion.** The cocone map at $k$ is exactly the
original structure map at $u(k)$.

Source: derived here. -/
@[simp]
theorem reindexFullStepCocone_ι (k : J) :
    (linearFullStepCocone ((FilteredObject.reindexFunctor u).obj F).filtration).
        ι.app k = F.filtration.ι.app (u.obj k) := rfl

end CategoryTheory.Filtration
