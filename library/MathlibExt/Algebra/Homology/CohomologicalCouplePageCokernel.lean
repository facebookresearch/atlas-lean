/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CohomologicalCoupleStage

/-!
# Cokernel descriptions at zero D terms of exact-couple pages

At a page degree with zero D term, the incoming exact-couple map exhibits
the page object as the cokernel of the preceding inclusion. We retain the
target-index transport in the projection law.
-/

@[expose] public noncomputable section

namespace CategoryTheory.CohomologicalCouple.Stage

open CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {κ : Type*} [AddCommGroup κ] {s a : κ} (S : Stage (C := C) s a)

/-- The original map `j`, indexed by its target page degree. -/
def jUp (x : κ) : S.D (x - a) ⟶ S.E x :=
  S.j (x - a) ≫ eqToHom (congrArg S.E (sub_add_cancel x a))

@[reassoc]
lemma iUp_jUp (x : κ) : S.iUp (x - a) ≫ S.jUp x = 0 := by
  unfold jUp
  rw [← Category.assoc, S.iUp_j, zero_comp]

/-- At a zero D term, `jUp` is the cokernel projection for the preceding inclusion. -/
def jUpIsCokernelOfIsZeroD (x : κ) (h : IsZero (S.D x)) :
    IsColimit (CokernelCofork.ofπ (S.jUp x) (S.iUp_jUp x)) := by
  let y := x - a
  have hy : y + a = x := sub_add_cancel x a
  have hShift : IsZero (S.D (y + a)) :=
    Eq.mp (congrArg (fun z : κ => IsZero (S.D z)) hy.symm) h
  have hk : S.k (y + a) = 0 := hShift.eq_of_tgt _ _
  let R := S.row y
  have hR : R.Exact := S.row_exact y
  letI : Epi R.g := (S.exact_j_k y).epi_f hk
  let source : CokernelCofork (S.iUp y) := CokernelCofork.ofπ (S.j y) (S.iUp_j y)
  let target : CokernelCofork (S.iUp y) := CokernelCofork.ofπ (S.jUp x) (S.iUp_jUp x)
  have hSource : IsColimit source := by
    change IsColimit (CokernelCofork.ofπ R.g R.zero)
    exact hR.gIsCokernel
  let e : source ≅ target := Cofork.ext (eqToIso (congrArg S.E hy)) rfl
  exact IsColimit.ofIsoColimit hSource e

/-- At a zero D term, the page object is canonically the cokernel of the preceding inclusion. -/
def pageIsoCokernelOfIsZeroD (x : κ) (h : IsZero (S.D x)) :
    S.E x ≅ cokernel (S.iUp (x - a)) := by
  let f := S.iUp (x - a)
  let source : CokernelCofork f := CokernelCofork.ofπ (S.jUp x) (S.iUp_jUp x)
  let target : CokernelCofork f := CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)
  let hSource : IsColimit source := S.jUpIsCokernelOfIsZeroD x h
  let hTarget : IsColimit target := cokernelIsCokernel f
  let e : source.pt ≅ target.pt := IsColimit.coconePointUniqueUpToIso hSource hTarget
  exact e

/-- The page comparison sends the original incoming map to the chosen cokernel projection. -/
@[reassoc]
lemma jUp_comp_pageIsoCokernelOfIsZeroD_hom (x : κ) (h : IsZero (S.D x)) :
    S.jUp x ≫ (S.pageIsoCokernelOfIsZeroD x h).hom = cokernel.π (S.iUp (x - a)) := by
  let f := S.iUp (x - a)
  let source : CokernelCofork f := CokernelCofork.ofπ (S.jUp x) (S.iUp_jUp x)
  let target : CokernelCofork f := CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)
  let hSource : IsColimit source := S.jUpIsCokernelOfIsZeroD x h
  let hTarget : IsColimit target := cokernelIsCokernel f
  let e : source.pt ≅ target.pt := IsColimit.coconePointUniqueUpToIso hSource hTarget
  have hπ : source.π ≫ e.hom = target.π :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hSource hTarget WalkingParallelPair.one
  exact hπ

end CategoryTheory.CohomologicalCouple.Stage
