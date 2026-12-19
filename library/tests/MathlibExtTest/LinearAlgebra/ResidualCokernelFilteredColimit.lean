/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelDiagramCoefficients
public import MathlibExtTest.LinearAlgebra.FilteredCompositionCokernelInteger
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Nonzero residual cokernels killed by a filtered diagram

Every object of this sequential diagram is the original nonzero integer
comparison cokernel. Every strict transition is zero, so all its original
witness classes become zero in the colimit. The pointwise quotient coforks
remain native cokernels, and the cokernel-colimit chart still applies.
Stagewise injective doubling likewise induces zero on this colimit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open FilteredCompositionIntegerDiagonal FilteredCompositionCokernelInteger

namespace ResidualCokernelFilteredColimit

/-- A sequential diagram keeps an object but sends every strict transition to zero. -/
def zeroTransitionFunctor (Q : ModuleCat ℤ) : ℕ ⥤ ModuleCat ℤ where
  obj _ := Q
  map {n m} _ := if n = m then 𝟙 Q else 0
  map_id n := by simp
  map_comp {n m k} f g := by
    change (if n = k then 𝟙 Q else 0) =
      (if n = m then 𝟙 Q else 0) ≫ (if m = k then 𝟙 Q else 0)
    by_cases hnm : n = m
    · subst m
      simp
    by_cases hmk : m = k
    · subst k
      simp
    have hnk : n ≠ k := by
      intro h
      subst k
      exact hnm (le_antisymm (leOfHom f) (leOfHom g))
    simp [hnm, hmk, hnk]

abbrev Source := ModuleCat.of ℤ (first.StrictnessObstruction sourceFiltration diagonal)
abbrev Target := ModuleCat.of ℤ
  ((second.comp first).StrictnessObstruction sourceFiltration targetFiltration)

/-- The source sequential diagram uses the original comparison source. -/
def sourceDiagram : ℕ ⥤ ModuleCat ℤ := zeroTransitionFunctor Source

/-- The target sequential diagram uses the original composite obstruction. -/
def targetDiagram : ℕ ⥤ ModuleCat ℤ := zeroTransitionFunctor Target

/-- Every quotient object is the original nonzero chosen cokernel. -/
def quotientDiagram : ℕ ⥤ ModuleCat ℤ := zeroTransitionFunctor chosenCokernel

/-- The original comparison commutes with all zero or identity transition maps. -/
def comparisonNatTrans : sourceDiagram ⟶ targetDiagram where
  app _ := comparison
  naturality {n m} f := by
    change (if n = m then 𝟙 Source else 0) ≫ comparison =
      comparison ≫ (if n = m then 𝟙 Target else 0)
    by_cases h : n = m <;> simp [h]

/-- The original cokernel projection has the same transition compatibility. -/
def projectionNatTrans : targetDiagram ⟶ quotientDiagram where
  app _ := cokernel.π comparison
  naturality {n m} f := by
    change (if n = m then 𝟙 Target else 0) ≫ cokernel.π comparison =
      cokernel.π comparison ≫ (if n = m then 𝟙 chosenCokernel else 0)
    by_cases h : n = m <;> simp [h]

/-- The sequential diagram consists of the original cokernel coforks. -/
def quotientCofork : CokernelCofork comparisonNatTrans :=
  CokernelCofork.ofπ projectionNatTrans (by
    apply NatTrans.ext
    funext n
    exact cokernel.condition comparison)

/-- Each pointwise cofork is colimiting despite the strict transitions being zero. -/
def quotientCoforkIsColimit (n : ℕ) :
    IsColimit (quotientCofork.map ((evaluation ℕ (ModuleCat ℤ)).obj n)) := by
  simpa only [quotientCofork, CokernelCofork.map, comparisonNatTrans,
    projectionNatTrans] using cokernelIsCokernel comparison

/-- The cokernel of the sequential comparison on colimits is the quotient-diagram colimit. -/
def filteredChart : cokernel (colim.map comparisonNatTrans) ≅ colimit quotientDiagram :=
  CokernelDiagram.colimitPointIso quotientCofork quotientCoforkIsColimit

/-- Each object has a zero map to its successor, so each colimit leg is zero. -/
theorem zeroTransition_colimit_ι (Q : ModuleCat ℤ) (n : ℕ) :
    colimit.ι (zeroTransitionFunctor Q) n = 0 := by
  have h := colimit.w (zeroTransitionFunctor Q) (homOfLE (Nat.le_succ n))
  change (if n = n + 1 then 𝟙 Q else 0) ≫
    colimit.ι (zeroTransitionFunctor Q) (n + 1) =
      colimit.ι (zeroTransitionFunctor Q) n at h
  simpa [Nat.ne_of_lt (Nat.lt_succ_self n)] using h.symm

/-- The universal property makes the colimit of this sequential diagram a zero object. -/
theorem zeroTransition_colimit_isZero (Q : ModuleCat ℤ) :
    IsZero (colimit (zeroTransitionFunctor Q)) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply colimit.hom_ext
  intro n
  rw [zeroTransition_colimit_ι]
  simp

/-- The original integer witness shows that every quotient object is nonzero. -/
theorem quotientDiagram_not_isZero (n : ℕ) : ¬IsZero (quotientDiagram.obj n) := by
  intro h
  have hi : (𝟙 chosenCokernel) = 0 := h.eq_zero_of_src _
  have hv := congrArg (fun f => f chosenWitness) hi
  apply chosenWitness_ne_zero
  simpa using hv

/-- The sequential quotient colimit is zero although each of its objects is nonzero. -/
theorem quotientDiagram_colimit_isZero : IsZero (colimit quotientDiagram) :=
  zeroTransition_colimit_isZero chosenCokernel

/-- Every original chosen-cokernel witness gives a class in the sequential colimit. -/
def witness (n : ℕ) : colimit quotientDiagram := colimit.ι quotientDiagram n chosenWitness

/-- Every one of those classes is killed by the strict transition maps. -/
theorem witness_zero (n : ℕ) : witness n = 0 := by
  simp [witness, quotientDiagram, zeroTransition_colimit_ι]

/-- The chosen cokernel of the colimit comparison also vanishes by the derived chart. -/
theorem colimitComparison_cokernel_isZero : IsZero (cokernel (colim.map comparisonNatTrans)) :=
  quotientDiagram_colimit_isZero.of_iso filteredChart

/-- Original doubling defines an endomorphism of the sequential quotient diagram. -/
def doublingNatTrans : quotientDiagram ⟶ quotientDiagram where
  app _ := ModuleCat.ofHom chosenDouble
  naturality {n m} f := by
    change (if n = m then 𝟙 chosenCokernel else 0) ≫ ModuleCat.ofHom chosenDouble =
      ModuleCat.ofHom chosenDouble ≫ (if n = m then 𝟙 chosenCokernel else 0)
    by_cases h : n = m <;> simp [h]

/-- Doubling is injective on every original quotient object. -/
theorem doublingNatTrans_pointwise_injective (n : ℕ) :
    Function.Injective (doublingNatTrans.app n) :=
  chosenDouble_injective

/-- The induced colimit coefficient map is zero because the colimit is zero. -/
theorem colimit_doubling_zero : colim.map doublingNatTrans = 0 :=
  quotientDiagram_colimit_isZero.eq_zero_of_src _

/-- The quotient-colimit chart keeps the comparison's projection equation. -/
theorem filteredChart_π :
    cokernel.π (colim.map comparisonNatTrans) ≫ filteredChart.hom =
      colim.map projectionNatTrans :=
  CokernelDiagram.π_colimitPointIso_hom quotientCofork quotientCoforkIsColimit

end ResidualCokernelFilteredColimit
