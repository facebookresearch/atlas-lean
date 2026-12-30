/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CohomologicalCoupleDerivedJ

/-!
# The actual first successor page

The native cycle and cokernel characteristics prove that derived j followed
by derived k is zero. The successor page is then built from those actual
maps; its graded objects are the current page's native homology objects.
The full derived exactness and iteration are separate proof obligations.
-/

@[expose] public noncomputable section

namespace CategoryTheory.CohomologicalCouple

open CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]

lemma Stage.nextJUnshifted_nextK_zero {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.nextJUnshifted x ≫ S.nextK ((x + s) + a) = 0 := by
  let y := (x + s) + a
  let z := (ComplexShape.up' a).next y
  let P := S.page.sc y
  let R := S.row x
  let T := S.row y
  let f : S.D (x + s) ⟶ S.page.X y := S.j (x + s)
  have hf : f ≫ S.page.d y z = 0 :=
    HomologicalComplex.ofSquareZeroFactorizations_j_comp_d a S.E S.D S.k S.j S.j_k (x + s) z
  let l : S.D (x + s) ⟶ P.cycles := S.page.liftCycles f z rfl hf
  let c : P.cycles ⟶ S.page.X y := S.page.iCycles y
  have hl : l ≫ c = f := by
    change S.page.liftCycles f z rfl hf ≫ S.page.iCycles y = f
    exact S.page.liftCycles_i f z rfl hf
  let b : S.D (x + s) ⟶ R.cycles := R.toCycles
  let j' : R.cycles ⟶ P.homology := S.nextJUnshifted x
  let k' : P.homology ⟶ T.cycles := S.nextK y
  let i : T.cycles ⟶ S.D y := T.iCycles
  let k : S.page.X y ⟶ S.D y := S.k y
  have hJ : b ≫ j' = l ≫ P.homologyπ := S.toCycles_nextJUnshifted x
  have hK : P.homologyπ ≫ k' ≫ i = c ≫ k := S.nextK_characteristic y
  have hk : f ≫ k = 0 := S.j_k (x + s)
  have hTail : l ≫ P.homologyπ ≫ k' ≫ i = 0 :=
    Eq.trans (congrArg (fun g => l ≫ g) hK)
      (Eq.trans (Category.assoc l c k).symm
        (Eq.trans (congrArg (fun g => g ≫ k) hl) hk))
  have hAssoc : (b ≫ (j' ≫ k')) ≫ i = (b ≫ j') ≫ k' ≫ i :=
    Eq.trans (congrArg (fun g => g ≫ i) (Category.assoc b j' k').symm)
      (Category.assoc (b ≫ j') k' i)
  have hComp : (b ≫ (j' ≫ k')) ≫ i = 0 :=
    Eq.trans hAssoc (Eq.trans (congrArg (fun g => g ≫ k' ≫ i) hJ)
      (Eq.trans (Category.assoc l P.homologyπ (k' ≫ i)) hTail))
  have hz : (b ≫ (0 : R.cycles ⟶ T.cycles)) ≫ i = 0 :=
    Eq.trans (congrArg (fun g => g ≫ i) Limits.comp_zero) Limits.zero_comp
  letI : Epi R.toCycles := (S.row_exact x).epi_toCycles
  apply (cancel_epi R.toCycles).1
  apply (cancel_mono T.iCycles).1
  change (b ≫ (j' ≫ k')) ≫ i = (b ≫ (0 : R.cycles ⟶ T.cycles)) ≫ i
  exact Eq.trans hComp hz.symm

private lemma indexMap_transport {κ : Type*} {E D : κ → C}
    (f : ∀ x, E x ⟶ D x) {x y : κ} (h : x = y) :
    eqToHom (congrArg E h) ≫ f y = f x ≫ eqToHom (congrArg D h) := by
  cases h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

lemma Stage.nextJ_nextK_zero {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.nextJ x ≫ S.nextK (x + (a + s)) = 0 := by
  unfold Stage.nextJ
  rw [Category.assoc,
    indexMap_transport S.nextK ((add_right_comm x s a).trans (add_assoc x a s)),
    ← Category.assoc, Stage.nextJUnshifted_nextK_zero, Limits.zero_comp]

/-- The proved derived factorization builds an actual successor page. -/
noncomputable def Stage.nextPage {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) :
    HomologicalComplex C (ComplexShape.up' (a + s)) :=
  HomologicalComplex.ofSquareZeroFactorizations (a + s)
    S.nextE S.nextD S.nextK S.nextJ S.nextJ_nextK_zero

/-- The successor objects are the actual native current-page homology objects. -/
noncomputable def Stage.pageHomologyIsoNextPage {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.page.homology x ≅ S.nextPage.X x :=
  Iso.refl _

end CategoryTheory.CohomologicalCouple
