/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CohomologicalCoupleStage

/-!
# The actual derived k map of an exact-couple stage

The cycle inclusion followed by the original k map lifts into the original
exact row's cycle object. Every incoming page boundary maps to zero, so the
native homology cokernel gives the descended k map and its characteristic.
-/

@[expose] public noncomputable section

namespace CategoryTheory.CohomologicalCouple

open CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- The page-cycle k map lifts into the actual next couple object. -/
noncomputable def Stage.nextKCycles {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.page.cycles x ⟶ S.nextD x :=
  (S.row x).liftCycles (S.page.iCycles x ≫ S.k x) (by
    let ι : S.page.cycles x ⟶ S.E x := S.page.iCycles x
    change (ι ≫ S.k x) ≫ S.j x = 0
    have hd : S.page.d x (x + a) = S.k x ≫ S.j x :=
      HomologicalComplex.ofSquareZeroFactorizations_d_step a S.E S.D S.k S.j S.j_k x
    have hz : ι ≫ S.page.d x (x + a) = 0 :=
      HomologicalComplex.iCycles_d (K := S.page) (i := x) (j := x + a)
    exact Eq.trans (Category.assoc ι (S.k x) (S.j x))
      (Eq.trans (congrArg (fun f : S.E x ⟶ S.E (x + a) => ι ≫ f) hd.symm) hz))

lemma Stage.nextKCycles_i {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.nextKCycles x ≫ (S.row x).iCycles = S.page.iCycles x ≫ S.k x := by
  unfold Stage.nextKCycles
  exact (S.row x).liftCycles_i (S.page.iCycles x ≫ S.k x) _

/-- Every actual incoming page boundary is killed by the lifted k map. -/
lemma Stage.nextKCycles_boundary {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    (S.page.sc x).toCycles ≫ S.nextKCycles x = 0 := by
  let P := S.page.sc x
  let R := S.row x
  let b : P.X₁ ⟶ P.cycles := P.toCycles
  let z : P.cycles ⟶ R.cycles := S.nextKCycles x
  let ι : P.cycles ⟶ S.E x := P.iCycles
  let e : R.cycles ⟶ S.D x := R.iCycles
  let k := S.k x
  have hzi : z ≫ e = ι ≫ k := S.nextKCycles_i x
  have hbi : b ≫ ι = P.f := P.toCycles_i
  have hd : P.f ≫ k = 0 := HomologicalComplex.ofSquareZeroFactorizations_d_comp_k
    a S.E S.D S.k S.j S.j_k ((ComplexShape.up' a).prev x) x
  have hz : (0 : P.X₁ ⟶ R.cycles) ≫ e = 0 := Limits.zero_comp
  apply (cancel_mono R.iCycles).1
  change (b ≫ z) ≫ e = (0 : P.X₁ ⟶ R.cycles) ≫ e
  exact Eq.trans (Category.assoc b z e)
    (Eq.trans (congrArg (fun f => b ≫ f) hzi)
      (Eq.trans (Category.assoc b ι k).symm
        (Eq.trans (congrArg (fun f => f ≫ k) hbi) (Eq.trans hd hz.symm))))

/-- The native homology cokernel earns the descended derived k map. -/
noncomputable def Stage.nextK {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.nextE x ⟶ S.nextD x :=
  (S.page.sc x).descHomology (S.nextKCycles x) (S.nextKCycles_boundary x)

lemma Stage.homologyπ_nextK {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    (S.page.sc x).homologyπ ≫ S.nextK x = S.nextKCycles x := by
  unfold Stage.nextK
  exact (S.page.sc x).π_descHomology _ _

/-- The descended map has the original cycle-k characteristic. -/
lemma Stage.nextK_characteristic {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    (S.page.sc x).homologyπ ≫ S.nextK x ≫ (S.row x).iCycles =
      S.page.iCycles x ≫ S.k x := by
  let P := S.page.sc x
  let R := S.row x
  let k : P.homology ⟶ R.cycles := S.nextK x
  let e : R.cycles ⟶ S.D x := R.iCycles
  let z : P.cycles ⟶ R.cycles := S.nextKCycles x
  change P.homologyπ ≫ k ≫ e = S.page.iCycles x ≫ S.k x
  have hπ : P.homologyπ ≫ k = z := S.homologyπ_nextK x
  have hi : z ≫ e = S.page.iCycles x ≫ S.k x := S.nextKCycles_i x
  exact Eq.trans (Category.assoc P.homologyπ k e).symm
    (Eq.trans (congrArg (fun f : P.cycles ⟶ R.cycles => f ≫ e) hπ) hi)

end CategoryTheory.CohomologicalCouple
