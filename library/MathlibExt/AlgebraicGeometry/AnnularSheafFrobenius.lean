/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EqualCharacteristicFFSheafModels
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Frobenius on the equal-characteristic annular sheaf

The rational presentations index a basis, with morphisms for all inclusions of their opens.
The comparison for the pushforward identifies its values on this basis with the rings of the
Frobenius charts. The chart maps then extend uniquely by the sheaf property of the pushforward.
-/

set_option autoImplicit false

namespace WantedExt.AlgebraicGeometry.EqualCharacteristicFFModels

open CategoryTheory CategoryTheory.Functor Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.EqualCharacteristicCoefficientModels
open MathlibExt.AlgebraicGeometry.EqualCharacteristicFFRingModels
open MathlibExt.AlgebraicGeometry.EqualCharacteristicFFSheafModels

/-- Frobenius on the structure sheaf of the annulus: for a prime $p$, a finite field $k$ of
characteristic $p$ with $\#k = p^f$ (`C`) and a perfectoid base `S` (a characteristic-$p$ perfectoid
pair $(R, R^+)$ with $R^+$ a perfect $k$-algebra and a pseudo-uniformizer $\varpi \in R^+$), with
restriction maps `D`, point Frobenius `F`, structure sheaf `O` and chart Frobenius `A` on the
annulus $Y_S$ (the points of $\operatorname{Spa} R^+[[t]]$ at which $t$ and $\varpi$ do not vanish),
a morphism from `O` to its pushforward along `F` that, on every rational open, is the chart
Frobenius of `A` under the identification of sections with the completed rational chart rings. -/
public noncomputable def annularSheafFrobenius
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Fintype k]
    (C : ResidueData p k) (S : Base p k C) [D : RationalRestrictions p k C S]
    (F : FrobeniusPoints p k C S) (O : PeriodSheaf p k C S)
    (A : FrobeniusCharts p k C S F) : SheafFrobenius p k C S F O A := by
  let B := rationalOpens p k C S
  have full : B.Full := ⟨fun f ↦ ⟨homOfLE (leOfHom f), Subsingleton.elim _ _⟩⟩
  have dense : B.IsCoverDense (Opens.grothendieckTopology (ySpace p k C S)) := by
    apply (TopCat.Opens.coverDense_iff_isBasis B).mpr
    rw [Opens.isBasis_iff_nbhd]
    intro U y hy
    obtain ⟨P, hP, hU⟩ := D.basis U y hy
    exact ⟨P.openSet, ⟨P, rfl⟩, hP, hU⟩
  let φ := frobeniusMap p k C S F
  let pushed := (TopCat.Sheaf.pushforward CommRingCat φ).obj O.sheaf
  let opensIso : A.chart ⋙ B ≅ B ⋙ Opens.map φ :=
    NatIso.ofComponents (fun P ↦ eqToIso (A.opens P)) (fun _ ↦ Subsingleton.elim _ _)
  let comparison : B.op ⋙ pushed.obj ≅ A.chart.op ⋙ rationalRings p k C S :=
    isoWhiskerRight (NatIso.op opensIso) O.sheaf.obj ≪≫
      isoWhiskerLeft A.chart.op O.rationalComparison
  let charts : rationalRings p k C S ⟶ A.chart.op ⋙ rationalRings p k C S :=
    { app := fun P ↦ CommRingCat.ofHom (A.map P.unop)
      naturality := fun _ _ f ↦ congrArg CommRingCat.ofHom (A.naturality (leOfHom f.unop)) }
  let α : B.op ⋙ O.sheaf.obj ⟶ B.op ⋙ pushed.obj :=
    (O.rationalComparison.hom ≫ charts) ≫ comparison.inv
  let g := Functor.IsCoverDense.sheafHom (G := B) (ℱ' := pushed) α
  refine ⟨⟨g⟩, fun P ↦ ?_⟩
  have h : whiskerLeft B.op g ≫ comparison.hom = O.rationalComparison.hom ≫ charts := by
    rw [show whiskerLeft B.op g = α from Functor.IsCoverDense.sheafHom_restrict_eq
      (G := B) (ℱ' := pushed) α]
    simp only [α, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congr_app h (op P)

end WantedExt.AlgebraicGeometry.EqualCharacteristicFFModels
