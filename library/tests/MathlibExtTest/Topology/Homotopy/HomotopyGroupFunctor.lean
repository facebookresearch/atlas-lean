/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.HomotopyGroupFunctor
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Tests of the pointed homotopy-group functors
-/

open CategoryTheory PointedTopCat HomotopyGroup

namespace MathlibExtTest.PointedHomotopyGroupFunctor

private abbrev Circle₁ := AddCircle (1 : ℝ)
private abbrev circle : PointedTopCat :=
  Under.mk (TopCat.ofHom (ContinuousMap.const PUnit ((0 : ℝ) : Circle₁)))

private abbrev double : circle ⟶ circle := Under.homMk
  (TopCat.ofHom (⟨fun x : Circle₁ ↦ x + x, continuous_id.add continuous_id⟩ : C(Circle₁, Circle₁)))
  (by ext t; exact (by simp : ((0 : ℝ) : Circle₁) + ((0 : ℝ) : Circle₁) = ((0 : ℝ) : Circle₁)))

private abbrev loop (k : ℤ) := AddCircle.zsmulLoop (1 : ℝ) 0 k
private abbrev windingClass (k : ℤ) : FundamentalGroup Circle₁ ((0 : ℝ) : Circle₁) :=
  FundamentalGroup.fromPath (.mk (loop k))

-- Doubling the circle sends the once-around loop to the twice-around loop.
private theorem double_winding : fundamentalGroupFunctor.map double (windingClass 1) =
    windingClass 2 := by
  change FundamentalGroup.mapOfEq double.right.hom (map_basepoint double) (windingClass 1) = _
  refine (FundamentalGroup.mapOfEq_apply (X := Circle₁) (Y := Circle₁)
    double.right.hom (map_basepoint double) (windingClass 1)).trans ?_
  apply CategoryTheory.End.ext
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  change loop 1 t + loop 1 t = loop 2 t
  rw [show loop 1 t = _ from AddCircle.zsmulLoop_apply 1 0 1 t,
    show loop 2 t = _ from AddCircle.zsmulLoop_apply 1 0 2 t]
  simp [two_zsmul]

-- The comparison is natural for a nonidentity map acting on a nontrivial group: its cubical
-- action takes the winding-one class to the winding-two class, not back to itself.
example : ∃ a b : (homotopyGroupFunctor 0).obj circle,
    a ≠ b ∧ (homotopyGroupFunctor 0).map double a = b := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := firstHomotopyGroupIsoFundamentalGroup.app circle
  refine ⟨e.inv (windingClass 1), e.inv (windingClass 2), ?_, ?_⟩
  · intro he
    have he' : windingClass 1 = windingClass 2 := e.symm.groupIsoToMulEquiv.injective he
    have hn := congrArg AddCircle.windingNumber he'
    simp only [windingClass, loop, AddCircle.windingNumber_zsmulLoop] at hn
    contradiction
  · have h := ConcreteCategory.congr_hom
      (firstHomotopyGroupIsoFundamentalGroup.inv.naturality double) (windingClass 1)
    exact h.symm.trans (congrArg e.inv double_winding)

-- Higher degrees work with abelian-group-valued morphisms, and forgetting the extra structure
-- computes the same composite as the group-valued functor.
example {X Y Z : PointedTopCat} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (x : (higherHomotopyGroupFunctor n).obj X) :
    ((higherHomotopyGroupFunctor n).map (f ≫ g)) x =
      (homotopyGroupFunctor (n + 1)).map g ((homotopyGroupFunctor (n + 1)).map f x) := by
  rw [Functor.map_comp]; rfl

end MathlibExtTest.PointedHomotopyGroupFunctor
