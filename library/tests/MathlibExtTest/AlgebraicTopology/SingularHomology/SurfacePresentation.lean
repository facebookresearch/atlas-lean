/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.SurfacePresentation
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.GroupTheory.Subgroup.Centralizer

open CategoryTheory SurfacePresentation MathlibExt.Topology.HurewiczWanted.Topology.Hurewicz
open scoped commutatorElement

noncomputable section

namespace SurfaceHomologyTest

private abbrev rel : FreeGroup (Fin 1 × Bool) := ((List.finRange 1).map fun i =>
  ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆).prod
private abbrev G := orientableSurfaceGroup 1
private abbrev a : G := PresentedGroup.of (0, false)
private abbrev b : G := PresentedGroup.of (0, true)

private lemma generators_commute : Commute a b := by
  have hr := PresentedGroup.one_of_mem (rels := {rel}) (Set.mem_singleton _)
  rw [rel, ← List.ofFn_eq_map, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, map_commutatorElement] at hr
  exact commutatorElement_eq_one_iff_commute.mp hr

private instance : IsMulCommutative G := by
  let S := Set.range (PresentedGroup.of : Fin 1 × Bool → G)
  have hc : S.Pairwise Commute := by
    rintro _ ⟨⟨i, u⟩, rfl⟩ _ ⟨⟨j, v⟩, rfl⟩ _
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    cases u <;> cases v
    · apply Commute.refl
    · exact generators_commute
    · exact generators_commute.symm
    · apply Commute.refl
  have hh := Subgroup.isMulCommutative_closure hc
  rw [show Subgroup.closure S = ⊤ from PresentedGroup.closure_range_of _] at hh
  exact Subgroup.topEquiv.isMulCommutative.mp hh

private abbrev P := Multiplicative ℤ × Multiplicative ℤ
private def axesPair : Multiplicative (Fin 1 × Bool → ℤ) ≃* P where
  toFun v := (Multiplicative.ofAdd (v.toAdd (0, false)), Multiplicative.ofAdd (v.toAdd (0, true)))
  invFun z := Multiplicative.ofAdd (fun p => if p.2 then z.2.toAdd else z.1.toAdd)
  left_inv v := by
    apply Multiplicative.toAdd.injective; funext ⟨i, u⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _; cases u <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

open scoped IsMulCommutative in
private def torusPresentation : G ≃* P := by
  exact Group.Abelianization.equivOfComm.trans
    ((AddEquiv.toMultiplicativeRight (orientableAb 1)).trans axesPair)

private abbrev C := AddCircle (1 : ℝ)
private abbrev T := C × C
private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

-- The two projections of actual torus loops and the product path construction are inverse.
private def piTorus (x : T) : FundamentalGroup T x ≃* P := by
  let e : FundamentalGroup T x ≃* FundamentalGroup C x.1 × FundamentalGroup C x.2 :=
    { toFun := fun p => (End.of (Path.Homotopic.projLeft p.asHom),
        End.of (Path.Homotopic.projRight p.asHom))
      invFun := fun z => End.of (Path.Homotopic.prod z.1.asHom z.2.asHom)
      left_inv := fun p => congrArg End.of (Path.Homotopic.prod_projLeft_projRight p.asHom)
      right_inv := fun ⟨p, q⟩ => Prod.ext
        (congrArg End.of (Path.Homotopic.projLeft_prod p.asHom q.asHom))
        (congrArg End.of (Path.Homotopic.projRight_prod p.asHom q.asHom))
      map_mul' := fun p q => by
        apply Prod.ext
        · exact (FundamentalGroup.map ContinuousMap.fst x).map_mul p q
        · exact (FundamentalGroup.map ContinuousMap.snd x).map_mul p q }
  exact e.trans ((AddCircle.windingNumberIso x.1).prodCongr (AddCircle.windingNumberIso x.2))

-- No presentation assumption in the client: H₁ of the actual product of two circles, at
-- every basepoint, is the free abelian group of rank two.
example (x : T) : Nonempty ((IntegralHomology 1 T : Type) ≃+ ℤ × ℤ) := by
  let p := (piTorus x).trans torusPresentation.symm
  obtain ⟨e⟩ := (integralH1_surface x 1).1 p
  exact ⟨e.trans ((MulEquiv.toAdditiveRight axesPair).trans
    (AddEquiv.prodAdditive _ _))⟩

-- No compatibility with basepoints: even in a homotopy equivalent space, a three-crosscap
-- presentation is impossible, although the free ranks of the two abelianizations coincide.
example {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] (x : T) (y : Y)
    (e : ContinuousMap.HomotopyEquiv T Y) :
    ¬ Nonempty (FundamentalGroup Y y ≃* nonorientableSurfaceGroup 3) := by
  rintro ⟨q⟩
  let p := (piTorus x).trans torusPresentation.symm
  exact (type_of_homotopyEquiv x y e 1 2).2.2 p q

end SurfaceHomologyTest
