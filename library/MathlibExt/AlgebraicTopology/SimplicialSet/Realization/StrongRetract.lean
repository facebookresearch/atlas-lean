/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.FibrationPullback
public import MathlibExt.Topology.Homotopy.MappingPathFibration
public import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.AnodyneBasePullback
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Maps of simplicial sets lifting against Hurewicz fibrations

A map of simplicial sets whose realization lifts against all Hurewicz fibrations realizes to the
inclusion of a strong deformation retract.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MorphismProperty Opposite TopCat
open scoped Simplicial

namespace SSet

/-- The continuous map `a : Z ⟶ Z'` is the inclusion of a strong deformation retract: it has a
retraction `r`, and there is a homotopy from the identity of `Z'` to `r ≫ a` which is constant on
the image of `a`. -/
def IsStrongRetract {Z Z' : TopCat.{u}} (a : Z ⟶ Z') : Prop :=
  ∃ (r : Z' ⟶ Z) (D : (ContinuousMap.id Z').Homotopy (a.hom.comp r.hom)),
    (∀ z, r (a z) = z) ∧ ∀ t z, D (t, a z) = a z

/-- The continuous map `q : E ⟶ B` is a Hurewicz fibration: homotopies in `B` with any space of
parameters lift to `E` with a prescribed start. -/
def IsHurewicz {E B : TopCat.{u}} (q : E ⟶ B) : Prop :=
  ∀ W : TopCat.{u}, HasLiftingProperty (TopCat.ι₀ (X := W)) q

/-- The class of the maps of simplicial sets which are the singular simplicial maps of Hurewicz
fibrations. -/
inductive hurewiczSing : MorphismProperty SSet.{u} where
  | mk {E B : TopCat.{u}} (q : E ⟶ B) (hq : IsHurewicz q) : hurewiczSing (TopCat.toSSet.map q)

/-- A map of simplicial sets has the left lifting property against the singular simplicial maps of
all Hurewicz fibrations if and only if its realization has the left lifting property against all
Hurewicz fibrations. -/
lemma llp_hurewiczSing_iff {A B : SSet.{u}} (j : A ⟶ B) :
    hurewiczSing.llp j ↔
      ∀ {E Z : TopCat.{u}} (q : E ⟶ Z), IsHurewicz q → HasLiftingProperty (toTop.map j) q := by
  constructor
  · intro h E Z q hq
    exact (sSetTopAdj.hasLiftingProperty_iff j q).mpr (h _ (.mk q hq))
  · rintro h _ _ _ ⟨q, hq⟩
    exact (sSetTopAdj.hasLiftingProperty_iff j q).mp (h q hq)

/-- The realization of a map of simplicial sets which has the left lifting property against the
singular simplicial maps of all Hurewicz fibrations is the inclusion of a strong deformation
retract. -/
theorem isStrongRetract_of_llp {A B : SSet.{u}} {j : A ⟶ B} (hj : hurewiczSing.llp j) :
    IsStrongRetract (toTop.map j) := by
  set f := toTop.map j
  have := (llp_hurewiczSing_iff j).mp hj (homotopyPullbackRight f (𝟙 _))
    (mappingPathProjection_hasLiftingProperty f)
  have w : mappingPathInclusion f ≫ homotopyPullbackRight f (𝟙 _) = f ≫ 𝟙 _ :=
    ConcreteCategory.hom_ext _ _ fun a => mappingPathInclusion_endpoint f a
  have sq : CommSq (mappingPathInclusion f) f (homotopyPullbackRight f (𝟙 _)) (𝟙 _) := ⟨w⟩
  let s := sq.lift
  let r := s ≫ homotopyPullbackLeft f (𝟙 _)
  let P := homotopyPullbackPath f (𝟙 _)
  have hs (a) : s (f a) = mappingPathInclusion f a := ConcreteCategory.congr_hom sq.fac_left a
  have hr (b) : homotopyPullbackRight f (𝟙 _) (s b) = b := ConcreteCategory.congr_hom sq.fac_right b
  have h0 (b) : P (s b) 0 = f (r b) :=
    ConcreteCategory.congr_hom (homotopyPullbackPath_evalZero f (𝟙 _)) (s b)
  have h1 (b) : P (s b) 1 = b :=
    (ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne f (𝟙 _)) (s b)).trans (hr b)
  let D : C(unitInterval × toTop.obj B, toTop.obj B) :=
    ⟨fun p => P (s p.2) (I.homeomorph.symm (unitInterval.symm p.1)),
      ContinuousEval.continuous_eval.comp ((P.hom.continuous.comp (s.hom.continuous.comp
        continuous_snd)).prodMk (I.homeomorph.symm.continuous.comp
          (unitInterval.continuous_symm.comp continuous_fst)))⟩
  refine ⟨r, { toContinuousMap := D, map_zero_left := ?_, map_one_left := ?_ }, ?_, ?_⟩
  · intro b
    change P (s b) (I.homeomorph.symm (unitInterval.symm 0)) = b
    rw [unitInterval.symm_zero]; exact h1 b
  · intro b
    change P (s b) (I.homeomorph.symm (unitInterval.symm 1)) = f (r b)
    rw [unitInterval.symm_one]; exact h0 b
  · intro a
    change homotopyPullbackLeft f (𝟙 _) (s (f a)) = a
    rw [hs, mappingPathInclusion_left]
  · intro t a
    change P (s (f a)) _ = f a
    rw [hs, mappingPathInclusion_path]; rfl

end SSet
