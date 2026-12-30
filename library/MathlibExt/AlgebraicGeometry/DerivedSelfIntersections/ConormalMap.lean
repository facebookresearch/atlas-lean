/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.ReductionIdeal
public import MathlibExt.RingTheory.Derivation.FirstOrderGenerators

/-!
# A map onto the reduction ideal

The ideal of the reduction in a first neighborhood is annihilated
by itself. Its pullback unit is therefore invertible, and it is the
direct image of the original conormal sheaf. A module extending the
conormal sheaf consequently maps to the reduction ideal with precisely
the stalkwise quotient property.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

open CategoryTheory _root_.AlgebraicGeometry Scheme.Modules

universe u

variable {X S Y : Scheme.{u}} (r : X ⟶ S) [IsClosedImmersion r]

/-- If a closed immersion is onto and the kernel ideals of its
stalk maps have square zero, the pullback unit on its ideal
module is invertible. -/
theorem isIso_ideal_unit (hr : Function.Surjective r)
    (hn : ∀ x : X, RingHom.ker (r.stalkMap x).hom ^ 2 = ⊥) :
    IsIso ((pullbackPushforwardAdjunction r).unit.app (idealModule r)) := by
  apply isIso_of_stalk
  intro s
  obtain ⟨x, rfl⟩ := hr s
  obtain ⟨h, hk⟩ := surjective_ker_pullback_unit x r (idealModule r)
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨LinearMap.ker_eq_bot.mp (hk.trans ?_), h⟩
  rw [eq_bot_iff]
  intro m hm
  have h0 := (idealStalkEquiv_mem_sq r x m).mpr hm
  rw [hn, Ideal.mem_bot] at h0
  exact (idealStalkEquiv r x).injective (by rw [map_zero]; exact Subtype.ext h0)

variable (j : S ⟶ Y) [IsClosedImmersion j]
    (hs : ∀ x : X, RingHom.ker (j.stalkMap (r x)).hom = RingHom.ker ((r ≫ j).stalkMap x).hom ^ 2)

omit [IsClosedImmersion r] in
include j hs in
/-- The kernel of the stalk map of the reduction has square zero
under the first-neighborhood kernel condition for a morphism followed by a closed
immersion, by `RingHom.ker_sq_of_ker_eq_sq`. -/
theorem ker_reduction_sq (x : X) : RingHom.ker (r.stalkMap x).hom ^ 2 = ⊥ := by
  have h := hs x
  rw [Scheme.Hom.stalkMap_comp] at h
  exact RingHom.ker_sq_of_ker_eq_sq (j.stalkMap (r x)).hom (r.stalkMap x).hom
    (j.stalkMap_surjective (r x)) h

include hs in
/-- For successive closed immersions with surjective first map and
the first-neighborhood kernel condition, the pullback of the reduction
ideal is isomorphic to the conormal sheaf of the composite. -/
def conormalIso (hr : Function.Surjective r) :
    conormalModule (r ≫ j) ≅ (pullback r).obj (idealModule r) := by
  let J := idealModule r
  let P := (pullback r).obj J
  have := isIso_ideal_unit r hr (ker_reduction_sq r j hs)
  let t : (pushforward j).obj J ⟶ (pushforward (r ≫ j)).obj P :=
    (pushforward j).map ((pullbackPushforwardAdjunction r).unit.app J) ≫
      (pushforwardComp r j).hom.app P
  have ht : IsIso t := by unfold t J; infer_instance
  let g := reduceIdeal r j ≫ t
  have h := isIso_adjoint_of_stalk_quotient (r ≫ j) g (fun x => by
    unfold g
    rw [Functor.map_comp]
    exact ModuleCat.surjective_ker_comp_iso _ _ _ (reduceIdeal_quotient r j x (hs x)))
  exact asIso (((pullbackPushforwardAdjunction (r ≫ j)).homEquiv _ _).symm g)

include hs in
/-- Suppose two successive closed immersions have surjective first
map and satisfy the first-neighborhood kernel condition. Any module
restricting to the conormal module of the composite admits a map to
the reduction ideal which is surjective on stalks with kernel the
multiples by the reduction ideal. -/
theorem exists_conormal_map (hr : Function.Surjective r) (L : S.Modules)
    (e : (pullback r).obj L ≅ conormalModule (r ≫ j)) :
    ∃ l : L ⟶ idealModule r, ∀ x : X, Function.Surjective ((stalk (r x)).map l) ∧
      LinearMap.ker ((stalk (r x)).map l).hom = RingHom.ker (r.stalkMap x).hom • ⊤ := by
  let a := pullbackPushforwardAdjunction r
  have := isIso_ideal_unit r hr (ker_reduction_sq r j hs)
  let b := (pushforward r).mapIso (e ≪≫ conormalIso r j hs hr) ≪≫
    (asIso ((pullbackPushforwardAdjunction r).unit.app (idealModule r))).symm
  refine ⟨a.unit.app L ≫ b.hom, fun x => ?_⟩
  rw [Functor.map_comp]
  exact ModuleCat.surjective_ker_comp_iso _ _ _ (surjective_ker_pullback_unit x r L)

end MathlibExt.AlgebraicGeometry.DerivedSelfIntersections
