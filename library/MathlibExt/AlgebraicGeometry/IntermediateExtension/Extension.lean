/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import MathlibExt.AlgebraicGeometry.ConstructibleComplexes

/-!
# Extension by zero for rational sheaves

For an open embedding, extension by zero is left adjoint to inverse image. Its unit is
invertible by the adjoint triple with direct image. The stalk adjunction detects vanishing
outside the image, so exactness can be checked on the two kinds of stalks.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.IntermediateExtension

open CategoryTheory CategoryTheory.Limits
open PerverseSheaves

variable {U X : TopCat.{0}} {j : U ⟶ X} (h : Topology.IsOpenEmbedding j)

local notation "stalk" x:max => TopCat.Sheaf.forget (ModuleCat ℚ) _ ⋙
  TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x

/-- Extension by zero of rational sheaves along an open embedding, defined by
site pullback for the functor taking open sets to their images. -/
def extension : RationalSheaf U ⥤ RationalSheaf X := by
  haveI := Topology.IsOpenEmbedding.functor_isContinuous h
  exact h.functor.sheafPullback (ModuleCat.{0} ℚ) _ _

/-- For an open embedding, extension by zero of rational sheaves is left adjoint
to the usual sheaf inverse image by `Functor.sheafAdjunctionContinuous`. -/
def adjunction : extension h ⊣ ConstructibleComplexes.pullback ℚ j := by
  haveI := Topology.IsOpenEmbedding.functor_isContinuous h
  exact (h.functor.sheafAdjunctionContinuous (ModuleCat.{0} ℚ) _ _).ofNatIsoRight
    (h.sheafPullbackIso _).symm

/-- Direct image of a rational sheaf along an open embedding followed by restriction
via images of opens is naturally isomorphic to the identity. -/
def restrictPushforward :
    TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) j ⋙ h.sheafPullback (ModuleCat.{0} ℚ) ≅
      𝟭 (RationalSheaf U) := by
  have : Mono j := (TopCat.mono_iff_injective j).mpr h.injective
  let e := NatIso.op (asIso h.isOpenMap.adjunction.unit)
  let F := TopCat.Sheaf.forget (ModuleCat.{0} ℚ) U
  refine ((Functor.FullyFaithful.ofFullyFaithful F).whiskeringRight _).preimageIso ?_
  exact Functor.isoWhiskerLeft F ((Functor.whiskeringLeft _ _ (ModuleCat.{0} ℚ)).mapIso e)

/-- The unit for extension by zero along an open embedding is invertible on
rational sheaves by `Adjunction.Triple.isIso_unit_iff_isIso_counit`. -/
instance isIso_unit : IsIso (adjunction h).unit := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) j
  exact (Adjunction.Triple.mk (adjunction h) a).isIso_unit_iff_isIso_counit.mpr
    (a.isIso_counit_of_iso (Functor.isoWhiskerLeft _ (h.sheafPullbackIso _) ≪≫
      restrictPushforward h))

/-- At a point of the source of a continuous map, taking the stalk of the inverse
image of rational sheaves agrees naturally with taking the stalk at the image point
by `Adjunction.leftAdjointUniq` applied to `stalkSkyscraperSheafAdjunction`. -/
def stalkPullback (j : U ⟶ X) (p : U) :
    ConstructibleComplexes.pullback ℚ j ⋙ (stalk p) ≅ (stalk (j p)) := by
  classical
  exact ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) j).comp
    (stalkSkyscraperSheafAdjunction p)).leftAdjointUniq (stalkSkyscraperSheafAdjunction (j p))

/-- At the image of a point under an open embedding, extension by zero of rational
sheaves preserves the stalk naturally. -/
def stalkExtension (p : U) : extension h ⋙ (stalk (j p)) ≅ (stalk p) :=
  Functor.isoWhiskerLeft _ (stalkPullback j p).symm ≪≫
    Functor.isoWhiskerRight (asIso (adjunction h).unit).symm (stalk p)

/-- The stalk of a rational sheaf extended by zero along an open embedding vanishes
at every point outside the image. -/
lemma stalkExtensionZero (F : RationalSheaf U) (x : X) (hx : x ∉ Set.range j) :
    IsZero (((extension h).obj F).presheaf.stalk x) := by
  classical
  let A := ((extension h).obj F).presheaf.stalk x
  let G := skyscraperSheaf x A
  have hz : IsZero ((h.sheafPullback (ModuleCat.{0} ℚ)).obj G).presheaf := by
    refine Functor.isZero _ fun W => ?_
    exact (isTerminalSkyscraperSheafObjObjOfNotMem (p₀ := x) (A := A)
      (U := h.functor.op.obj W) (fun ⟨u, _, hu⟩ => hx ⟨u, hu⟩)).isZero
  let a := (adjunction h).comp (stalkSkyscraperSheafAdjunction x)
  have hG : IsZero ((ConstructibleComplexes.pullback ℚ j).obj G) := by
    refine IsZero.of_iso ?_ ((h.sheafPullbackIso _).app G)
    rw [IsZero.iff_id_eq_zero]
    apply (TopCat.Sheaf.forget (ModuleCat.{0} ℚ) U).map_injective
    exact hz.eq_of_tgt _ _
  rw [IsZero.iff_id_eq_zero]
  exact (a.homEquiv F A).injective (hG.eq_of_tgt _ _)

/-- Extension by zero along an open embedding is a left adjoint on rational sheaves
by `Adjunction.isLeftAdjoint`. -/
instance extensionLeftAdjoint : (extension h).IsLeftAdjoint :=
  (adjunction h).isLeftAdjoint

/-- Extension by zero along an open embedding is additive on rational sheaves by
`preservesFiniteColimits_le_additiveFunctor`. -/
instance extensionAdditive : (extension h).Additive :=
  preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance

/-- Extension by zero of rational sheaves along an open embedding preserves finite
limits by `TopCat.Sheaf.exact_iff_stalkFunctor_map_exact` and `Functor.exact_tfae`. -/
instance extensionPreservesFiniteLimits : PreservesFiniteLimits (extension h) := by
  suffices ∀ S : ShortComplex (RationalSheaf U), S.Exact → (S.map (extension h)).Exact from
    (show PreservesFiniteLimits (extension h) ∧ PreservesFiniteColimits (extension h) from
      (Functor.exact_tfae (extension h) |>.out 2 4).mp this).1
  intro S hS
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨p, rfl⟩ := hx
    exact ShortComplex.exact_of_iso (S.mapNatIso (stalkExtension h p).symm)
      (hS.map (stalk p))
  · exact ShortComplex.exact_of_isZero_X₂ _ (stalkExtensionZero h _ x hx)

open scoped Classical in
/-- For an open embedding into a T₁ space, extending a rational skyscraper by
zero gives the skyscraper with the same fiber at the image point. -/
def extensionSkyscraper [T1Space X] (p : U) (A : ModuleCat.{0} ℚ) :
    (extension h).obj (skyscraperSheaf p A) ≅ skyscraperSheaf (j p) A := by
  let G := skyscraperSheaf (j p) A
  let e : (ConstructibleComplexes.pullback ℚ j).obj G ≅ skyscraperSheaf p A :=
    (h.sheafPullbackIso _).app G ≪≫ (restrictPushforward h).app (skyscraperSheaf p A)
  let c := (adjunction h).counit.app G
  have hc : IsIso c := by
    rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
    intro x
    by_cases hx : x ∈ Set.range j
    · obtain ⟨q, rfl⟩ := hx
      have : IsIso ((ConstructibleComplexes.pullback ℚ j).map c) :=
        IsIso.of_isIso_fac_left ((adjunction h).right_triangle_components G)
      exact (NatIso.isIso_map_iff (stalkPullback j q) c).mp
        ((stalk q).map_isIso ((ConstructibleComplexes.pullback ℚ j).map c))
    · have hn : ¬ j p ⤳ x := fun hs => hx ⟨p, specializes_iff_eq.mp hs⟩
      exact isIso_of_source_target_iso_zero _ (stalkExtensionZero h _ x hx).isoZero
        (skyscraperPresheafStalkOfNotSpecializesIsTerminal (j p) A hn).isZero.isoZero
  exact (extension h).mapIso e.symm ≪≫ asIso c

end MathlibExt.AlgebraicGeometry.IntermediateExtension
