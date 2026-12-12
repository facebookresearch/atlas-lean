/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality
public import MathlibExt.CategoryTheory.Sites.SheafTorsorPullback

/-!
# Pulling back étale torsors along an isomorphism

For an isomorphism of schemes `α : Y ≅ X` and a torsor `P` under a sheaf `M` of `Scalar`-modules on
the small étale site of `X`, the torsor `P ×_X Y` (`torsorPullback`), `U ↦ P(U ×_Y X)`, under the
inverse image of `M`, has as class the pullback along `α` of the class of `P`
(`torsorClass_torsorPullback`): `α^*[P] = [P ×_X Y]` in étale `H¹`.

Base change along `α⁻¹` is an equivalence of small étale sites, so it is cocontinuous and
`CategoryTheory.SheafTorsor.torsorClass_comap` applies; the inverse image along `α` is the direct
image along `α⁻¹` (`pullbackIsoPushforwardInv`), and the two identifications of the constant sheaf
agree, as their adjuncts at the terminal object are both the section `1`.

* `pushforwardSectionsEquiv` and `torsorPullbackSectionsEquiv`: the sections over `U` of the direct
  image of `F`, and of the pulled-back torsor `P ×_X Y`, are those of `F` and of `P` over the base
  change `U ×_{Y, α⁻¹} X`, written with Mathlib's `MorphismProperty.Over.pullback`;
  `torsorPullbackSectionsEquiv_act` and `torsorPullbackSectionsEquiv_map` describe the action and
  the restriction maps.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality

open CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality (baseChange pushforward)

variable {Y X : Scheme.{0}}

-- Base change along `α⁻¹` is cocontinuous: it is left adjoint to base change along `α`, which is
-- cover-preserving.
private instance baseChangeCocontinuous (α : Y ≅ X) :
    (baseChange α.inv).IsCocontinuous Y.smallEtaleTopology X.smallEtaleTopology :=
  have : RepresentablyFlat (baseChange α.hom) := flat_of_preservesFiniteLimits _
  (Adjunction.isCocontinuous_iff_coverPreserving _ _ (baseChangeAdjunction α)).2
    (Functor.isContinuous_iff_coverPreserving.1 inferInstance)

/-- **The pullback of an étale torsor along an isomorphism.** For `α : Y ≅ X` and an `M`-torsor `P`
on the small étale site of `X`, the torsor `P ×_X Y`, `U ↦ P(U ×_Y X)`, under the inverse image
`(pushforward α.inv).obj M` of `M` (`pullbackIsoPushforwardInv`). -/
def torsorPullback (α : Y ≅ X) {M : Coefficients X} (T : SheafTorsor M) :
    SheafTorsor ((pushforward α.inv).obj M) :=
  T.comap (baseChange α.inv)

/-- Sections over `U` of the direct image along `α⁻¹` of a sheaf `F` on the small étale site of
`X` are the sections of `F` over the base change `U ×_{Y, α⁻¹} X`. -/
@[expose]
def pushforwardSectionsEquiv (α : Y ≅ X) (F : Coefficients X) (U : Y.Etaleᵒᵖ) :
    ((pushforward α.inv).obj F).obj.obj U ≃
      F.obj.obj (op ((MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0}) ⊤
        α.inv).obj U.unop)) :=
  Equiv.refl _

/-- Sections over `U` of the pulled-back torsor `P ×_X Y` (`torsorPullback`) are the sections of
`P` over the base change `U ×_{Y, α⁻¹} X`. -/
def torsorPullbackSectionsEquiv (α : Y ≅ X) {M : Coefficients X} (T : SheafTorsor M)
    (U : Y.Etaleᵒᵖ) :
    (torsorPullback α T).P.obj.obj U ≃
      T.P.obj.obj (op ((MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0}) ⊤
        α.inv).obj U.unop)) :=
  Equiv.refl _

/-- The action on the pulled-back torsor is that of `P` over the base change: through the
identifications of sections of `torsorPullbackSectionsEquiv` and `pushforwardSectionsEquiv`, a
section `m` acts on `p` as it acts on `P(U ×_{Y, α⁻¹} X)`. -/
theorem torsorPullbackSectionsEquiv_act (α : Y ≅ X) {M : Coefficients X} (T : SheafTorsor M)
    (U : Y.Etaleᵒᵖ) (p : (torsorPullback α T).P.obj.obj U)
    (m : ((pushforward α.inv).obj M).obj.obj U) :
    torsorPullbackSectionsEquiv α T U ((torsorPullback α T).act U p m) =
      T.act _ (torsorPullbackSectionsEquiv α T U p) (pushforwardSectionsEquiv α M U m) := by
  rfl

/-- The restriction maps of the pulled-back torsor are those of `P` along the base changes: through
`torsorPullbackSectionsEquiv`, restriction along `f : U ⟶ V` is restriction of `P` along the base
change of `f`. -/
theorem torsorPullbackSectionsEquiv_map (α : Y ≅ X) {M : Coefficients X} (T : SheafTorsor M)
    {U V : Y.Etaleᵒᵖ} (f : U ⟶ V) (p : (torsorPullback α T).P.obj.obj U) :
    torsorPullbackSectionsEquiv α T V ((torsorPullback α T).P.obj.map f p) =
      T.P.obj.map ((MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0}) ⊤
        α.inv).map f.unop).op (torsorPullbackSectionsEquiv α T U p) := by
  rfl

private instance pushforwardInvFiniteLimits (α : Y ≅ X) :
    PreservesFiniteLimits (pushforward α.inv) :=
  preservesFiniteLimits_of_natIso (pullbackIsoPushforwardInv α)

private instance pushforwardInvFiniteColimits (α : Y ≅ X) :
    PreservesFiniteColimits (pushforward α.inv) :=
  preservesFiniteColimits_of_natIso (pullbackIsoPushforwardInv α)

-- The canonical map `ℤ_Y ⟶ ℤ_X ∘ F` along `F = baseChange α.inv` is the identification
-- `ℤ_Y ≅ α⁻¹ ℤ_X ≅ (pushforward α.inv) ℤ_X` of `EtaleCohomologyFunctoriality`.
private lemma toPushforwardConstantSheaf_eq (α : Y ≅ X) :
    SheafTorsor.toPushforwardConstantSheaf (baseChange α.inv) =
      (constantUnitPullbackIso α.hom).inv ≫
        (pullbackIsoPushforwardInv α).hom.app (constantUnit X) := by
  let R := ModuleCat.of Scalar Scalar
  let cX := (Functor.const X.Etaleᵒᵖ).obj R
  let T' := (baseChange α.hom).obj (⊤_ X.Etale)
  let b := constantSheafAdj Y.smallEtaleTopology (ModuleCat.{1} Scalar)
    (IsTerminal.isTerminalObj (baseChange α.hom) _ terminalIsTerminal)
  -- The adjunct of the left side is the section `1` of `ℤ_X` at `F(T')`.
  have hL : b.homEquiv _ _ (SheafTorsor.toPushforwardConstantSheaf (baseChange α.inv)) =
      (toSheafify X.smallEtaleTopology cX).app (op ((baseChange α.inv).obj T')) := by
    have h0 : (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{1} Scalar)).homEquiv _ _
        (SheafTorsor.toPushforwardConstantSheaf (baseChange α.inv)) =
        Functor.whiskerLeft (baseChange α.inv).op (toSheafify X.smallEtaleTopology cX) :=
      Equiv.apply_symm_apply _ _
    have h := NatTrans.congr_app h0 (op T')
    rw [Adjunction.homEquiv_unit] at h
    rw [Adjunction.homEquiv_unit]
    simp only [b, constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj_unit_app,
      Category.id_comp]
    exact h
  -- The adjunct of the right side is the restriction along the counit of the section `1` at `⊤`.
  have hR : b.homEquiv _ _ ((constantUnitPullbackIso α.hom).inv ≫
        (pullbackIsoPushforwardInv α).hom.app (constantUnit X)) =
      (toSheafify X.smallEtaleTopology cX).app (op (⊤_ X.Etale)) ≫
        ((presheafToSheaf X.smallEtaleTopology _).obj cX).obj.map
          ((baseChangeAdjunction α).counit.app (⊤_ X.Etale)).op := by
    rw [constantUnitPullbackIso_inv]
    exact homEquiv_constantSheafPullbackIso_inv α R
  have hmid : (toSheafify X.smallEtaleTopology cX).app (op ((baseChange α.inv).obj T')) =
      (toSheafify X.smallEtaleTopology cX).app (op (⊤_ X.Etale)) ≫
        ((presheafToSheaf X.smallEtaleTopology _).obj cX).obj.map
          ((baseChangeAdjunction α).counit.app (⊤_ X.Etale)).op := by
    have h := (toSheafify X.smallEtaleTopology cX).naturality
      ((baseChangeAdjunction α).counit.app (⊤_ X.Etale)).op
    simp only [cX, Functor.const_obj_map] at h
    exact h
  apply (b.homEquiv _ _).injective
  exact hL.trans (hmid.trans hR.symm)

variable [HasExt.{2} (Coefficients X)] [HasExt.{2} (Coefficients Y)]

/-- **The class of an étale torsor pulled back along an isomorphism: `α^*[P] = [P ×_X Y]`.** For
an isomorphism of schemes `α : Y ≅ X` and an `M`-torsor `P` on the small étale site of `X`, the
class in étale `H¹` of the pulled-back torsor `P ×_X Y` (`torsorPullback`) is the pullback along
`α` (`cohomologyPullback`) of the class of `P`, through the identification of the inverse image of
`M` with `(pushforward α.inv).obj M` (`pullbackIsoPushforwardInv`). -/
theorem torsorClass_torsorPullback (α : Y ≅ X) {M : Coefficients X} (T : SheafTorsor M) :
    (torsorPullback α T).torsorClass =
      cohomologyPullback α.hom ((pullbackIsoPushforwardInv α).hom.app M) 1 T.torsorClass := by
  have : ((baseChange α.inv).sheafPushforwardContinuous (ModuleCat.{1} Scalar)
      Y.smallEtaleTopology X.smallEtaleTopology).Additive :=
    inferInstanceAs (pushforward α.inv).Additive
  have : PreservesFiniteLimits ((baseChange α.inv).sheafPushforwardContinuous
      (ModuleCat.{1} Scalar) Y.smallEtaleTopology X.smallEtaleTopology) :=
    inferInstanceAs (PreservesFiniteLimits (pushforward α.inv))
  have : PreservesFiniteColimits ((baseChange α.inv).sheafPushforwardContinuous
      (ModuleCat.{1} Scalar) Y.smallEtaleTopology X.smallEtaleTopology) :=
    inferInstanceAs (PreservesFiniteColimits (pushforward α.inv))
  have hR : cohomologyPullback α.hom ((pullbackIsoPushforwardInv α).hom.app M) 1 T.torsorClass =
      (Abelian.Ext.mk₀ (constantUnitPullbackIso α.hom).inv).comp
        ((Abelian.Ext.mapExactFunctor (pullback α.hom) T.torsorClass).comp
          (Abelian.Ext.mk₀ ((pullbackIsoPushforwardInv α).hom.app M)) (add_zero 1))
        (zero_add 1) := cohomologyPullback_apply _ _ _ _
  rw [hR, Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp, Abelian.Ext.mk₀_comp_mk₀_assoc]
  refine (SheafTorsor.torsorClass_comap (baseChange α.inv) T).trans ?_
  rw [toPushforwardConstantSheaf_eq]
  rfl

end MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality
