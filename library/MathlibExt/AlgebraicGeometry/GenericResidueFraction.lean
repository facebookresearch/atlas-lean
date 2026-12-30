/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VerticalStalkQuotient
public import Mathlib.AlgebraicGeometry.FunctionField

import Mathlib.Tactic

/-!
# Model fractions at the generic residue point

Use the stalk isomorphism on the open generic fibre. The identification
with the actual residue field respects both the original sections and
the maps of local schemes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.DivisorialModels

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open ValuedLineFibres ModelLineMetrics NonarchimedeanChernModels SchemeComponentIntersectionModels

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))}
  {h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖} {d : ℕ} {L : Fin d → X.left.Modules}
  (M : ModelTuple K X h d L)

section

variable [IsIntegral X.left]

private lemma generic_equiv [IsOpenImmersion M.genericMap] (η : M.scheme)
    (he : M.genericMap (genericPoint X.left) = η) :
    ∃ E : M.scheme.presheaf.stalk η ≃+*
        X.left.residueField (genericPoint X.left),
      Spec.map (CommRingCat.ofHom E.toRingHom) ≫ M.scheme.fromSpecStalk η =
        X.left.fromSpecResidueField (genericPoint X.left) ≫ M.genericMap ∧
      ∀ (U : M.scheme.Opens) (s : Γ(M.scheme, U)) (hη : η ∈ U)
        (hg : M.genericMap (genericPoint X.left) ∈ U),
        E (M.scheme.presheaf.germ U _ hη s) =
          X.left.evaluation (M.genericMap ⁻¹ᵁ U) _ hg (M.genericMap.app U s) := by
  subst η
  let x := genericPoint X.left
  let f := M.genericMap.stalkMap x ≫ X.left.residue x
  have hinj : Function.Injective (X.left.residue x).hom :=
    (show X.left.functionField →+* X.left.residueField x from (X.left.residue x).hom).injective
  have hb : Function.Bijective f.hom := by
    change Function.Bijective ((X.left.residue x).hom ∘ (M.genericMap.stalkMap x).hom)
    exact Function.Bijective.comp ⟨hinj, X.left.residue_surjective x⟩
      (ConcreteCategory.bijective_of_isIso (M.genericMap.stalkMap x))
  refine ⟨RingEquiv.ofBijective f.hom hb, ?_, ?_⟩
  · change Spec.map (M.genericMap.stalkMap x ≫ X.left.residue x) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      Scheme.fromSpecResidueField, Category.assoc]
  · intro U s hη hg
    change (M.scheme.presheaf.germ U _ hη ≫ M.genericMap.stalkMap x ≫ X.left.residue x) s = _
    rw [Scheme.Hom.germ_stalkMap_assoc, Scheme.germ_residue]
    rfl

/-- For an integral model of an integral scheme over a discretely normed field,
the function field identifies with the generic residue field. The induced
fraction map at any model point commutes with the local scheme map and
evaluates sections via the original generic fibre. -/
public theorem generic_fraction [IsIntegral M.scheme] (v : DiscreteValuation K) (y : M.scheme) :
    let x := genericPoint X.left
    ∃ E : M.scheme.functionField ≃+* X.left.residueField x,
      let f := E.toRingHom.comp (algebraMap (M.scheme.presheaf.stalk y) M.scheme.functionField)
      Spec.map (CommRingCat.ofHom f) ≫ M.scheme.fromSpecStalk y =
        X.left.fromSpecResidueField x ≫ M.genericMap ∧
      ∀ (U : M.scheme.Opens) (s : Γ(M.scheme, U)) (hy : y ∈ U) (hg : M.genericMap x ∈ U),
        f (M.scheme.presheaf.germ U _ hy s) =
          X.left.evaluation (M.genericMap ⁻¹ᵁ U) x hg (M.genericMap.app U s) := by
  intro x
  have := generic_open M v
  obtain ⟨E, hE, hs⟩ := generic_equiv M _ (genericPoint_eq_of_isOpenImmersion M.genericMap)
  refine ⟨E, ?_, ?_⟩
  · change Spec.map (M.scheme.presheaf.stalkSpecializes
      ((genericPoint_spec M.scheme).specializes (show y ∈ Set.univ from trivial)) ≫
        CommRingCat.ofHom E.toRingHom) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact hE
  · intro U s hy hg
    have : Nonempty U := ⟨⟨y, hy⟩⟩
    rw [RingHom.comp_apply, Scheme.algebraMap_germ_eq_germToFunctionField]
    exact hs U s _ hg

end

/-- For a map from the model stalk to a residue field inducing the original
generic fibre map on spectra, model integers act through the original K-scalars. -/
public theorem fraction_scalars (y : M.scheme) (x : X.left)
    (f : M.scheme.presheaf.stalk y →+* X.left.residueField x)
    (hf : Spec.map (CommRingCat.ofHom f) ≫ M.scheme.fromSpecStalk y =
      X.left.fromSpecResidueField x ≫ M.genericMap) (a : integerRing K h) :
    f (baseToStalk M.structureMap y a) = BerkovichAnalytification.scalarMap K X x a.val := by
  let k := CommRingCat.ofHom (integerRing K h).subtype
  have he : baseToStalk M.structureMap y ≫ CommRingCat.ofHom f =
      k ≫ baseToStalk X.hom x ≫ X.left.residue x := by
    apply Spec.map_injective
    rw [Spec.map_comp, spec_baseToStalk, ← Category.assoc, hf, Category.assoc,
      M.genericSquare.w, Spec.map_comp, Spec.map_comp, spec_baseToStalk,
      Scheme.fromSpecResidueField]
    simp only [Category.assoc, k]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a

end MathlibExt.AlgebraicGeometry.DivisorialModels
