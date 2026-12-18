/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionChoiceTransport
public import MathlibExt.CategoryTheory.Functor.Derived.FunctorialResolutionChoiceComparison

/-!
# Target functors and canonical resolution choices

Let a right-derivability structure select the objects on which a coefficient
functor computes its total right-derived functor. Two actual weak equivalences
from the same object to selected objects give a canonical isomorphism between
their coefficient values. Applying an arbitrary target functor gives precisely
the choice isomorphism for the postcomposed coefficient functor.

The proof retains the original localization maps and derived units. A native
derived transformation factors the postcomposed resolution comparison through
the mapped original comparison. Its normalization at an actual resolution gives
the cancellation needed for the choice isomorphism. The same calculation applies
to complete functorial choices, with their canonical associators.

Source: derived here.
-/

@[expose] public noncomputable section

universe uA vA uC vC uD vD uH vH uH' vH'

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {H : Type uH} [Category.{vH} H]
  {H' : Type uH'} [Category.{vH'} H']
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}

private theorem postcompose_derives
    (Φ : LocalizerMorphism W₁ W₂) (T : C ⥤ H) (h : Φ.Derives T)
    (E : H ⥤ H') : Φ.Derives (T ⋙ E) := by
  intro X Y f hf
  letI : IsIso ((Φ.functor ⋙ T).map f) := h f hf
  change IsIso (E.map ((Φ.functor ⋙ T).map f))
  infer_instance

private theorem hasRightDerived_of_choice_derives
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ H) (h : Φ.Derives T) : T.HasRightDerivedFunctor W₂ := by
  letI : T.HasPointwiseRightDerivedFunctor W₂ := h.hasPointwiseRightDerivedFunctor
  exact T.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor W₂

private def postcompositionUnit
    (T : C ⥤ H) [T.HasRightDerivedFunctor W₂]
    (L : C ⥤ D) [L.IsLocalization W₂] (E : H ⥤ H') :
    T ⋙ E ⟶ L ⋙ (T.totalRightDerived L W₂ ⋙ E) :=
  whiskerRight (T.totalRightDerivedUnit L W₂) E ≫
    (Functor.associator L (T.totalRightDerived L W₂) E).hom

private theorem postcompositionUnit_app
    (T : C ⥤ H) [T.HasRightDerivedFunctor W₂]
    (L : C ⥤ D) [L.IsLocalization W₂] (E : H ⥤ H') (X : C) :
    (postcompositionUnit T L E).app X =
      E.map ((T.totalRightDerivedUnit L W₂).app X) := by
  change E.map ((T.totalRightDerivedUnit L W₂).app X) ≫ 𝟙 _ = _
  rw [Category.comp_id]

private def postcompositionComparison
    (T : C ⥤ H) [T.HasRightDerivedFunctor W₂]
    (L : C ⥤ D) [L.IsLocalization W₂] (E : H ⥤ H')
    [(T ⋙ E).HasRightDerivedFunctor W₂] :
    (T ⋙ E).totalRightDerived L W₂ ⟶ T.totalRightDerived L W₂ ⋙ E :=
  rightDerivedNatTrans ((T ⋙ E).totalRightDerived L W₂)
    (T.totalRightDerived L W₂ ⋙ E) ((T ⋙ E).totalRightDerivedUnit L W₂)
    (postcompositionUnit T L E) W₂ (𝟙 (T ⋙ E))

private theorem postcompositionComparison_unit_app
    (T : C ⥤ H) [T.HasRightDerivedFunctor W₂]
    (L : C ⥤ D) [L.IsLocalization W₂] (E : H ⥤ H')
    [(T ⋙ E).HasRightDerivedFunctor W₂] (X : C) :
    ((T ⋙ E).totalRightDerivedUnit L W₂).app X ≫
        (postcompositionComparison T L E).app (L.obj X) =
      E.map ((T.totalRightDerivedUnit L W₂).app X) := by
  have h := rightDerivedNatTrans_app ((T ⋙ E).totalRightDerived L W₂)
    (T.totalRightDerived L W₂ ⋙ E) ((T ⋙ E).totalRightDerivedUnit L W₂)
    (postcompositionUnit T L E) W₂ (𝟙 (T ⋙ E)) X
  change ((T ⋙ E).totalRightDerivedUnit L W₂).app X ≫
      (postcompositionComparison T L E).app (L.obj X) =
    (𝟙 ((T ⋙ E).obj X)) ≫ (postcompositionUnit T L E).app X at h
  rw [Category.id_comp, postcompositionUnit_app] at h
  exact h

private theorem postcompositionComparison_resolution
    (T : C ⥤ H) [T.HasRightDerivedFunctor W₂]
    (L : C ⥤ D) [L.IsLocalization W₂] (E : H ⥤ H')
    [(T ⋙ E).HasRightDerivedFunctor W₂] {K I : C} (u : K ⟶ I) (hu : W₂ u) :
    totalRightDerivedResolutionComparison (T ⋙ E) L W₂ u hu ≫
        (postcompositionComparison T L E).app (L.obj K) =
      E.map (totalRightDerivedResolutionComparison T L W₂ u hu) := by
  letI : IsIso (L.map u) := Localization.inverts L W₂ u hu
  let r : L.obj I ⟶ L.obj K := inv (L.map u)
  change (((T ⋙ E).totalRightDerivedUnit L W₂).app I ≫
      ((T ⋙ E).totalRightDerived L W₂).map r) ≫
      (postcompositionComparison T L E).app (L.obj K) =
    E.map ((T.totalRightDerivedUnit L W₂).app I ≫
      (T.totalRightDerived L W₂).map r)
  calc
    _ = ((T ⋙ E).totalRightDerivedUnit L W₂).app I ≫
        (((T ⋙ E).totalRightDerived L W₂).map r ≫
          (postcompositionComparison T L E).app (L.obj K)) := by
      rw [Category.assoc]
    _ = ((T ⋙ E).totalRightDerivedUnit L W₂).app I ≫
        ((postcompositionComparison T L E).app (L.obj I) ≫
          E.map ((T.totalRightDerived L W₂).map r)) := by
      rw [(postcompositionComparison T L E).naturality r]
    _ = (((T ⋙ E).totalRightDerivedUnit L W₂).app I ≫
        (postcompositionComparison T L E).app (L.obj I)) ≫
        E.map ((T.totalRightDerived L W₂).map r) := by
      rw [Category.assoc]
    _ = E.map ((T.totalRightDerivedUnit L W₂).app I) ≫
        E.map ((T.totalRightDerived L W₂).map r) := by
      rw [postcompositionComparison_unit_app]
    _ = E.map ((T.totalRightDerivedUnit L W₂).app I ≫
        (T.totalRightDerived L W₂).map r) := (E.map_comp _ _).symm

private theorem choice_hom_comp_comparison
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ H) [T.HasRightDerivedFunctor W₂]
    (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)
    (X Y : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v) :
    (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom ≫
        totalRightDerivedResolutionComparison T L W₂ v hv =
      totalRightDerivedResolutionComparison T L W₂ u hu := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  change (totalRightDerivedResolutionComparison T L W₂ u hu ≫
      (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)).inv) ≫
      (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **A target functor preserves the canonical choice between two resolutions.**
Let A, C, D, H and H' be categories with independent object and morphism universes.
Let W₁ and W₂ be classes of arrows in A and C, and let Φ : A → C be a
right-derivability structure carrying W₁ into W₂. Let L : C → D localize W₂,
let T : C → H satisfy that T ∘ Φ inverts W₁, and let E : H → H' be any functor.

For u : K → Φ(X) and v : K → Φ(Y) in W₂, write ηᵀ for the canonical derived
unit and R_T for the total right-derived functor of T. Put
cᵀ_u = R_T(L(u))⁻¹ ∘ ηᵀ_Φ(X) and χᵀ_uv = (cᵀ_v)⁻¹ ∘ cᵀ_u.
The same construction for E ∘ T gives χᴱᵀ_uv. Then E(χᵀ_uv) = χᴱᵀ_uv as
arrows E(T(Φ(X))) → E(T(Φ(Y))). The inversion hypothesis for E ∘ T follows
from that for T because functors preserve isomorphisms.

Here \(X,Y\in A\) and \(K\in C\). Let
\(\chi^T_{u,v}:T(\Phi X)\cong T(\Phi Y)\) and
\(\chi^{E\circ T}_{u,v}:E(T(\Phi X))\cong E(T(\Phi Y))\)
denote the actual canonical choice isomorphisms. The closed typed result is
\[
  E\bigl((\chi^T_{u,v}).\mathrm{hom}\bigr)
  = (\chi^{E\circ T}_{u,v}).\mathrm{hom}
  \in \operatorname{Hom}_{H'}(E(T(\Phi X)), E(T(\Phi Y))).
\]

**Hypotheses.** The structural derivability and localization data are supplied,
and u and v are actual W₂-arrows with the common source K.

Source: derived here.
-/
theorem totalRightDerivedResolutionChoiceIso_map_postcomposition
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)
    (E : H ⥤ H') (X Y : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v) :
    E.map (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom =
      (totalRightDerivedResolutionChoiceIso Φ (T ⋙ E) L
        (postcompose_derives Φ T h E) X Y u hu v hv).hom := by
  let hE : Φ.Derives (T ⋙ E) := postcompose_derives Φ T h E
  letI : T.HasRightDerivedFunctor W₂ := hasRightDerived_of_choice_derives Φ T h
  letI : (T ⋙ E).HasRightDerivedFunctor W₂ :=
    hasRightDerived_of_choice_derives Φ (T ⋙ E) hE
  let χ := totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv
  let χE := totalRightDerivedResolutionChoiceIso Φ (T ⋙ E) L hE X Y u hu v hv
  let cV := totalRightDerivedResolutionComparison (T ⋙ E) L W₂ v hv
  let σ := postcompositionComparison T L E
  let z := cV ≫ σ.app (L.obj K)
  have hz : z = E.map (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    postcompositionComparison_resolution T L E v hv
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  letI : IsIso z := by
    rw [hz]
    infer_instance
  change E.map χ.hom = χE.hom
  apply (cancel_mono z).mp
  calc
    E.map χ.hom ≫ z = E.map χ.hom ≫
        E.map (totalRightDerivedResolutionComparison T L W₂ v hv) := by
      rw [hz]
    _ = E.map (χ.hom ≫ totalRightDerivedResolutionComparison T L W₂ v hv) :=
      (E.map_comp _ _).symm
    _ = E.map (totalRightDerivedResolutionComparison T L W₂ u hu) := by
      rw [choice_hom_comp_comparison Φ T L h X Y u hu v hv]
    _ = totalRightDerivedResolutionComparison (T ⋙ E) L W₂ u hu ≫
        σ.app (L.obj K) := (postcompositionComparison_resolution T L E u hu).symm
    _ = χE.hom ≫ z := by
      change totalRightDerivedResolutionComparison (T ⋙ E) L W₂ u hu ≫
          σ.app (L.obj K) = χE.hom ≫
          (totalRightDerivedResolutionComparison (T ⋙ E) L W₂ v hv ≫
            σ.app (L.obj K))
      rw [← Category.assoc, choice_hom_comp_comparison Φ (T ⋙ E) L hE X Y u hu v hv]

/-- **A target functor preserves an entire functorial resolution choice.**
Let A, C, D, H and H' be categories with independent object and morphism universes.
Let W₁ and W₂ be classes of arrows, Φ : A → C a right-derivability structure,
L : C → D a localization of W₂, T : C → H a functor with T ∘ Φ inverting W₁,
and E : H → H' an arbitrary functor. Let S, S' : C → A and let
u : id_C ⇒ Φ ∘ S and v : id_C ⇒ Φ ∘ S' have every component in W₂.

The model functors are Mᵀ_S = T ∘ Φ ∘ S and Mᵀ_S' = T ∘ Φ ∘ S'. Their
canonical choice isomorphism χᵀ_uv has component (cᵀ_v(X))⁻¹ ∘ cᵀ_u(X),
where cᵀ_u(X) = R_T(L(u_X))⁻¹ ∘ ηᵀ_Φ(S(X)) uses the canonical derived unit.
Canonical associators identify E ∘ Mᵀ_S and E ∘ Mᵀ_S' with the corresponding
models for E ∘ T. Under these identifications, E applied to χᵀ_uv is exactly
χᴱᵀ_uv as a natural transformation Mᴱᵀ_S ⇒ Mᴱᵀ_S'.

Let the canonical associator for S be
\[
  \alpha_S:E\circ(T\circ(\Phi\circ S))
    \cong(E\circ T)\circ(\Phi\circ S),
\]
and define \(\alpha_{S'}\) similarly. Let
\(\chi^T:M^T_S\cong M^T_{S'}\) and
\(\chi^{E\circ T}:M^{E\circ T}_S\cong M^{E\circ T}_{S'}\)
be the actual functorial choice isomorphisms for u and v. Write
\(\operatorname{Wh}_E\) for applying E to each component of a natural transformation.
The closed typed result is
\[
  \alpha_{S'}.\mathrm{hom}\circ
    \operatorname{Wh}_E(\chi^T.\mathrm{hom})\circ\alpha_S.\mathrm{inv}
  = \chi^{E\circ T}.\mathrm{hom}
  \in\operatorname{Nat}((E\circ T)\circ\Phi\circ S,
    (E\circ T)\circ\Phi\circ S').
\]

**Hypotheses.** The structural derivability and localization data are supplied,
and u and v are the stated natural transformations with W₂-components.

Source: derived here.
-/
theorem totalRightDerivedFunctorialResolutionChoiceIso_map_postcomposition
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)
    (E : H ⥤ H') (S S' : C ⥤ A)
    (u : 𝟭 C ⟶ S ⋙ Φ.functor) (hu : ∀ X : C, W₂ (u.app X))
    (v : 𝟭 C ⟶ S' ⋙ Φ.functor) (hv : ∀ X : C, W₂ (v.app X)) :
    (Functor.associator (S ⋙ Φ.functor) T E).inv ≫
        whiskerRight
          (totalRightDerivedFunctorialResolutionChoiceIso Φ T L h S S' u hu v hv).hom E ≫
        (Functor.associator (S' ⋙ Φ.functor) T E).hom =
      (totalRightDerivedFunctorialResolutionChoiceIso Φ (T ⋙ E) L
        (postcompose_derives Φ T h E) S S' u hu v hv).hom := by
  apply NatTrans.ext'
  funext X
  change (𝟙 _) ≫ E.map
      (totalRightDerivedResolutionChoiceIso Φ T L h
        (S.obj X) (S'.obj X) (u.app X) (hu X) (v.app X) (hv X)).hom ≫ (𝟙 _) =
    (totalRightDerivedResolutionChoiceIso Φ (T ⋙ E) L
      (postcompose_derives Φ T h E) (S.obj X) (S'.obj X)
      (u.app X) (hu X) (v.app X) (hv X)).hom
  rw [Category.id_comp, Category.comp_id]
  exact totalRightDerivedResolutionChoiceIso_map_postcomposition Φ T L h E
    (S.obj X) (S'.obj X) (u.app X) (hu X) (v.app X) (hv X)

end CategoryTheory.Functor
