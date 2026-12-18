import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderCoefficientClasses
import MathlibExt.CategoryTheory.Functor.Derived.RelativeOriginalCoefficients

/-!
# Target coefficient maps on original fixed-reader classes

An original coefficient is identified with another when their values on all adapted source
objects and actual target replacements agree. Postcomposition by a target coefficient
transformation preserves this relation. Its proof uses the actual relative derived coefficient
square and the earned equality between the original model kernel and the derived-map kernel.

The resulting maps act on the original coefficient quotient itself. They preserve identities
and ordered composition. A target natural isomorphism therefore gives an additive equivalence
of those original quotients; neither a faithful reader nor exactness of a further reader is
required.

This file consumes the separately reviewed fixed-reader coefficient source. Its receiving
public-parent qualification remains separate from the mathematical statements.
-/

noncomputable section

namespace CategoryTheory.Functor

open CategoryTheory

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' T'' T''' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] [T''.HasRightDerivedFunctor W']
  [T'''.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
  (h' : Φ'.Derives T') (h'' : Φ'.Derives T'') (h''' : Φ'.Derives T''')

include h h' h'' in
/-- Postcomposition by the original target coefficient transformation carries the original
model kernel into the target model kernel. The relative derived coefficient square supplies
this containment, using the two structural target witnesses. -/
theorem fixedReaderTargetCoefficient_modelKernel_le (θ : T' ⟶ T'') :
    (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker ≤
      (fixedReaderModelValuesHom Γ T T'' H Φ Φ').ker.comap
        (Preadditive.rightComp (T ⋙ H) (whiskerLeft Γ.functor θ)) := by
  have hs := fixedReaderDerivedCoefficientHom_ker_eq_modelValues
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T) (T' := T')
    (H := H) (Φ := Φ) (h := h) (Φ' := Φ') (h' := h')
  have ht := fixedReaderDerivedCoefficientHom_ker_eq_modelValues
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T) (T' := T'')
    (H := H) (Φ := Φ) (h := h) (Φ' := Φ') (h' := h'')
  rw [← hs, ← ht]
  intro μ hμ
  change relativeRightDerivedMap Γ L L' B ω H (T''.totalRightDerivedUnit L' W')
    (μ ≫ whiskerLeft Γ.functor θ) Φ h (T.totalRightDerivedUnit L W) = 0
  change relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W')
    μ Φ h (T.totalRightDerivedUnit L W) = 0 at hμ
  have hc := relativeRightDerivedMap_coefficient_naturality
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (H := H)
    (RF := T.totalRightDerived L W) (RF' := T'.totalRightDerived L' W')
    (RF'' := T''.totalRightDerived L' W') (α := T.totalRightDerivedUnit L W)
    (α' := T'.totalRightDerivedUnit L' W') (α'' := T''.totalRightDerivedUnit L' W')
    (Φ := Φ) (h := h) μ θ
  exact hc.symm.trans (by rw [hμ, Limits.zero_comp])

include h h' h'' in
/-- The actual additive map between original coefficient-class quotients induced by a
target coefficient transformation. It uses the native quotient map and the earned model
kernel containment, without changing the original representatives. -/
def fixedReaderTargetCoefficientClassMap (θ : T' ⟶ T'') :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸ (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker) →+
      ((T ⋙ H ⟶ Γ.functor ⋙ T'') ⧸ (fixedReaderModelValuesHom Γ T T'' H Φ Φ').ker) :=
  QuotientAddGroup.map _ _ (Preadditive.rightComp (T ⋙ H) (whiskerLeft Γ.functor θ))
    (fixedReaderTargetCoefficient_modelKernel_le (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T := T) (T' := T') (T'' := T'') (H := H)
      (Φ := Φ) (h := h) (Φ' := Φ') (h' := h') (h'' := h'') θ)

include h h' h'' in
/-- On an original representative, the quotient coefficient map is precisely
postcomposition by the original whiskered target transformation. -/
theorem fixedReaderTargetCoefficientClassMap_mk (θ : T' ⟶ T'')
    (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    fixedReaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ' h' h'' θ
      (QuotientAddGroup.mk' (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker μ) =
      QuotientAddGroup.mk' (fixedReaderModelValuesHom Γ T T'' H Φ Φ').ker
        (μ ≫ whiskerLeft Γ.functor θ) := rfl

include h h' in
/-- The original identity target transformation acts as the identity on original
coefficient classes, with the same structural target witness on both sides. -/
theorem fixedReaderTargetCoefficientClassMap_id :
    fixedReaderTargetCoefficientClassMap Γ L L' B ω T T' T' H Φ h Φ' h' h' (𝟙 T') =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  simp [fixedReaderTargetCoefficientClassMap]

include h h' h'' h''' in
/-- Successive original target transformations induce successive quotient maps in the
same order. This is composition of the actual representative maps, rather than a chosen
comparison between their ranges. -/
theorem fixedReaderTargetCoefficientClassMap_comp (θ : T' ⟶ T'') (ψ : T'' ⟶ T''') :
    (fixedReaderTargetCoefficientClassMap Γ L L' B ω T T'' T''' H Φ h Φ' h'' h''' ψ).comp
        (fixedReaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ' h' h'' θ) =
      fixedReaderTargetCoefficientClassMap Γ L L' B ω T T' T''' H Φ h Φ' h' h''' (θ ≫ ψ) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  simp [fixedReaderTargetCoefficientClassMap, Category.assoc]

include h h' h'' in
/-- A natural isomorphism of the original target coefficient functors gives an additive
equivalence between the original model coefficient quotients. Its forward and inverse maps
are the earned quotient maps of the original hom and inv components. -/
def fixedReaderTargetCoefficientClassIso (θ : T' ≅ T'') :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸ (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker) ≃+
      ((T ⋙ H ⟶ Γ.functor ⋙ T'') ⧸ (fixedReaderModelValuesHom Γ T T'' H Φ Φ').ker) where
  toFun := fixedReaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ' h' h'' θ.hom
  invFun := fixedReaderTargetCoefficientClassMap Γ L L' B ω T T'' T' H Φ h Φ' h'' h' θ.inv
  left_inv x := by
    have hc := congrArg (fun f => f x)
      (fixedReaderTargetCoefficientClassMap_comp Γ L L' B ω T T' T'' T' H Φ h Φ'
        h' h'' h' θ.hom θ.inv)
    simpa [fixedReaderTargetCoefficientClassMap_id] using hc
  right_inv x := by
    have hc := congrArg (fun f => f x)
      (fixedReaderTargetCoefficientClassMap_comp Γ L L' B ω T T'' T' T'' H Φ h Φ'
        h'' h' h'' θ.inv θ.hom)
    simpa [fixedReaderTargetCoefficientClassMap_id] using hc
  map_add' :=
    (fixedReaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ' h' h'' θ.hom).map_add

end CategoryTheory.Functor
