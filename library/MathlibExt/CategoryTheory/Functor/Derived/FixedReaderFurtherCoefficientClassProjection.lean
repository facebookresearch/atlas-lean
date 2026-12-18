import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderPostreaderCoefficientClasses
import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderPostreaderKernelFiltration

/-!
# Original coefficient classes seen by further readers

Applying an additive reader can identify distinct original relative derived coefficient
maps. The original model coefficient kernel is contained in the model kernel seen by that
reader. The corresponding quotient map retains the original coefficient representative and
is surjective by the native quotient induction principle.

A second additive reader gives a further quotient. Successive maps agree with the direct
quotient map for the composite reader. These claims describe the actual information loss;
they impose neither faithfulness nor exactness on either reader.
-/

noncomputable section

namespace CategoryTheory.Functor

open CategoryTheory

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'
  uZ vZ uZ' vZ'

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {Z : Type uZ} [Category.{vZ} Z] [Preadditive Z]
  {Z' : Type uZ'} [Category.{vZ'} Z'] [Preadditive Z']
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')
  (P : E' ⥤ Z) [P.Additive] (Q : Z ⥤ Z') [Q.Additive]

include h h' in
/-- Every original coefficient with zero original model values has zero model values after
the additive reader. This follows from the actual original and reader-derived kernel
equalities and the fact that the reader maps zero morphisms to zero. -/
theorem fixedReaderOriginalCoefficient_modelKernel_le_reader :
    (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker ≤
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker := by
  have hs := fixedReaderDerivedCoefficientHom_ker_eq_modelValues
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T) (T' := T')
    (H := H) (Φ := Φ) (h := h) (Φ' := Φ') (h' := h')
  have ht := fixedReaderPostreaderDerivedCoefficientHom_ker_eq_values
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T) (T' := T')
    (H := H) (Φ := Φ) (h := h) (Φ' := Φ') (h' := h') (P := P)
  rw [← hs, ← ht]
  intro μ hμ
  change whiskerRight (relativeRightDerivedMap Γ L L' B ω H
    (T'.totalRightDerivedUnit L' W') μ Φ h (T.totalRightDerivedUnit L W)) P = 0
  change relativeRightDerivedMap Γ L L' B ω H
    (T'.totalRightDerivedUnit L' W') μ Φ h (T.totalRightDerivedUnit L W) = 0 at hμ
  rw [hμ]
  ext Y
  exact P.map_zero

include h h' in
/-- The actual quotient projection from original coefficient classes to the classes seen
by an additive reader. Its representative is the same original coefficient. -/
def fixedReaderOriginalCoefficientClassProjection :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸ (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker) →+
      ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸
        (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _)
    (fixedReaderOriginalCoefficient_modelKernel_le_reader Γ L L' B ω T T' H Φ h Φ' h' P)

include h h' in
/-- The reader projection preserves the literal original representative in the two
coefficient quotients. -/
theorem fixedReaderOriginalCoefficientClassProjection_mk
    (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P
      (QuotientAddGroup.mk' (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker μ) =
      QuotientAddGroup.mk' (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker μ := rfl

include h h' in
/-- Every coefficient class seen by the reader is represented by an original coefficient
class. Surjectivity is earned from the actual quotient representatives. -/
theorem fixedReaderOriginalCoefficientClassProjection_surjective :
    Function.Surjective
      (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P) := by
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  exact ⟨QuotientAddGroup.mk' (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker μ, rfl⟩

/-- The quotient projection for one further additive reader. It uses the earned original
postreader kernel containment and keeps the original coefficient representative. -/
def fixedReaderFurtherCoefficientClassProjection :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker) →+
      ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸
        (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' (P ⋙ Q)).ker) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _)
    (fixedReaderPostreaderModelValues_ker_le_comp Γ T T' H Φ Φ' P Q)

/-- A further reader changes the quotient relation and retains the same original
coefficient representative. -/
theorem fixedReaderFurtherCoefficientClassProjection_mk
    (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    fixedReaderFurtherCoefficientClassProjection Γ T T' H Φ Φ' P Q
      (QuotientAddGroup.mk' (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker μ) =
      QuotientAddGroup.mk'
        (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' (P ⋙ Q)).ker μ := rfl

include h h' in
/-- Successive original coefficient projections equal the direct projection for the
composite reader. This equality concerns the actual coefficient quotients. -/
theorem fixedReaderOriginalCoefficientClassProjection_comp :
    (fixedReaderFurtherCoefficientClassProjection Γ T T' H Φ Φ' P Q).comp
        (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P) =
      fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' (P ⋙ Q) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  rfl

end CategoryTheory.Functor
