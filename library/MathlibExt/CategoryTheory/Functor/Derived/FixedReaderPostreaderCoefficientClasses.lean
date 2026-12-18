/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderCoefficientClasses
public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderFurtherReaderRecovery
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Coefficient classes after an additive further reader

An additive reader $P:E'\to Z$ sends the actual relative derived coefficients
and original native-resolution values to additive coefficient homomorphisms.
Their kernels agree by the further-reader model equality criterion, and the
native first isomorphism theorem recovers the postread derived range from the
quotient by postread original model-value vanishing.

The quotient is after $P$. No faithfulness, exactness or flatness of $P$ is
assumed, and no recovery of the original pre-reader coefficients is claimed.
All category object and morphism universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE' uZ vZ

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {Z : Type uZ} [Category.{vZ} Z] [Preadditive Z]
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')
  (P : E' ⥤ Z) [P.Additive]

/-- **The postread native-resolution values form their actual additive coefficient homomorphism.**
Its component at $I,R$ is $P(T'(R.w)\circ\mu_{\Phi I})$.
Additivity follows from original preadditive composition and the actual additive reader.

Source: derived here. -/
def fixedReaderPostreaderModelValuesHom : (T ⋙ H ⟶ Γ.functor ⋙ T') →+
    (∀ (I : A) (R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))),
      P.obj (H.obj (T.obj (Φ.functor.obj I))) ⟶ P.obj (T'.obj (Φ'.functor.obj R.X₁))) where
  toFun μ I R := P.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w)
  map_zero' := by
    funext I R
    simp only [NatTrans.app_zero, CategoryTheory.Limits.zero_comp, Functor.map_zero]
  map_add' μ ν := by
    funext I R
    simp only [NatTrans.app_add, Preadditive.add_comp, Functor.map_add]

/-- **Postreading the actual relative derived coefficients gives an additive homomorphism.**
The native right-whiskering functor for $P$ is additive. Composing its actual
map homomorphism with the original derived coefficient homomorphism gives this map.

Source: derived here. -/
def fixedReaderPostreaderDerivedCoefficientHom : (T ⋙ H ⟶ Γ.functor ⋙ T') →+
    ((T.totalRightDerived L W ⋙ H) ⋙ P ⟶ (B ⋙ T'.totalRightDerived L' W') ⋙ P) :=
  (((whiskeringRight D E' Z).obj P).mapAddHom).comp
    (fixedReaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h)

include h' in
/-- **Equality of postread derived coefficients is equality of postread original model values.**
The native original resolution criterion applies after $P$, so it detects the
actual equality of these two additive homomorphism values. No reader faithfulness
or equality of the original pre-reader coefficients is assumed.

Source: derived here. -/
theorem fixedReaderPostreaderDerivedCoefficientHom_eq_iff_values
    (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') :
    fixedReaderPostreaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h P μ =
        fixedReaderPostreaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h P ν ↔
      fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P μ =
        fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P ν := by
  change _ ↔ (fun I R => P.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w)) =
    (fun I R => P.map (ν.app (Φ.functor.obj I) ≫ T'.map R.w))
  rw [funext_iff]
  simp only [funext_iff]
  exact fixedReaderFurtherReader_eq_iff_nativeResolutionValues
    Γ L L' B ω T T' H Φ h Φ' h' μ ν P

include h' in
/-- **The actual postread derived and original model-value homomorphisms have equal kernels.**
The equality criterion at zero and the actual additive zero maps identify
postread coefficient vanishing without a faithful-reader premise.

Source: derived here. -/
theorem fixedReaderPostreaderDerivedCoefficientHom_ker_eq_values :
    (fixedReaderPostreaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h P).ker =
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker := by
  ext μ
  change _ = 0 ↔ _ = 0
  simpa only [map_zero] using
    (fixedReaderPostreaderDerivedCoefficientHom_eq_iff_values
      Γ L L' B ω T T' H Φ h Φ' h' P μ 0)

/-- **The postread original model-value quotient recovers the actual postread derived range.**
The native first isomorphism theorem and proved kernel equality give the
additive equivalence. The reader may kill nonzero original coefficients;
the quotient and range explicitly concern its postread values.

Source: derived here. -/
def fixedReaderPostreaderModelQuotientEquivDerivedRange :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker) ≃+
        (fixedReaderPostreaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h P).range := by
  rw [← fixedReaderPostreaderDerivedCoefficientHom_ker_eq_values
    Γ L L' B ω T T' H Φ h Φ' h' P]
  exact (fixedReaderPostreaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h P).quotientKerEquivRange

end CategoryTheory.Functor
