/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointFunctorTransformation

/-!
# Local endpoint criteria for quotient transformations

For a natural transformation a : H → K, the quotient action is read as postcomposition with a
at S₃. Monicity, fixed-source surjectivity, a right inverse, or invertibility of that
component gives the stated local criterion.

Let C be preadditive with a zero object, S₁ → S₂ → S₃ a short complex with splitting s, and P
a source object. Write f : S₁ → S₂, g : S₂ → S₃, r : S₂ → S₁ and σ : S₃ → S₂ for its maps,
retraction and section. The symbol x⋆y denotes diagrammatic composition (first x, then y),
matching Lean `x ≫ y`. Put G_{s,P}(x)=x⋆g and Q_s(P)=Hom(P,S₂)/ker G_{s,P}, with class [x]
and endpoint reader ε_{s,P}([x])=x⋆g. This is an endpoint Hom quotient; the homology of the
split row is zero.

For u : Q → P write U_u([x])=[u⋆x]. For a row morphism φ : S → T write R_φ([x])=[x⋆φ₂]. An
additive functor H gives a splitting s_H of H(S) and coefficient map H̄([x])=[H(x)]. A
natural transformation a : H → K gives ā_{s,P}([x])=[x⋆a_{S₂}] on points whose source lies in
the target category. The symbols in each statement use its displayed categories, objects and
local conditions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {S : ShortComplex C} (s : S.Splitting) {H K : C ⥤ D} [H.Additive] [K.Additive]
  (a : H ⟶ K) (P : D)

/-- Last-endpoint monicity earns injectivity on the fixed-source point quotient.

\(a_{S_3}\text{ monic}\Longrightarrow\overline a_{s,P}\text{ injective}\).

Source: derived here. -/
theorem originalPointQuotientFunctorTransformation_injective_of_mono_last
    [Mono (a.app S.X₃)] :
      Function.Injective (originalPointQuotientFunctorTransformation s a P) := by
  intro x y h
  apply (originalPointQuotientEquiv (s.map H) P).injective
  apply (cancel_mono (a.app S.X₃)).mp
  have hw := congrArg (originalPointQuotientEquiv (s.map K) P) h
  simpa only [originalPointQuotientFunctorTransformation_reader] using hw

/-- Point-map lifting at the last endpoint earns surjectivity on point quotients.

\((x\mapsto x\star a_{S_3})\text{ surjective}\Longrightarrow\overline a_{s,P}\text{
surjective}\).

Source: derived here. -/
theorem originalPointQuotientFunctorTransformation_surjective_of_endpoint
    (h : Function.Surjective (fun x : P ⟶ H.obj S.X₃ => x ≫ a.app S.X₃)) :
    Function.Surjective (originalPointQuotientFunctorTransformation s a P) := by
  intro y
  obtain ⟨x, hx⟩ := h (originalPointQuotientEquiv (s.map K) P y)
  refine ⟨(originalPointQuotientEquiv (s.map H) P).symm x, ?_⟩
  apply (originalPointQuotientEquiv (s.map K) P).injective
  rw [originalPointQuotientFunctorTransformation_reader, AddEquiv.apply_symm_apply, hx]

/-- An right inverse of the last endpoint map earns point quotient surjectivity.

\(r\star a_{S_3}=1\Longrightarrow\overline a_{s,P}\text{ surjective}\).

Source: derived here. -/
theorem originalPointQuotientFunctorTransformation_surjective_of_last_retraction
    (r : K.obj S.X₃ ⟶ H.obj S.X₃) (hr : r ≫ a.app S.X₃ = 𝟙 _) :
    Function.Surjective (originalPointQuotientFunctorTransformation s a P) := by
  apply originalPointQuotientFunctorTransformation_surjective_of_endpoint s a P
  intro y
  refine ⟨y ≫ r, ?_⟩
  rw [Category.assoc, hr, Category.comp_id]

/-- An last-endpoint isomorphism earns the point quotient bijection.

\(a_{S_3}\text{ invertible}\Longrightarrow\overline a_{s,P}\text{ bijective}\).

Source: derived here. -/
theorem originalPointQuotientFunctorTransformation_bijective_of_isIso_last
    [IsIso (a.app S.X₃)] :
      Function.Bijective (originalPointQuotientFunctorTransformation s a P) := by
  refine ⟨originalPointQuotientFunctorTransformation_injective_of_mono_last s a P, ?_⟩
  exact originalPointQuotientFunctorTransformation_surjective_of_last_retraction s a P
    (inv (a.app S.X₃)) (IsIso.inv_hom_id _)

/-- Failure of fixed-source last-endpoint injectivity obstructs point quotient injectivity.

\((x\mapsto x\star a_{S_3})\text{ not injective}\Longrightarrow\overline a_{s,P}\text{ not
injective}\).

Source: derived here. -/
theorem originalPointQuotientFunctorTransformation_not_injective_of_endpoint
    (h : ¬ Function.Injective (fun x : P ⟶ H.obj S.X₃ => x ≫ a.app S.X₃)) :
    ¬ Function.Injective (originalPointQuotientFunctorTransformation s a P) := by
  intro hi
  apply h
  intro x y hxy
  have hq : originalPointQuotientFunctorTransformation s a P
      ((originalPointQuotientEquiv (s.map H) P).symm x) =
    originalPointQuotientFunctorTransformation s a P
      ((originalPointQuotientEquiv (s.map H) P).symm y) := by
    apply (originalPointQuotientEquiv (s.map K) P).injective
    simpa only [originalPointQuotientFunctorTransformation_reader, AddEquiv.apply_symm_apply]
      using hxy
  exact (originalPointQuotientEquiv (s.map H) P).symm.injective (hi hq)

end CategoryTheory.ShortComplex.Splitting
