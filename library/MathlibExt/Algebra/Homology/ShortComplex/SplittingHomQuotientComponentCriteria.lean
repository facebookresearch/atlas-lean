/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotientNatTrans

/-!
# Local endpoint criteria for quotient transformations

For a natural transformation a : H → K, the quotient action is read as postcomposition with a
at S₃. Monicity, fixed-source surjectivity, a right inverse, or invertibility of that
component gives the stated local criterion.

Let C be preadditive and let S₁ → S₂ → S₃ be a short complex with splitting s.
Write f : S₁ → S₂, g : S₂ → S₃, r : S₂ → S₁ and σ : S₃ → S₂ for its maps,
retraction and section. Composition x⋆y means y∘x.
For a source P, set Q_S(P)=Hom(P,S₂)/ker(x↦x⋆g). The splitting identifies
this group with Hom(P,S₃) by ε_{s,P}([x])=x⋆g.


For u : Q → P write U_u([x])=[u⋆x]. For a row morphism φ : S → T write R_φ([x])=[x⋆φ₂]. An
additive functor H gives a splitting s_H of H(S) and functor map H̄([x])=[H(x)]. A
natural transformation a : H → K gives ā_{s,P}([x])=[x⋆a_{S₂}] on morphisms whose source lies in
the target category. The symbols in each statement use its displayed categories, objects and
local conditions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} (s : S.Splitting) {H K : C ⥤ D} [H.Additive] [K.Additive]
  (a : H ⟶ K) (P : D)

/-- Last-endpoint monicity earns injectivity on the fixed-source Hom quotient.

\(a_{S_3}\text{ monic}\Longrightarrow\overline a_{S,P}\text{ injective}\).

This holds for every short complex S: no splitting is needed. The split setting of this file is
the special case.

Source: derived here. -/
theorem homQuotientNatTrans_injective_of_mono_last
    [Mono (a.app S.X₃)] :
      Function.Injective (homQuotientNatTrans (S := S) a P) := by
  intro x y
  refine QuotientAddGroup.induction_on x (fun x => ?_)
  refine QuotientAddGroup.induction_on y (fun y => ?_)
  intro hxy
  rw [homQuotientNatTrans_mk, homQuotientNatTrans_mk] at hxy
  apply (homQuotient_mk_eq_iff (S := S.map H) x y).mpr
  have he := (homQuotient_mk_eq_iff (S := S.map K) _ _).mp hxy
  change (x ≫ a.app S.X₂) ≫ K.map S.g = (y ≫ a.app S.X₂) ≫ K.map S.g at he
  change x ≫ H.map S.g = y ≫ H.map S.g
  apply (cancel_mono (a.app S.X₃)).mp
  simp only [Category.assoc] at he ⊢
  rw [← a.naturality] at he
  exact he

include s in
/-- Point-map lifting at the last endpoint earns surjectivity on Hom quotients.

\((x\mapsto x\star a_{S_3})\text{ surjective}\Longrightarrow\overline a_{S,P}\text{
surjective}\).

Source: derived here. -/
theorem homQuotientNatTrans_surjective_of_endpoint
    (h : Function.Surjective (fun x : P ⟶ H.obj S.X₃ => x ≫ a.app S.X₃)) :
    Function.Surjective (homQuotientNatTrans (S := S) a P) := by
  intro y
  obtain ⟨x, hx⟩ := h (homQuotientEquiv (s.map K) P y)
  refine ⟨(homQuotientEquiv (s.map H) P).symm x, ?_⟩
  apply (homQuotientEquiv (s.map K) P).injective
  rw [homQuotientNatTrans_reader, AddEquiv.apply_symm_apply]
  exact hx

include s in
/-- A right inverse of the last endpoint map earns Hom quotient surjectivity.

\(r\star a_{S_3}=1\Longrightarrow\overline a_{S,P}\text{ surjective}\).

Source: derived here. -/
theorem homQuotientNatTrans_surjective_of_last_retraction
    (r : K.obj S.X₃ ⟶ H.obj S.X₃) (hr : r ≫ a.app S.X₃ = 𝟙 _) :
    Function.Surjective (homQuotientNatTrans (S := S) a P) := by
  apply homQuotientNatTrans_surjective_of_endpoint s a P
  intro y
  refine ⟨y ≫ r, ?_⟩
  change (y ≫ r) ≫ a.app S.X₃ = y
  rw [Category.assoc, hr, Category.comp_id]

include s in
/-- A last-endpoint isomorphism earns the Hom quotient bijection.

\(a_{S_3}\text{ invertible}\Longrightarrow\overline a_{S,P}\text{ bijective}\).

Source: derived here. -/
theorem homQuotientNatTrans_bijective_of_isIso_last
    [IsIso (a.app S.X₃)] :
      Function.Bijective (homQuotientNatTrans (S := S) a P) := by
  refine ⟨homQuotientNatTrans_injective_of_mono_last a P, ?_⟩
  exact homQuotientNatTrans_surjective_of_last_retraction s a P
    (inv (a.app S.X₃)) (IsIso.inv_hom_id _)

include s in
/-- Failure of fixed-source last-endpoint injectivity obstructs Hom quotient injectivity.

\((x\mapsto x\star a_{S_3})\text{ not injective}\Longrightarrow\overline a_{S,P}\text{ not
injective}\).

Source: derived here. -/
theorem homQuotientNatTrans_not_injective_of_endpoint
    (h : ¬ Function.Injective (fun x : P ⟶ H.obj S.X₃ => x ≫ a.app S.X₃)) :
    ¬ Function.Injective (homQuotientNatTrans (S := S) a P) := by
  intro hi
  apply h
  intro x y hxy
  have hq : homQuotientNatTrans (S := S) a P
      ((homQuotientEquiv (s.map H) P).symm x) =
    homQuotientNatTrans (S := S) a P
      ((homQuotientEquiv (s.map H) P).symm y) := by
    apply (homQuotientEquiv (s.map K) P).injective
    simpa only [homQuotientNatTrans_reader, AddEquiv.apply_symm_apply]
      using hxy
  exact (homQuotientEquiv (s.map H) P).symm.injective (hi hq)

end CategoryTheory.ShortComplex.Splitting
