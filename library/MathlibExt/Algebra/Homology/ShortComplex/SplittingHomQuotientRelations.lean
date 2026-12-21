/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomQuotient
public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomNaturality
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Representative equality and endpoint naturality

Classes agree precisely when their last endpoints agree, or their difference is in the first-
map image. Source and row maps preserve that equality, and the last row component describes
the Hom quotient reader.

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

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S T : ShortComplex C} (s : S.Splitting) (t : T.Splitting) {P Q : C}

/-- Point quotient representatives are equal exactly when their last endpoints agree.

\([x]=[y]\Longleftrightarrow x\star g=y\star g\).

Source: QuotientAddGroup.kerLift_injective.eq_iff.symm
(Mathlib/GroupTheory/QuotientGroup/Basic.lean). -/
theorem homQuotient_mk_eq_iff (x y : P ⟶ S.X₂) :
    (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) =
        QuotientAddGroup.mk y ↔ x ≫ S.g = y ≫ S.g := by
  exact (QuotientAddGroup.kerLift_injective (Preadditive.rightComp P S.g)).eq_iff.symm

include s in
/-- Point quotient equality is exactly ambiguity by a first-map morphism image.

\([x]=[y]\Longleftrightarrow\exists a,\ a\star f=x-y\).

Source: derived here. -/
theorem homQuotient_mk_eq_iff_first_difference (x y : P ⟶ S.X₂) :
    (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) =
        QuotientAddGroup.mk y ↔ ∃ a : P ⟶ S.X₁, a ≫ S.f = x - y := by
  rw [homQuotient_mk_eq_iff]
  exact comp_g_eq_iff_exists_comp_f_sub s P x y

/-- Source precomposition preserves Hom quotient representative equality.

\([x]=[y]\Longrightarrow[u\star x]=[u\star y]\).

Source: derived here. -/
theorem homQuotient_precomp_respects
    (u : Q ⟶ P) (x y : P ⟶ S.X₂)
    (h : (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) =
      QuotientAddGroup.mk y) :
    (QuotientAddGroup.mk (u ≫ x) : (Q ⟶ S.X₂) ⧸ ((Preadditive.rightComp Q S.g)).ker) =
      QuotientAddGroup.mk (u ≫ y) := by
  apply (homQuotient_mk_eq_iff _ _).mpr
  have he := (homQuotient_mk_eq_iff x y).mp h
  simpa only [Category.assoc] using congrArg (fun z => u ≫ z) he

/-- Every row map preserves Hom quotient representative equality.

\([x]=[y]\Longrightarrow[x\star\phi_2]=[y\star\phi_2]\).

Source: derived here. -/
theorem homQuotient_postcomp_respects
    (f : S ⟶ T) (x y : P ⟶ S.X₂)
    (h : (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) =
      QuotientAddGroup.mk y) :
    (QuotientAddGroup.mk (x ≫ f.τ₂) : (P ⟶ T.X₂) ⧸ ((Preadditive.rightComp P T.g)).ker) =
      QuotientAddGroup.mk (y ≫ f.τ₂) := by
  apply (homQuotient_mk_eq_iff _ _).mpr
  have he := (homQuotient_mk_eq_iff x y).mp h
  simpa only [Category.assoc, f.comm₂₃] using
    congrArg (fun z => z ≫ f.τ₃) he

/-- The row map retains the Hom quotient reader on every representative.

\(\epsilon_{t,P}([x\star\phi_2])=\epsilon_{s,P}([x])\star\phi_3\).

Source: derived here. -/
theorem homQuotient_postcomp_reader
    (f : S ⟶ T) (x : P ⟶ S.X₂) :
    homQuotientEquiv t P
        (QuotientAddGroup.mk (x ≫ f.τ₂) :
          (P ⟶ T.X₂) ⧸ ((Preadditive.rightComp P T.g)).ker) =
      homQuotientEquiv s P
        (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ ((Preadditive.rightComp P S.g)).ker) ≫ f.τ₃ := by
  rw [homQuotientEquiv_mk, homQuotientEquiv_mk,
    Category.assoc, f.comm₂₃, ← Category.assoc]

end CategoryTheory.ShortComplex.Splitting
