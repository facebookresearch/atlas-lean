/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointImageQuotient
public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointHomNaturality

/-!
# Representative equality and endpoint naturality

Classes agree precisely when their last endpoints agree, or their difference is in the first-
map image. Source and row maps preserve that equality, and the last row component describes
the endpoint reader.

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

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S T : ShortComplex C} (s : S.Splitting) (t : T.Splitting) {P Q : C}

/-- Point quotient representatives are equal exactly when their last endpoints agree.

\([x]=[y]\Longleftrightarrow x\star g=y\star g\).

Source: derived here. -/
theorem originalPointQuotient_mk_eq_iff (x y : P ⟶ S.X₂) :
    (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) =
        QuotientAddGroup.mk y ↔ x ≫ S.g = y ≫ S.g := by
  constructor
  · intro h
    have hw := congrArg (originalPointQuotientEquiv s P) h
    simpa only [originalPointQuotientEquiv_mk] using hw
  · intro h
    apply (originalPointQuotientEquiv s P).injective
    simpa only [originalPointQuotientEquiv_mk] using h

/-- Point quotient equality is exactly ambiguity by an first-map point image.

\([x]=[y]\Longleftrightarrow\exists a,\ a\star f=x-y\).

Source: derived here. -/
theorem originalPointQuotient_mk_eq_iff_first_difference (x y : P ⟶ S.X₂) :
    (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) =
        QuotientAddGroup.mk y ↔ ∃ a : P ⟶ S.X₁, a ≫ S.f = x - y := by
  rw [originalPointQuotient_mk_eq_iff]
  exact originalPoint_same_endpoint_iff_first_difference s P x y

/-- Source precomposition preserves point quotient representative equality.

\([x]=[y]\Longrightarrow[u\star x]=[u\star y]\).

Source: derived here. -/
theorem originalPointQuotient_source_respects
    (u : Q ⟶ P) (x y : P ⟶ S.X₂)
    (h : (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) =
      QuotientAddGroup.mk y) :
    (QuotientAddGroup.mk (u ≫ x) : (Q ⟶ S.X₂) ⧸ (originalPointLastMap s Q).ker) =
      QuotientAddGroup.mk (u ≫ y) := by
  apply (originalPointQuotient_mk_eq_iff s _ _).mpr
  have he := (originalPointQuotient_mk_eq_iff s x y).mp h
  simpa only [Category.assoc] using congrArg (fun z => u ≫ z) he

/-- Every row map preserves point quotient representative equality.

\([x]=[y]\Longrightarrow[x\star\phi_2]=[y\star\phi_2]\).

Source: derived here. -/
theorem originalPointQuotient_row_respects
    (f : S ⟶ T) (x y : P ⟶ S.X₂)
    (h : (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) =
      QuotientAddGroup.mk y) :
    (QuotientAddGroup.mk (x ≫ f.τ₂) : (P ⟶ T.X₂) ⧸ (originalPointLastMap t P).ker) =
      QuotientAddGroup.mk (y ≫ f.τ₂) := by
  apply (originalPointQuotient_mk_eq_iff t _ _).mpr
  have he := (originalPointQuotient_mk_eq_iff s x y).mp h
  simpa only [Category.assoc, f.comm₂₃] using
    congrArg (fun z => z ≫ f.τ₃) he

/-- The row map retains the point quotient reader on every representative.

\(\epsilon_{t,P}([x\star\phi_2])=\epsilon_{s,P}([x])\star\phi_3\).

Source: derived here. -/
theorem originalPointQuotient_row_reader
    (f : S ⟶ T) (x : P ⟶ S.X₂) :
    originalPointQuotientEquiv t P
        (QuotientAddGroup.mk (x ≫ f.τ₂) :
          (P ⟶ T.X₂) ⧸ (originalPointLastMap t P).ker) =
      originalPointQuotientEquiv s P
        (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) ≫ f.τ₃ := by
  rw [originalPointQuotientEquiv_mk, originalPointQuotientEquiv_mk,
    Category.assoc, f.comm₂₃, ← Category.assoc]

end CategoryTheory.ShortComplex.Splitting
