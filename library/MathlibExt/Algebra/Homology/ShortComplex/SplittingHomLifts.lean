/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Hom functors applied to split rows

Applying Hom(P,-) to the splitting gives a split row of abelian groups. Its section,
retraction and unique first-map lifts are postcomposition by the corresponding splitting
maps.

Let C be preadditive and let S₁ → S₂ → S₃ be a short complex with splitting s.
Write f : S₁ → S₂, g : S₂ → S₃, r : S₂ → S₁ and σ : S₃ → S₂ for its maps,
retraction and section. Composition x⋆y means y∘x.

-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S : ShortComplex C} (s : S.Splitting) (P : C)

local notation "H" => preadditiveCoyoneda.obj (Opposite.op P)

/-- The morphism functor uses the additive map of the splitting.

\(s_P:\operatorname{Hom}(P,S_\bullet)\text{ is the splitting obtained by applying
}\operatorname{Hom}(P,-)\text{ to }s\).

Source: derived here. -/
abbrev homSplitting : (S.map H).Splitting := s.map H

/-- The Hom row retraction is postcomposition with the retraction.

\(r_P(x)=x\star r\).

Source: derived here. -/
theorem homSplitting_r_apply (x : P ⟶ S.X₂) :
    (homSplitting s P).r x = x ≫ s.r := rfl

/-- The Hom row section is postcomposition with the section.

\(\sigma_P(x)=x\star\sigma\).

Source: derived here. -/
theorem homSplitting_s_apply (x : P ⟶ S.X₃) :
    (homSplitting s P).s x = x ≫ s.s := rfl

/-- Every morphism to the third object has an section lift.

\((x\star\sigma)\star g=x\).

Source: derived here. -/
theorem comp_section_comp_g (x : P ⟶ S.X₃) : (x ≫ s.s) ≫ S.g = x := by
  rw [Category.assoc, s.s_g, Category.comp_id]

/-- Middle morphisms killed by the last map have a first-map lift.

\((x\star r)\star f=x\quad\text{if }x\star g=0\).

Source: derived here. -/
theorem comp_retraction_comp_f (x : P ⟶ S.X₂) (hx : x ≫ S.g = 0) :
    (x ≫ s.r) ≫ S.f = x := by
  rw [Category.assoc, s.r_f, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, hx, Limits.zero_comp, sub_zero]

/-- Every morphism to the first object is recovered by the retraction.

\((x\star f)\star r=x\).

Source: derived here. -/
theorem comp_f_comp_retraction (x : P ⟶ S.X₁) : (x ≫ S.f) ≫ s.r = x := by
  rw [Category.assoc, s.f_r, Category.comp_id]


end CategoryTheory.ShortComplex.Splitting
