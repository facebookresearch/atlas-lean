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

Let C be preadditive with a zero object, S₁ → S₂ → S₃ a short complex with splitting s, and P
a source object. Write f : S₁ → S₂, g : S₂ → S₃, r : S₂ → S₁ and σ : S₃ → S₂ for its maps,
retraction and section. The symbol x⋆y denotes diagrammatic composition (first x, then y),
matching Lean `x ≫ y`. Put G_{s,P}(x)=x⋆g and Q_s(P)=Hom(P,S₂)/ker G_{s,P}, with class [x]
and endpoint reader ε_{s,P}([x])=x⋆g. This is an endpoint Hom quotient; the homology of the
split row is zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S : ShortComplex C} (s : S.Splitting) (P : C)

local notation "H" => preadditiveCoyoneda.obj (Opposite.op P)

/-- The point functor uses the additive map of the supplied splitting.

\(s_P:\operatorname{Hom}(P,S_\bullet)\text{ is the splitting obtained by applying
}\operatorname{Hom}(P,-)\text{ to }s\).

Source: derived here. -/
abbrev originalPointSplitting : (S.map H).Splitting := s.map H

/-- The point-row retraction is postcomposition with the supplied retraction.

\(r_P(x)=x\star r\).

Source: derived here. -/
theorem originalPointSplitting_retraction (x : P ⟶ S.X₂) :
    (originalPointSplitting s P).r x = x ≫ s.r := rfl

/-- The point-row section is postcomposition with the supplied section.

\(\sigma_P(x)=x\star\sigma\).

Source: derived here. -/
theorem originalPointSplitting_section (x : P ⟶ S.X₃) :
    (originalPointSplitting s P).s x = x ≫ s.s := rfl

/-- Every last endpoint point has an supplied section lift.

\((x\star\sigma)\star g=x\).

Source: derived here. -/
theorem originalPoint_section_lift (x : P ⟶ S.X₃) : (x ≫ s.s) ≫ S.g = x := by
  rw [Category.assoc, s.s_g, Category.comp_id]

/-- Middle points killed by the last map have a supplied first-map lift.

\((x\star r)\star f=x\quad\text{if }x\star g=0\).

Source: derived here. -/
theorem originalPoint_kernel_lift (x : P ⟶ S.X₂) (hx : x ≫ S.g = 0) :
    (x ≫ s.r) ≫ S.f = x := by
  rw [Category.assoc, s.r_f, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, hx, Limits.zero_comp, sub_zero]

/-- Every first endpoint point is recovered by the supplied retraction.

\((x\star f)\star r=x\).

Source: derived here. -/
theorem originalPoint_retraction_lift (x : P ⟶ S.X₁) : (x ≫ S.f) ≫ s.r = x := by
  rw [Category.assoc, s.f_r, Category.comp_id]

/-- The supplied point-row retraction detects equality of first-map lifts.

\(x\star f=y\star f\Longrightarrow x=y\).

Source: derived here. -/
theorem originalPoint_first_lift_unique
    (x y : P ⟶ S.X₁) (h : x ≫ S.f = y ≫ S.f) : x = y := by
  have hw := congrArg (fun z : P ⟶ S.X₂ => z ≫ s.r) h
  simpa only [originalPoint_retraction_lift] using hw

end CategoryTheory.ShortComplex.Splitting
