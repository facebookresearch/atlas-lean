/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Native exactness from an original middle contraction

For a short complex `X₁ → X₂ → X₃`, original reverse maps `r : X₂ → X₁` and
`s : X₃ → X₂` may satisfy `r ≫ f + g ≫ s = 𝟙 X₂`. The native kernel/cokernel
exactness criterion proves exactness from this middle identity alone. The first
map need not be monic and the second need not be epic.

Any additive coefficient maps the original middle identity, so its image row
is exact in an abelian target. No preservation of arbitrary exact sequences,
expected kernel comparison or complete short-exact splitting is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.NativeMiddleContraction

open CategoryTheory.Category CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- Original reverse maps contracting the middle object make a native short
complex exact. The native kernel inclusion followed by cokernel projection
vanishes by the original identity; neither endpoint section law, monicity nor
epicity is included among the hypotheses. -/
theorem exact_of_middle_contraction (S : ShortComplex D)
    (r : S.X₂ ⟶ S.X₁) (s : S.X₃ ⟶ S.X₂)
    (h : r ≫ S.f + S.g ≫ s = 𝟙 S.X₂) : S.Exact := by
  apply (S.exact_iff_kernel_ι_comp_cokernel_π_zero).2
  calc
    kernel.ι S.g ≫ cokernel.π S.f =
        kernel.ι S.g ≫ (r ≫ S.f + S.g ≫ s) ≫ cokernel.π S.f := by
      rw [h]
      simp only [Category.id_comp]
    _ = 0 := by
      simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
        cokernel.condition, comp_zero, kernel.condition_assoc, zero_comp, add_zero]

/-- An arbitrary additive coefficient retains the actual original middle
contraction identity. The coefficient maps the original reverse maps and both
row maps in their stated order, without an exactness or comparison-Iso premise. -/
@[reassoc]
theorem mapped_middle_identity (S : ShortComplex C)
    (r : S.X₂ ⟶ S.X₁) (s : S.X₃ ⟶ S.X₂)
    (h : r ≫ S.f + S.g ≫ s = 𝟙 S.X₂) (F : C ⥤ D) [F.Additive] :
    F.map r ≫ (S.map F).f + (S.map F).g ≫ F.map s = 𝟙 (F.obj S.X₂) := by
  have hh := congrArg F.map h
  simpa only [Functor.map_add, Functor.map_comp, Functor.map_id] using hh

/-- The coefficient image of an originally middle-contracted short complex
is exact in an abelian target. This is local exactness from the actual reverse
maps and original middle identity, not a claim that the arbitrary additive
coefficient preserves every exact row or maps endpoint sections to isomorphisms. -/
theorem mapped_exact_of_middle_contraction (S : ShortComplex C)
    (r : S.X₂ ⟶ S.X₁) (s : S.X₃ ⟶ S.X₂)
    (h : r ≫ S.f + S.g ≫ s = 𝟙 S.X₂) (F : C ⥤ D) [F.Additive] :
    (S.map F).Exact :=
  exact_of_middle_contraction (S.map F) (F.map r) (F.map s)
    (mapped_middle_identity S r s h F)

/-- Two successive additive coefficients retain the original middle identity
and give an exact final image row. The intermediate category only needs its
preadditive structure; no original or intermediate homology-preservation class
is required, and the final row is the native composite-functor image. -/
theorem composite_mapped_exact_of_middle_contraction
    {E : Type*} [Category* E] [Preadditive E]
    (S : ShortComplex C) (r : S.X₂ ⟶ S.X₁) (s : S.X₃ ⟶ S.X₂)
    (h : r ≫ S.f + S.g ≫ s = 𝟙 S.X₂)
    (F : C ⥤ E) (G : E ⥤ D) [F.Additive] [G.Additive] :
    (S.map (F ⋙ G)).Exact :=
  mapped_exact_of_middle_contraction S r s h (F ⋙ G)

end CategoryTheory.ShortComplex.NativeMiddleContraction
