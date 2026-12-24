/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingRetractionDefect

/-!
# Endpoint and defect coordinates of morphisms

For split short complexes, a morphism is determined by its first
endpoint, last endpoint and section defect. Its middle map is
`s.r ≫ p ≫ T.f + S.g ≫ q ≫ t.s + S.g ≫ d ≫ T.f`. This construction
and the endpoint-defect reader are inverse bijections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S T : ShortComplex C}

/-- A morphism is reconstructed from its endpoint maps and defect by `s.r ≫ f.τ₁ ≫ T.f + S.g ≫
f.τ₃ ≫ t.s + S.g ≫ sourceDefect s t f ≫ T.f`. -/
theorem middleMap_eq
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    f.τ₂ = s.r ≫ f.τ₁ ≫ T.f + S.g ≫ f.τ₃ ≫ t.s +
      S.g ≫ sourceDefect s t f ≫ T.f := by
  have hs := congrArg (fun z : S.X₂ ⟶ S.X₂ => z ≫ f.τ₂) s.id
  rw [Preadditive.add_comp, Category.id_comp] at hs
  have hd := sourceDefect_comp_f s t f
  have hsection : s.s ≫ f.τ₂ = f.τ₃ ≫ t.s + sourceDefect s t f ≫ T.f := by
    rw [hd]
    abel
  simp only [Category.assoc] at hs
  rw [← f.comm₁₂, hsection, Preadditive.comp_add] at hs
  simpa only [Category.assoc, add_assoc] using hs.symm

/-- Two short-complex morphisms are equal when their endpoint maps and section defects agree. -/
theorem hom_ext
    (s : S.Splitting) (t : T.Splitting) (f g : S ⟶ T)
    (h₁ : f.τ₁ = g.τ₁) (h₃ : f.τ₃ = g.τ₃)
    (hd : sourceDefect s t f = sourceDefect s t g) : f = g := by
  apply ShortComplex.Hom.ext h₁ ?_ h₃
  rw [middleMap_eq s t f,
    middleMap_eq s t g, h₁, h₃, hd]

/-- The middle map determined by endpoint maps `p`, `q` and defect `d` is `s.r ≫ p ≫ T.f + S.g ≫
q ≫ t.s + S.g ≫ d ≫ T.f`. -/
def middleMap
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) : S.X₂ ⟶ T.X₂ :=
  s.r ≫ p ≫ T.f + S.g ≫ q ≫ t.s + S.g ≫ d ≫ T.f

/-- The constructed middle map has first endpoint `p`. -/
theorem middleMap_first
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    S.f ≫ middleMap s t p q d = p ≫ T.f := by
  simp only [middleMap, Preadditive.comp_add, ← Category.assoc,
    s.f_r, S.zero, Category.id_comp, Limits.zero_comp, add_zero]

/-- The constructed middle map has last endpoint `q`. -/
theorem middleMap_last
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    middleMap s t p q d ≫ T.g = S.g ≫ q := by
  simp only [middleMap, Preadditive.add_comp, Category.assoc,
    T.zero, t.s_g, Category.comp_id, Limits.comp_zero, zero_add, add_zero]

/-- Construct a short-complex morphism from its first endpoint, last endpoint and section
defect. -/
def homMk
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) : S ⟶ T :=
  ShortComplex.homMk p (middleMap s t p q d) q
    (middleMap_first s t p q d).symm
    (middleMap_last s t p q d)

/-- The constructed morphism has endpoint maps `p` and `q`. -/
theorem homMk_endpoints
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    (homMk s t p q d).τ₁ = p ∧ (homMk s t p q d).τ₃ = q := ⟨rfl, rfl⟩

/-- The constructed morphism has defect `d`. -/
theorem sourceDefect_homMk
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    sourceDefect s t (homMk s t p q d) = d := by
  change (s.s ≫ middleMap s t p q d - q ≫ t.s) ≫ t.r = d
  simp only [middleMap, Preadditive.comp_add, Category.assoc,
    s.s_r_assoc, s.s_g_assoc, Limits.zero_comp, Category.id_comp, zero_add,
    add_sub_cancel_left, t.f_r, Category.comp_id]

/-- Every short-complex morphism is reconstructed from its endpoint maps and section defect. -/
theorem homMk_self
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    homMk s t f.τ₁ f.τ₃ (sourceDefect s t f) = f := by
  apply ShortComplex.Hom.ext
  · rfl
  · exact (middleMap_eq s t f).symm
  · rfl

/-- Short-complex morphisms are in bijection with their two endpoint maps and defect after
choosing two splittings. -/
def homEquiv (s : S.Splitting) (t : T.Splitting) :
    (S ⟶ T) ≃ (S.X₁ ⟶ T.X₁) × (S.X₃ ⟶ T.X₃) × (S.X₃ ⟶ T.X₁) where
  toFun f := (f.τ₁, f.τ₃, sourceDefect s t f)
  invFun x := homMk s t x.1 x.2.1 x.2.2
  left_inv := homMk_self s t
  right_inv x := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · exact sourceDefect_homMk s t x.1 x.2.1 x.2.2

end CategoryTheory.ShortComplex.Splitting
