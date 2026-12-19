/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingRetractionDefect

/-!
# Actual original split-row morphisms from endpoint maps and source defects

Two supplied native splittings identify an original middle morphism
by its first endpoint, last endpoint and actual section defect. Native
splitting identities reconstruct that middle morphism. Conversely,
two endpoint maps and a chosen endpoint Hom coefficient construct an
actual native short-complex morphism, with its source defect recovered
by original section/retraction equations. These are earned coordinate
maps, not desired original morphism or isomorphism premises.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S T : ShortComplex C}

/-- Native original splitting identities reconstruct every middle source morphism. -/
theorem originalMiddleMap_reconstruction
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    f.τ₂ = s.r ≫ f.τ₁ ≫ T.f + S.g ≫ f.τ₃ ≫ t.s +
      S.g ≫ originalSourceDefect s t f ≫ T.f := by
  have hs := congrArg (fun z : S.X₂ ⟶ S.X₂ => z ≫ f.τ₂) s.id
  rw [Preadditive.add_comp, Category.id_comp, Category.assoc, ← f.comm₁₂] at hs
  have hd := originalSourceDefect_comp_f s t f
  have hsection : s.s ≫ f.τ₂ = f.τ₃ ≫ t.s + originalSourceDefect s t f ≫ T.f := by
    rw [hd]
    abel
  rw [Category.assoc, hsection, Preadditive.comp_add] at hs
  simp only [Category.assoc] at hs ⊢
  exact hs.symm

/-- Actual original split-row source maps are equal when endpoints and native defects agree. -/
theorem originalMorphism_ext_endpoints_defect
    (s : S.Splitting) (t : T.Splitting) (f g : S ⟶ T)
    (h₁ : f.τ₁ = g.τ₁) (h₃ : f.τ₃ = g.τ₃)
    (hd : originalSourceDefect s t f = originalSourceDefect s t g) : f = g := by
  apply ShortComplex.Hom.ext h₁ ?_ h₃
  rw [originalMiddleMap_reconstruction s t f,
    originalMiddleMap_reconstruction s t g, h₁, h₃, hd]

/-- Original endpoint maps and a defect coefficient construct an actual middle map. -/
def originalMiddleMap
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) : S.X₂ ⟶ T.X₂ :=
  s.r ≫ p ≫ T.f + S.g ≫ q ≫ t.s + S.g ≫ d ≫ T.f

/-- The actual original middle construction retains its first endpoint square. -/
theorem originalMiddleMap_first
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    S.f ≫ originalMiddleMap s t p q d = p ≫ T.f := by
  simp only [originalMiddleMap, Preadditive.comp_add, ← Category.assoc,
    s.f_r, S.zero, Category.id_comp, Limits.zero_comp, add_zero]

/-- The actual original middle construction retains its last endpoint square. -/
theorem originalMiddleMap_last
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    originalMiddleMap s t p q d ≫ T.g = S.g ≫ q := by
  simp only [originalMiddleMap, Preadditive.add_comp, Category.assoc,
    T.zero, t.s_g, Category.comp_id, Limits.comp_zero, zero_add, add_zero]

/-- Original endpoint and defect coordinates give the actual native short-complex morphism. -/
def originalMorphism
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) : S ⟶ T :=
  ShortComplex.homMk p (originalMiddleMap s t p q d) q
    (originalMiddleMap_first s t p q d).symm
    (originalMiddleMap_last s t p q d)

/-- Original supplied endpoint maps are retained literally by the native morphism construction. -/
theorem originalMorphism_endpoints
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    (originalMorphism s t p q d).τ₁ = p ∧ (originalMorphism s t p q d).τ₃ = q := ⟨rfl, rfl⟩

/-- The actual original native morphism reconstructs its supplied source-defect coordinate. -/
theorem originalMorphism_defect
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    originalSourceDefect s t (originalMorphism s t p q d) = d := by
  change (s.s ≫ originalMiddleMap s t p q d - q ≫ t.s) ≫ t.r = d
  simp only [originalMiddleMap, Preadditive.comp_add, ← Category.assoc,
    s.s_r, s.s_g, Limits.zero_comp, Category.id_comp, zero_add,
    add_sub_cancel_left, Category.assoc, t.f_r, Category.comp_id]

/-- Every actual original source morphism is reconstructed from endpoints and its
supplied defect. -/
theorem originalMorphism_reconstruct
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    originalMorphism s t f.τ₁ f.τ₃ (originalSourceDefect s t f) = f := by
  apply ShortComplex.Hom.ext
  · rfl
  · exact (originalMiddleMap_reconstruction s t f).symm
  · rfl

/-- Actual original split-row morphisms are equivalent to endpoint and defect coordinates. -/
def originalMorphismCoordinates (s : S.Splitting) (t : T.Splitting) :
    (S ⟶ T) ≃ (S.X₁ ⟶ T.X₁) × (S.X₃ ⟶ T.X₃) × (S.X₃ ⟶ T.X₁) where
  toFun f := (f.τ₁, f.τ₃, originalSourceDefect s t f)
  invFun x := originalMorphism s t x.1 x.2.1 x.2.2
  left_inv := originalMorphism_reconstruct s t
  right_inv x := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · exact originalMorphism_defect s t x.1 x.2.1 x.2.2

end CategoryTheory.ShortComplex.Splitting
