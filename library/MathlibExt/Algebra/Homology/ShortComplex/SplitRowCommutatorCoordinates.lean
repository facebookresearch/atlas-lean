/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMorphismComposition

/-!
# Commutation of split-row endomorphisms in endpoint and defect coordinates

Let C be preadditive and let s split S₁ → S₂ → S₃. Write r and σ for its
retraction and section, and use diagrammatic composition ⋆. For endomorphisms
f, g of S, let p_f=f.τ₁, q_f=f.τ₃ and d_f=sourceDefect s s f, and similarly
for g. Their ordered composite defects are d_f⋆p_g+q_f⋆d_g and
d_g⋆p_f+q_g⋆d_f. These give the third equation in the commutation criterion.

For a middle point x:P→S₂, write a=x⋆r and y=x⋆S.g. The two ordered actions
on x have first-coordinate difference a⋆(p_f⋆p_g-p_g⋆p_f) plus y times the
ordered defect difference, and last-coordinate difference y⋆(q_f⋆q_g-q_g⋆q_f).
The splitting detects equality from those two coordinates, without imposing
projectivity, a zero object or a commutation assumption on f and g.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.Splitting

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable {S T : ShortComplex C}

private lemma point_postcomp_first_coordinate
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) {P : C} (x : P ⟶ S.X₂) :
    (x ≫ f.τ₂) ≫ t.r =
      (x ≫ s.r) ≫ f.τ₁ + (x ≫ S.g) ≫ sourceDefect s t f := by
  rw [middleMap_eq s t f]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    t.f_r, t.s_r, Category.comp_id, Limits.comp_zero, add_zero]

private lemma split_point_coordinate_eq_iff
    (s : S.Splitting) {P : C} (x z : P ⟶ S.X₂) :
    x = z ↔ x ≫ s.r = z ≫ s.r ∧ x ≫ S.g = z ≫ S.g := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hr, hg⟩
    have hx := congrArg (fun a : S.X₂ ⟶ S.X₂ => x ≫ a) s.id
    have hz := congrArg (fun a : S.X₂ ⟶ S.X₂ => z ≫ a) s.id
    rw [Preadditive.comp_add, Category.comp_id] at hx hz
    have h : x ≫ s.r ≫ S.f + x ≫ S.g ≫ s.s =
        z ≫ s.r ≫ S.f + z ≫ S.g ≫ s.s := by
      simpa only [Category.assoc] using
        congrArg₂ (fun a b => a ≫ S.f + b ≫ s.s) hr hg
    exact hx.symm.trans (h.trans hz)

/-- Split-row endomorphisms commute exactly when their endpoint composites and composite
defects agree.
\(f\star g=g\star f\) if and only if \(p_f p_g=p_g p_f\), \(q_f q_g=q_g q_f\),
and \(d_f p_g+q_f d_g=d_g p_f+q_g d_f\), with diagrammatic products.

Source: derived here. -/
theorem endomorphisms_commute_iff_coordinates
    (s : S.Splitting) (f g : S ⟶ S) :
    f ≫ g = g ≫ f ↔
      f.τ₁ ≫ g.τ₁ = g.τ₁ ≫ f.τ₁ ∧
      f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃ ∧
      sourceDefect s s f ≫ g.τ₁ + f.τ₃ ≫ sourceDefect s s g =
        sourceDefect s s g ≫ f.τ₁ + g.τ₃ ≫ sourceDefect s s f := by
  constructor
  · intro h
    refine ⟨congrArg ShortComplex.Hom.τ₁ h, congrArg ShortComplex.Hom.τ₃ h, ?_⟩
    simpa only [sourceDefect_comp] using congrArg (sourceDefect s s) h
  · rintro ⟨hp, hq, hd⟩
    apply hom_ext s s
    · exact hp
    · exact hq
    · simpa only [sourceDefect_comp] using hd

/-- The first-coordinate difference of the two ordered point actions is the endpoint
commutator plus the composite-defect difference.
For \(a=x\star r\), \(y=x\star S.g\), it is
\(a(p_f p_g-p_g p_f)+y(d_f p_g+q_f d_g-d_g p_f-q_g d_f)\).

Source: derived here. -/
theorem point_commutator_first_coordinate
    (s : S.Splitting) (f g : S ⟶ S) {P : C} (x : P ⟶ S.X₂) :
    (((x ≫ f.τ₂) ≫ g.τ₂) - ((x ≫ g.τ₂) ≫ f.τ₂)) ≫ s.r =
      (x ≫ s.r) ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) +
        (x ≫ S.g) ≫
          (sourceDefect s s f ≫ g.τ₁ + f.τ₃ ≫ sourceDefect s s g -
            (sourceDefect s s g ≫ f.τ₁ + g.τ₃ ≫ sourceDefect s s f)) := by
  have hfg := point_postcomp_first_coordinate s s (f ≫ g) x
  have hgf := point_postcomp_first_coordinate s s (g ≫ f) x
  simp only [ShortComplex.comp_τ₁, ShortComplex.comp_τ₂, sourceDefect_comp] at hfg hgf
  calc
    (((x ≫ f.τ₂) ≫ g.τ₂) - ((x ≫ g.τ₂) ≫ f.τ₂)) ≫ s.r =
        (x ≫ (f.τ₂ ≫ g.τ₂)) ≫ s.r - (x ≫ (g.τ₂ ≫ f.τ₂)) ≫ s.r := by
      simp only [Preadditive.sub_comp, Category.assoc]
    _ = ((x ≫ s.r) ≫ (f.τ₁ ≫ g.τ₁) +
          (x ≫ S.g) ≫ (sourceDefect s s f ≫ g.τ₁ + f.τ₃ ≫ sourceDefect s s g)) -
        ((x ≫ s.r) ≫ (g.τ₁ ≫ f.τ₁) +
          (x ≫ S.g) ≫ (sourceDefect s s g ≫ f.τ₁ + g.τ₃ ≫ sourceDefect s s f)) := by
      rw [hfg, hgf]
    _ = _ := by
      rw [Preadditive.comp_sub, Preadditive.comp_sub]
      abel

/-- The last-coordinate difference of the ordered point actions is the endpoint
commutator applied to the last point.
It is \(y(q_f q_g-q_g q_f)\), where \(y=x\star S.g\).

Source: derived here. -/
theorem point_commutator_last_coordinate
    (f g : S ⟶ S) {P : C} (x : P ⟶ S.X₂) :
    (((x ≫ f.τ₂) ≫ g.τ₂) - ((x ≫ g.τ₂) ≫ f.τ₂)) ≫ S.g =
      (x ≫ S.g) ≫ (f.τ₃ ≫ g.τ₃ - g.τ₃ ≫ f.τ₃) := by
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
    g.comm₂₃, f.comm₂₃]

/-- Two row actions commute on a middle point exactly when their first and last
coordinate differences vanish.
The criterion is local to x; the row endomorphisms need not commute on other points.

Source: derived here. -/
theorem point_actions_commute_iff_coordinates
    (s : S.Splitting) (f g : S ⟶ S) {P : C} (x : P ⟶ S.X₂) :
    (x ≫ f.τ₂) ≫ g.τ₂ = (x ≫ g.τ₂) ≫ f.τ₂ ↔
      (x ≫ s.r) ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) +
        (x ≫ S.g) ≫
          (sourceDefect s s f ≫ g.τ₁ + f.τ₃ ≫ sourceDefect s s g -
            (sourceDefect s s g ≫ f.τ₁ + g.τ₃ ≫ sourceDefect s s f)) = 0 ∧
      (x ≫ S.g) ≫ (f.τ₃ ≫ g.τ₃ - g.τ₃ ≫ f.τ₃) = 0 := by
  constructor
  · intro h
    have hz : ((x ≫ f.τ₂) ≫ g.τ₂) - ((x ≫ g.τ₂) ≫ f.τ₂) = 0 :=
      sub_eq_zero.mpr h
    have hr := congrArg (fun a : P ⟶ S.X₂ => a ≫ s.r) hz
    have hg := congrArg (fun a : P ⟶ S.X₂ => a ≫ S.g) hz
    rw [point_commutator_first_coordinate s, Limits.zero_comp] at hr
    rw [point_commutator_last_coordinate, Limits.zero_comp] at hg
    exact ⟨hr, hg⟩
  · rintro ⟨hr, hg⟩
    apply (split_point_coordinate_eq_iff s _ _).2
    constructor
    · apply sub_eq_zero.mp
      rw [← Preadditive.sub_comp, point_commutator_first_coordinate s]
      exact hr
    · apply sub_eq_zero.mp
      rw [← Preadditive.sub_comp, point_commutator_last_coordinate]
      exact hg

/-- When the last endpoint maps commute, the first-coordinate obstruction is the
only condition for commutation on a fixed lift.
This uses endpoint commutation as data, without assuming the row actions commute.

Source: derived here. -/
theorem point_actions_commute_iff_first_obstruction
    (s : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) {P : C} (x : P ⟶ S.X₂) :
    (x ≫ f.τ₂) ≫ g.τ₂ = (x ≫ g.τ₂) ≫ f.τ₂ ↔
      (x ≫ s.r) ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) +
        (x ≫ S.g) ≫
          (sourceDefect s s f ≫ g.τ₁ + f.τ₃ ≫ sourceDefect s s g -
            (sourceDefect s s g ≫ f.τ₁ + g.τ₃ ≫ sourceDefect s s f)) = 0 := by
  rw [point_actions_commute_iff_coordinates s, hq, sub_self, Limits.comp_zero, and_true]

end CategoryTheory.ShortComplex.Splitting
