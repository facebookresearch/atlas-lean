/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Independence

/-!
# Recognizing morphisms by clearing denominators

For realizations in a Deligne–Faltings chart, a morphism respecting clearing at one common
refinement is the unique normalized comparison. Such comparisons compose, invert, and respect
transport along equalities of weights.
-/

@[expose] public noncomputable section
open CategoryTheory Algebra AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts DeligneFaltingsCategories ParabolicSheafCategories
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {P : CommMonCat.{u}} {D : DeligneFaltingsChart X P}
variable {v w z : Groupification P}

/-- Replace an index expression without changing the numerator or denominator. -/
def Rep.rename (r : Rep v) (h : v = w) : Rep w := ⟨r.num, r.den, h ▸ r.spec⟩

/-- A change of weight expression leaves the clearing isomorphism unchanged. -/
def Realization.rename {r : Rep v} (H : Realization D r) (h : v = w) :
    Realization D (r.rename h) := ⟨H.line, H.invertible, H.clear⟩

/-- The morphism is the denominator-clearing comparison, possibly across equal indices. -/
def Tracks {r : Rep v} {s : Rep w} (H : Realization D r) (K : Realization D s)
    (f : H.line ⟶ K.line) : Prop := ∃ h : w = v, f = (H.compare (K.rename h)).hom

namespace Tracks

/-- The common-denominator isomorphism is a normalized comparison. -/
lemma compare {r s : Rep w} (H : Realization D r) (K : Realization D s) :
    Tracks H K (H.compare K).hom := ⟨rfl, rfl⟩

/-- Two normalized comparisons between the same realizations agree. -/
lemma unique {r : Rep v} {s : Rep w} {H : Realization D r} {K : Realization D s}
    {f g : H.line ⟶ K.line} (hf : Tracks H K f) (hg : Tracks H K g) : f = g :=
  hf.choose_spec.trans hg.choose_spec.symm

/-- Normalized comparisons are closed under composition. -/
lemma trans {r : Rep v} {s : Rep w} {t : Rep z} {H : Realization D r} {K : Realization D s}
    {T : Realization D t} {f : H.line ⟶ K.line} {g : K.line ⟶ T.line}
    (hf : Tracks H K f) (hg : Tracks K T g) : Tracks H T (f ≫ g) := by
  rcases hf with ⟨e, h₁⟩
  rcases hg with ⟨e', h₂⟩
  cases e'; cases e
  change f = (H.compare K).hom at h₁
  change g = (K.compare T).hom at h₂
  refine ⟨rfl, ?_⟩
  change f ≫ g = (H.compare T).hom
  rw [h₁, h₂, H.compare_trans]

/-- The identity of a realization is a normalized comparison. -/
lemma id {r : Rep w} (H : Realization D r) : Tracks H H (𝟙 H.line) := by
  refine ⟨rfl, ?_⟩
  change 𝟙 H.line = (H.compare H).hom
  apply (cancel_mono (H.compare H).hom).mp
  exact (Category.id_comp (H.compare H).hom).trans (H.compare_trans H H).symm

/-- The inverse of a normalized isomorphism is normalized. -/
lemma inv {r : Rep v} {s : Rep w} {H : Realization D r} {K : Realization D s}
    {e : H.line ≅ K.line} (h : Tracks H K e.hom) : Tracks K H e.inv := by
  obtain ⟨h, he⟩ := h
  subst w
  change e.hom = (H.compare K).hom at he
  refine ⟨rfl, ?_⟩
  change e.inv = (K.compare H).hom
  apply (cancel_epi e.hom).mp
  rw [e.hom_inv_id, he, H.compare_trans]
  exact (id H).choose_spec

/-- A morphism intertwining the clearing maps at one common refinement is normalized. -/
lemma of_common {r s t : Rep w} (H : Realization D r) (K : Realization D s)
    (i : r ⟶ t) (j : s ⟶ t) (f : H.line ⟶ K.line)
    (h : tensorMap f (𝟙 (D.module t.den)) ≫ (K.along j).clear.hom = (H.along i).clear.hom) :
    Tracks H K f := ⟨rfl, (H.compareAt_unique K i j f h).trans
      (H.compareAt_independent K i j (IsFiltered.leftToMax r s) (IsFiltered.rightToMax r s))⟩

/-- A normalized comparison intertwines the two clearing maps at every common refinement. -/
lemma clear {r s t : Rep w} {H : Realization D r} {K : Realization D s} {f : H.line ⟶ K.line}
    (a : Tracks H K f) (i : r ⟶ t) (j : s ⟶ t) :
    tensorMap f (𝟙 (D.module t.den)) ≫ (K.along j).clear.hom = (H.along i).clear.hom := by
  have h : f = (H.compareAt K i j).hom := a.choose_spec.trans
    (H.compareAt_independent K _ _ i j)
  rw [h]; exact H.compareAt_spec K i j

/-- Refinement is represented by the identity on the underlying line. -/
lemma along {r s : Rep w} (H : Realization D r) (i : r ⟶ s) : Tracks H (H.along i) (𝟙 H.line) := by
  apply of_common H (H.along i) i (𝟙 s)
  erw [tensorMap_id, Category.id_comp, H.clear_along_comp i (𝟙 s), Category.comp_id]

/-- At a fixed representative it suffices to check the original clearing maps. -/
lemma of_equal_rep {r : Rep w} (H K : Realization D r) (f : H.line ⟶ K.line)
    (h : tensorMap f (𝟙 (D.module r.den)) ≫ K.clear.hom = H.clear.hom) : Tracks H K f :=
  of_common H K (𝟙 r) (𝟙 r) f (H.compat_along K f h (𝟙 r))

/-- If the target represents a refinement of the source, its own denominator suffices. -/
lemma of_along_clear {r s : Rep w} (H : Realization D r) (K : Realization D s) (i : r ⟶ s)
    (f : H.line ⟶ K.line)
    (h : tensorMap f (𝟙 (D.module s.den)) ≫ K.clear.hom = (H.along i).clear.hom) : Tracks H K f :=
      by
  apply of_common H K i (𝟙 s)
  have h' := (H.along i).compat_along K f h (𝟙 s)
  refine h'.trans ?_
  erw [H.clear_along_comp i (𝟙 s), Category.comp_id]

/-- Transport of matching numerator and denominator labels suffices to recognize a comparison. -/
lemma of_labels {r : Rep v} {s : Rep w} (H : Realization D r) (K : Realization D s)
    (hn : r.num = s.num) (hd : r.den = s.den) (f : H.line ⟶ K.line)
    (h : tensorMap f (eqToHom (congrArg D.module hd)) ≫ K.clear.hom =
      H.clear.hom ≫ eqToHom (congrArg D.module hn)) : Tracks H K f := by
  have hweight : v = w := mul_right_cancel (r.spec.trans ((congrArg GrothendieckGroup.of hn).trans
    (by simpa only [← hd] using s.spec.symm)))
  subst w
  have hrs : r = s := by cases r; cases s; congr
  subst s
  apply of_equal_rep
  simpa only [eqToHom_refl, Category.comp_id] using h

end Tracks
end FractionDescent
end
