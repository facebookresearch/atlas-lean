/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Reflection by actual retract coverage of diagram objects

Let L:K→J be an index functor. If every j:J is an actual retract of
some L(k), native naturality expresses a coefficient component at j as
a retract of the component at L(k). Thus evaluation on L detects zero,
mono and epi of original natural transformations without surjectivity
of L.obj or global faithfulness of precomposition.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory

universe uK vK uJ vJ uD vD

variable {K : Type uK} [Category.{vK} K] {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (L : K ⥤ J) (cover : ∀ j : J, ∃ k : K, Nonempty (Retract j (L.obj k)))
  {F G : J ⥤ D} (a : F ⟶ G)

include cover

/-- **Actual index-object retract coverage detects zero natural-transformation components.**
For L,cover,F,G,a as above, a is zero exactly when a at every L(k) is
zero. The original index retract supplies i,r with i;r=id_j. Naturality
at i and functoriality recover a_j from F(i);a_Lk;G(r), so no object
surjectivity or expected component-recovery equation is assumed.

Source: derived here.
-/
theorem natTrans_zero_iff_retract_covered_components :
    a = 0 ↔ ∀ k : K, a.app (L.obj k) = 0 := by
  constructor
  · intro h k
    rw [h]
    rfl
  · intro h
    apply NatTrans.ext
    funext j
    obtain ⟨k, ⟨r⟩⟩ := cover j
    have hn := congrArg (fun t => t ≫ G.map r.r) (a.naturality r.i)
    have hid : G.map r.i ≫ G.map r.r = 𝟙 (G.obj j) := by
      rw [← G.map_comp, r.retract, G.map_id]
    have hh : F.map r.i ≫ a.app (L.obj k) ≫ G.map r.r = a.app j := by
      simpa only [Category.assoc, hid, Category.comp_id] using hn
    rw [← hh, h k, Limits.zero_comp, Limits.comp_zero]

/-- **Actual index retract coverage detects monic coefficient components.**
For L,cover and a, assume a_Lk is mono for every k. Equal arrows into
F(j) become equal after F(i) and a_Lk by naturality at the actual
retract inclusion. Cancel a_Lk, then postcompose F(r) and use i;r=id_j.
This earns Mono a_j with no global faithful or surjective index premise.

Source: derived here.
-/
theorem natTrans_mono_of_retract_covered_components
    (h : ∀ k : K, Mono (a.app (L.obj k))) : Mono a := by
  letI : ∀ j : J, Mono (a.app j) := by
    intro j
    obtain ⟨k, ⟨r⟩⟩ := cover j
    exact MorphismProperty.of_retract (P := MorphismProperty.monomorphisms D)
      (a.retractArrowApp r) (h k)
  exact NatTrans.mono_of_mono_app a

/-- **Actual index retract coverage detects epic coefficient components.**
For L,cover and a, assume a_Lk is epi for every k. Equal arrows out of
G(j) become equal after G(r) by naturality at the actual retract
projection. Cancel a_Lk, then precompose G(i) and use i;r=id_j.
No object-surjectivity or expected epi-preservation hypothesis is required.

Source: derived here.
-/
theorem natTrans_epi_of_retract_covered_components
    (h : ∀ k : K, Epi (a.app (L.obj k))) : Epi a := by
  letI : ∀ j : J, Epi (a.app j) := by
    intro j
    obtain ⟨k, ⟨r⟩⟩ := cover j
    exact MorphismProperty.of_retract (P := MorphismProperty.epimorphisms D)
      (a.retractArrowApp r) (h k)
  exact NatTrans.epi_of_epi_app a

/-- **Actual index retract coverage detects equality of two original natural transformations.**
For L,cover,F,G and a,b:F→G, equality at every selected object L(k)
is equivalent to a=b. Naturality and the actual index inclusion/projection
recover each original component directly; no additive structure or global
faithful restriction hypothesis is required.

Source: derived here.
-/
theorem natTrans_eq_iff_retract_covered_components (b : F ⟶ G) :
    a = b ↔ ∀ k : K, a.app (L.obj k) = b.app (L.obj k) := by
  constructor
  · intro h k
    rw [h]
  · intro h
    apply NatTrans.ext
    funext j
    obtain ⟨k, ⟨r⟩⟩ := cover j
    have hid : G.map r.i ≫ G.map r.r = 𝟙 (G.obj j) := by
      rw [← G.map_comp, r.retract, G.map_id]
    have ha := congrArg (fun q => q ≫ G.map r.r) (a.naturality r.i)
    have hb := congrArg (fun q => q ≫ G.map r.r) (b.naturality r.i)
    have hra : F.map r.i ≫ a.app (L.obj k) ≫ G.map r.r = a.app j := by
      simpa only [Category.assoc, hid, Category.comp_id] using ha
    have hrb : F.map r.i ≫ b.app (L.obj k) ≫ G.map r.r = b.app j := by
      simpa only [Category.assoc, hid, Category.comp_id] using hb
    rw [← hra, ← hrb, h k]

/-- **Original natural-transformation monicity is equivalent on an actual covered index.**
For L,cover and a:F→G in a target D with pullbacks, native pointwise
monicity gives Mono(a_Lk) from Mono a. The reverse implication is the earned original retract
reflection criterion, with no object-surjectivity premise.

Source: derived here.
-/
theorem natTrans_mono_iff_retract_covered_components [Limits.HasPullbacks D] :
    Mono a ↔ ∀ k : K, Mono (a.app (L.obj k)) := by
  constructor
  · intro h k
    exact (NatTrans.mono_iff_mono_app a).mp h (L.obj k)
  · exact natTrans_mono_of_retract_covered_components L cover a

/-- **Original natural-transformation epicity is equivalent on an actual covered index.**
For the same original a and cover in a target D with pushouts, native
pointwise epicity supplies selected Epi components from Epi a, while actual index retract reflection
earns the reverse implication. Original source and target diagrams stay fixed.

Source: derived here.
-/
theorem natTrans_epi_iff_retract_covered_components [Limits.HasPushouts D] :
    Epi a ↔ ∀ k : K, Epi (a.app (L.obj k)) := by
  constructor
  · intro h k
    exact (NatTrans.epi_iff_epi_app a).mp h (L.obj k)
  · exact natTrans_epi_of_retract_covered_components L cover a

end CategoryTheory
