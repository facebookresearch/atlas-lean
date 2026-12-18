/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Actual section and retraction differences and their native coefficient primitives

Differences of two actual sections factor uniquely through the original
inclusion; differences of two retractions factor uniquely through the original
projection. The native kernel and cokernel descriptions construct these
primitives. An exact additive coefficient functor sends an original section
difference primitive to the unique mapped primitive.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {S : ShortComplex C} (hS : S.ShortExact)

/-- **Translation by an original inclusion primitive gives another actual section.**
Fix abelian $C:\mathrm{Type}\,u_C$ with hom world $v_C$ and an original short
complex $S=(X_1\to^f X_2\to^g X_3)$.
For an actual section $s:X_3\to X_2$ with $s;g=\mathrm{id}$ and any
$a:X_3\to X_1$, the translated section satisfies $(s+a;f);g=\mathrm{id}$.
The original relation $f;g=0$ proves the formula; no splitting outcome is assumed.

Source: derived here. -/
lemma section_translate (s : S.X₃ ⟶ S.X₂) (hs : s ≫ S.g = 𝟙 S.X₃)
    (a : S.X₃ ⟶ S.X₁) : (s + a ≫ S.f) ≫ S.g = 𝟙 S.X₃ := by
  rw [add_comp, Category.assoc, S.zero, comp_zero, hs, add_zero]

/-- **Translation by an original projection primitive gives another actual retraction.**
Fix abelian $C$ with worlds $u_C,v_C$ and original short complex
$S=(X_1\to^f X_2\to^g X_3)$.
For an actual retraction $r:X_2\to X_1$ with $f;r=\mathrm{id}$ and any
$a:X_3\to X_1$, one has $f;(r+g;a)=\mathrm{id}$.
The original zero composite gives the translated retraction.

Source: derived here. -/
lemma retraction_translate (r : S.X₂ ⟶ S.X₁) (hr : S.f ≫ r = 𝟙 S.X₁)
    (a : S.X₃ ⟶ S.X₁) : S.f ≫ (r + S.g ≫ a) = 𝟙 S.X₁ := by
  rw [comp_add, ← Category.assoc, S.zero, zero_comp, hr, add_zero]

include hS in
/-- **Two actual sections have a unique original inclusion primitive for their difference.**
Fix abelian $C$ with worlds $u_C,v_C$ and original short exact
$S=(X_1\to^f X_2\to^g X_3)$ with witness $h_S$.
For sections $s,t:X_3\to X_2$ with $s;g=t;g=\mathrm{id}$, there exists a unique
$a:X_3\to X_1$ satisfying $a;f=s-t$.
The difference is killed by $g$; the native kernel lift of the original exact
sequence constructs $a$, and the original inclusion's monicity gives uniqueness.
No expected primitive or projectivity is a premise.

Source: derived here. -/
lemma exists_unique_section_difference (s t : S.X₃ ⟶ S.X₂)
    (hs : s ≫ S.g = 𝟙 S.X₃) (ht : t ≫ S.g = 𝟙 S.X₃) :
    ∃! a : S.X₃ ⟶ S.X₁, a ≫ S.f = s - t := by
  letI := hS.mono_f
  have hk : (s - t) ≫ S.g = 0 := by rw [sub_comp, hs, ht, sub_self]
  refine ⟨hS.exact.lift (s - t) hk, hS.exact.lift_f (s - t) hk, ?_⟩
  intro a ha
  apply (cancel_mono S.f).1
  exact ha.trans (hS.exact.lift_f (s - t) hk).symm

include hS in
/-- **Two actual retractions have a unique original projection primitive for their difference.**
Fix abelian $C$ with worlds $u_C,v_C$ and original short exact
$S=(X_1\to^f X_2\to^g X_3)$ with witness $h_S$.
For retractions $r,t:X_2\to X_1$ with $f;r=f;t=\mathrm{id}$, there exists a unique
$a:X_3\to X_1$ satisfying $g;a=r-t$.
The native cokernel descent constructs the primitive and original epicity of $g$
gives uniqueness, without a supplied difference factorization.

Source: derived here. -/
lemma exists_unique_retraction_difference (r t : S.X₂ ⟶ S.X₁)
    (hr : S.f ≫ r = 𝟙 S.X₁) (ht : S.f ≫ t = 𝟙 S.X₁) :
    ∃! a : S.X₃ ⟶ S.X₁, S.g ≫ a = r - t := by
  letI := hS.epi_g
  have hk : S.f ≫ (r - t) = 0 := by rw [comp_sub, hr, ht, sub_self]
  refine ⟨hS.exact.desc (r - t) hk, hS.exact.g_desc (r - t) hk, ?_⟩
  intro a ha
  apply (cancel_epi S.g).1
  exact ha.trans (hS.exact.g_desc (r - t) hk).symm

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

include hS in
/-- **The actual original section-difference primitive is the unique native mapped primitive.**
Fix abelian $C,D$ with four independent category worlds, an exact additive
$F:C\to D$, original short exact $S=(X_1\to^f X_2\to^g X_3)$, and actual
sections $s,t:X_3\to X_2$ with $s;g=t;g=\mathrm{id}$.
There exists a unique original $a:X_3\to X_1$ with $a;f=s-t$; for every
$b:F(X_3)\to F(X_1)$ satisfying $b;F(f)=F(s)-F(t)$, one has $b=F(a)$.
Native kernel lifting constructs $a$; actual functor additivity and composition
give the mapped equation, and native preservation of the inclusion's monicity
proves uniqueness. No mapped projectivity or expected coefficient square is assumed.

Source: derived here. -/
lemma exists_unique_section_difference_with_coefficient_characteristic
    (s t : S.X₃ ⟶ S.X₂) (hs : s ≫ S.g = 𝟙 S.X₃) (ht : t ≫ S.g = 𝟙 S.X₃) :
    ∃! a : S.X₃ ⟶ S.X₁, a ≫ S.f = s - t ∧
      ∀ b : F.obj S.X₃ ⟶ F.obj S.X₁,
        b ≫ F.map S.f = F.map s - F.map t → b = F.map a := by
  obtain ⟨a, ha, unique⟩ := exists_unique_section_difference hS s t hs ht
  letI := hS.mono_f
  haveI : Mono (F.map S.f) := by infer_instance
  refine ⟨a, ⟨ha, ?_⟩, ?_⟩
  · intro b hb
    apply (cancel_mono (F.map S.f)).1
    calc
      b ≫ F.map S.f = F.map s - F.map t := hb
      _ = F.map (s - t) := (F.map_sub s t).symm
      _ = F.map (a ≫ S.f) := by rw [ha]
      _ = F.map a ≫ F.map S.f := F.map_comp a S.f
  · intro b hb
    exact unique b hb.1

end CategoryTheory.ShortComplex.ShortExact
