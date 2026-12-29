/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFFactoredSections

/-!
# Isomorphisms of lines defined on matching frames

Pairs of frames determine an isomorphism when each test has enough such pairs and
the two changes of frame have the same scalar. This last condition is étale local.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace AlgebraicGeometry.Scheme.Modules

open TestSection

universe u

variable {X Y : Scheme.{u}} {L M : X.Modules} {p : Y ⟶ X}

/-- A relation matching pairs of frames on tests, stable under restriction along every map of
tests. Matched pairs exist étale locally through each point of every test. For any two matched
pairs on a test a single global function scales both frames of the first pair to the
corresponding frames of the second. -/
structure FrameMatch (L M : X.Modules) where
  holds : ∀ {Y : Scheme.{u}} (p : Y ⟶ X), TestSection L p → TestSection M p → Prop
  cover : ∀ {Y : Scheme.{u}} (p : Y ⟶ X) (y : Y),
    ∃ (Z : Scheme.{u}) (a : Z ⟶ Y), Etale a ∧ y ∈ Set.range a ∧ ∃ s t, holds (a ≫ p) s t
  frames : ∀ {Y : Scheme.{u}} {p : Y ⟶ X} {s t}, holds p s t →
    IsFrameOn s ⊤ ∧ IsFrameOn t ⊤
  stable : ∀ {Y Z : Scheme.{u}} {p : Y ⟶ X} {s t}, holds p s t → ∀ a : Z ⟶ Y,
    holds (a ≫ p) (res a rfl s) (res a rfl t)
  agree : ∀ {Y : Scheme.{u}} {p : Y ⟶ X} {s t s' t'}, holds p s t → holds p s' t' →
    ∃ r : Γ(Y, ⊤), s' = r • s ∧ t' = r • t

namespace FrameMatch

/-- Given two global test frames, if a second pair of sections is a common scalar multiple of
the frames étale locally at every point, a single global function gives both multiples. -/
theorem local_agree {s s' : TestSection L p} {t t' : TestSection M p}
    (hs : IsFrameOn s ⊤) (ht : IsFrameOn t ⊤)
    (h : ∀ y : Y, ∃ (Z : Scheme.{u}) (a : Z ⟶ Y), Etale a ∧ y ∈ Set.range a ∧
      ∃ r : Γ(Z, ⊤), res a rfl s' = r • res a rfl s ∧ res a rfl t' = r • res a rfl t) :
    ∃ r : Γ(Y, ⊤), s' = r • s ∧ t' = r • t := by
  obtain ⟨r, hr⟩ := hs.bijective_self.2 s'
  obtain ⟨v, hv⟩ := ht.bijective_self.2 t'
  suffices r = v from ⟨r, hr.symm, this.symm ▸ hv.symm⟩
  apply eq_of_etale_local
  intro y
  obtain ⟨Z, a, ha, hy, x, hx, hx'⟩ := h y
  rw [← hr, res_smul] at hx
  rw [← hv, res_smul] at hx'
  exact ⟨Z, a, ha, hy, ((res_frame a rfl hs).bijective_self.1 hx).trans
    ((res_frame a rfl ht).bijective_self.1 hx').symm⟩

variable (E : FrameMatch L M) (hL : IsLineBundle L) (hM : IsLineBundle M)

/-- Reverse a frame match by interchanging the two test frames in its relation. -/
def swap : FrameMatch M L where
  holds p s t := E.holds p t s
  cover p y := by
    obtain ⟨Z, a, ha, hy, s, t, h⟩ := E.cover p y
    exact ⟨Z, a, ha, hy, t, s, h⟩
  frames h := (E.frames h).symm
  stable h a := E.stable h a
  agree h k := by
    obtain ⟨r, hr⟩ := E.agree h k
    exact ⟨r, hr.symm⟩

/-- Regard a frame match as equations prescribing the image of each matched source frame. -/
def equations : FrameEquations L M where
  holds := E.holds
  cover p y := by
    obtain ⟨Z, a, ha, hy, s, t, h⟩ := E.cover p y
    exact ⟨Z, a, ha, hy, s, t, (E.frames h).1, h⟩
  stable := E.stable
  agree h k r v e := by
    obtain ⟨x, hx, hx'⟩ := E.agree h k
    rw [hx, ← mul_smul] at e
    rw [hx', ← mul_smul, (E.frames h).1.bijective_self.1 e]

/-- The morphism between two line bundles determined by the prescribed matching of test frames. -/
def hom : L ⟶ M := (E.equations.existsUnique_map hL hM).choose

private theorem hom_apply {s : TestSection L p} {t : TestSection M p} (h : E.holds p s t) :
    TestSection.map p (E.hom hL hM) s = t :=
  (E.equations.existsUnique_map hL hM).choose_spec.1 p h (E.frames h).1

/-- Two morphisms to a line bundle agree if they agree on the first frame of every pair in the
given frame match. -/
theorem hom_ext {N : X.Modules} {φ ψ : L ⟶ N}
    (h : ∀ {Y : Scheme.{u}} {p : Y ⟶ X} {s t}, E.holds p s t →
      TestSection.map p φ s = TestSection.map p ψ s) (hN : IsLineBundle N) : φ = ψ := by
  apply FrameEquations.hom_ext hN
  intro Y p y
  obtain ⟨Z, a, ha, hy, s, t, he⟩ := E.cover p y
  exact ⟨Z, a, ha, hy, s, (E.frames he).1, h he⟩

/-- For two line bundles the morphism of a frame match followed by the morphism of the reversed
match is the identity on the first line. -/
theorem hom_swap : E.hom hL hM ≫ E.swap.hom hM hL = 𝟙 L := by
  refine E.hom_ext ?_ hL
  intro Y p s t he
  rw [TestSection.map_comp, E.hom_apply hL hM he, TestSection.map_id]
  exact E.swap.hom_apply hM hL he

/-- The unique maps in the two directions are mutually inverse on the covering frames. -/
def iso : L ≅ M where
  hom := E.hom hL hM
  inv := E.swap.hom hM hL
  hom_inv_id := E.hom_swap hL hM
  inv_hom_id := E.swap.hom_swap hM hL

/-- The isomorphism of line bundles induced by a frame match sends the first frame of each
matched pair to the second. -/
theorem iso_apply {s : TestSection L p} {t : TestSection M p} (h : E.holds p s t) :
    TestSection.map p (E.iso hL hM).hom s = t := E.hom_apply hL hM h

end FrameMatch
end AlgebraicGeometry.Scheme.Modules
