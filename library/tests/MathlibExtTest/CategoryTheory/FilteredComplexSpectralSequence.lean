/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.FilteredComplexSpectralSequence
import Mathlib.Algebra.Homology.Double

/-!
# A filtration with first differential multiplication by two

In the two-term complex `ℤ → ℤ` with differential multiplication by two, put the target in
filtration zero and the source in filtration one. The first page differential doubles integer
representatives. On the second page the target generator survives, but its double does not.
-/

noncomputable section

namespace FilteredComplexSpectralSequenceTest

open CategoryTheory HomologicalComplex MathlibExt.CategoryTheory.FilteredComplexesWanted
open MathlibExt.CategoryTheory.FilteredComplexesWanted.Construction

private abbrev Z := ModuleCat.of ℤ ℤ
private def twice : Z ⟶ Z := ModuleCat.ofHom (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ)
private theorem arrowShape : (ComplexShape.down ℤ).Rel 1 0 := rfl
private abbrev C := double twice arrowShape
private abbrev sourceIso := doubleXIso₀ twice arrowShape
private abbrev targetIso := doubleXIso₁ twice arrowShape (by decide)

private lemma differential (a : ℤ) : C.d 1 0 (sourceIso.inv a) = targetIso.inv (2 * a) := by
  rw [double_d twice arrowShape (by decide)]
  change targetIso.inv (twice (sourceIso.hom (sourceIso.inv a))) = _
  rw [ModuleCat.hom_inv_apply]
  rfl

private def level (p n : ℤ) : Submodule ℤ (C.X n) :=
  if 1 ≤ p ∨ 0 ≤ p ∧ n = 0 then ⊤ else ⊥

private lemma level_mono {p t : ℤ} (h : p ≤ t) (n : ℤ) : level p n ≤ level t n := by
  unfold level
  split_ifs <;> first | exact le_rfl | exact bot_le | omega

private lemma stable (p n m : ℤ) {x : C.X n} (hx : x ∈ level p n) : C.d n m x ∈ level p m := by
  by_cases hp : 1 ≤ p
  · simp [level, hp]
  by_cases hn : n = 0
  · subst n
    rw [double_d_eq_zero₀ _ _ _ _ (by decide)]
    exact Submodule.zero_mem _
  · have hz : x = 0 := by simpa [level, hp, hn] using hx
    rw [hz, map_zero]
    exact Submodule.zero_mem _

-- Keep the inherited scalar action on submodules of bundled integer modules.
attribute [local instance 1200] Submodule.module

private def part (p : ℤ) : ChainComplex (ModuleCat ℤ) ℤ where
  X n := ModuleCat.of ℤ (level p n)
  d i j := ModuleCat.ofHom (((C.d i j).hom.comp (level p i).subtype).codRestrict _
    (fun x => stable p i j x.property))
  shape i j h := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (congrArg (fun f => ModuleCat.Hom.hom f x.val) (C.shape i j h)))
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (congrArg (fun f => ModuleCat.Hom.hom f x.val) (C.d_comp_d i j k)))

private def incl (p : ℤ) : part p ⟶ C where
  f i := ModuleCat.ofHom (level p i).subtype
  comm' _ _ _ := rfl

private instance inclMono (p : ℤ) : Mono (incl p) :=
  mono_of_mono_f _ fun i => (ModuleCat.mono_iff_injective _).2 (level p i).injective_subtype

private def transition {p t : ℤ} (h : p ≤ t) : part p ⟶ part t where
  f n := ModuleCat.ofHom (Submodule.inclusion (level_mono h n))
  comm' _ _ _ := rfl

private def F : Filtration C ℤ where
  toMonoOver.obj p := MonoOver.mk (incl p)
  toMonoOver.map f := MonoOver.homMk (transition (leOfHom f)) (HomologicalComplex.hom_ext _ _
    (fun _ => rfl))

private lemma piece (p n : ℤ) : filtrationPiece F p n = level p n := Submodule.range_subtype _

private abbrev E := (filtered_complex_spectral_sequence C F).val

private def src (a : ℤ) : pageCycles F 1 1 1 :=
  ⟨sourceIso.inv a, by
    constructor
    · rw [piece]; exact Submodule.mem_top
    · change C.d 1 0 (sourceIso.inv a) ∈ filtrationPiece F 0 0
      rw [piece]; exact Submodule.mem_top⟩

private def tgt (r : ℤ) (a : ℤ) : pageCycles F r 0 0 :=
  ⟨targetIso.inv a, by
    constructor
    · rw [piece]; exact Submodule.mem_top
    · change C.d 0 (-1) _ ∈ filtrationPiece F (0 - r) (-1)
      rw [double_d_eq_zero₀ _ _ _ _ (by decide)]
      exact Submodule.zero_mem _⟩

-- The degree-one unit is nonzero in the associated graded, but its graded differential vanishes.
example : ∃ a : (E.page 0).X (1, 0), a ≠ 0 ∧ (E.page 0).d (1, 0) (1, -1) a = 0 := by
  let a := cl F 0 1 1 (weaken F 0 1 1 (src 1))
  refine ⟨pageEquiv F 0 (1, 0) a, ?_, ?_⟩
  · intro h
    have hz : a = 0 := (map_eq_zero_iff _ (pageEquiv F 0 (1, 0)).injective).1 h
    obtain ⟨b, hb, hx⟩ := (relation_iff (F := F)).1 ((Submodule.Quotient.mk_eq_zero _).1 hz)
    rw [piece] at hb hx
    have hb0 : b = 0 := hb
    change sourceIso.inv 1 - C.d 2 1 b = 0 at hx
    rw [hb0, map_zero, sub_zero] at hx
    exact one_ne_zero ((map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance)).1 hx)
  · change (page F 0).d _ _ (pageEquiv F 0 (1, 0) a) = 0
    have h : (shape 0).Rel (1, 0) (1, -1) := by decide
    exact (pageEquiv_comm F h a).trans ((congrArg (pageEquiv F 0 (1, -1))
      (quotientD_weaken F (step_p h) (step_n h) (src 1))).trans (map_zero _))

private lemma first_target_zero {a : ℤ} : cl F 1 0 0 (tgt 1 a) = 0 ↔ a = 0 := by
  rw [show cl F 1 0 0 (tgt 1 a) = 0 ↔ _ from Submodule.Quotient.mk_eq_zero _, relation_iff]
  constructor
  · rintro ⟨b, hb, h⟩
    rw [piece] at hb h
    have hb0 : b = 0 := hb
    change targetIso.inv a - C.d 1 0 b = 0 at h
    rw [hb0, map_zero, sub_zero] at h
    exact (map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance)).1 h
  · rintro rfl
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    change targetIso.inv 0 - C.d 1 0 0 ∈ _
    simp

private def firstSource (a : ℤ) : (E.page 1).X (1, 0) := cl F 1 1 1 (src a)
private def firstTarget (a : ℤ) : (E.page 1).X (0, 0) := cl F 1 0 0 (tgt 1 a)

-- The actual page-one differential is multiplication by two on integer representatives.
example (a : ℤ) : (E.page 1).d (1, 0) (0, 0) (firstSource a) = firstTarget (2 * a) ∧
    (firstTarget a = 0 ↔ a = 0) := by
  refine ⟨?_, first_target_zero⟩
  have h : (shape 1).Rel (1, 0) (0, 0) := by decide
  refine (pageEquiv_comm F h (cl F 1 _ _ (src a))).trans ?_
  exact congrArg (cl F 1 0 0) (Subtype.ext (differential a))

private def secondTarget (a : ℤ) : (E.page 2).X (0, 0) := cl F 2 0 0 (tgt 2 a)

-- Every target class has an integer representative, and exactly the even ones vanish.
example : Function.Surjective secondTarget := by
  intro z
  obtain ⟨x, rfl⟩ := (pageRelations F 2 0 0).mkQ_surjective z
  refine ⟨targetIso.hom x.val, congrArg (cl F 2 0 0) (Subtype.ext ?_)⟩
  exact ModuleCat.inv_hom_apply targetIso x.val

example {a : ℤ} : secondTarget a = 0 ↔ 2 ∣ a := by
  change cl F 2 0 0 (tgt 2 a) = 0 ↔ 2 ∣ a
  rw [show cl F 2 0 0 (tgt 2 a) = 0 ↔ _ from Submodule.Quotient.mk_eq_zero _, relation_iff]
  constructor
  · rintro ⟨b, _, h⟩
    rw [piece] at h
    have he : targetIso.inv a = C.d 1 0 b := sub_eq_zero.1 h
    obtain ⟨k, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 (inferInstance : Epi sourceIso.inv) b
    rw [differential] at he
    exact ⟨k, (ModuleCat.mono_iff_injective _).1 (inferInstance : Mono targetIso.inv) he⟩
  · rintro ⟨k, rfl⟩
    refine ⟨sourceIso.inv k, ?_, ?_⟩
    · rw [piece]; exact Submodule.mem_top
    · change targetIso.inv (2 * k) - C.d 1 0 (sourceIso.inv k) ∈ _
      rw [differential, sub_self]
      exact Submodule.zero_mem _

end FilteredComplexSpectralSequenceTest
