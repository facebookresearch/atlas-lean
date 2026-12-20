/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

import MathlibExt.Algebra.Homology.CochainComplex.BoundedAmbientAcyclicFiltration
import MathlibExt.CategoryTheory.ExactCategory.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.ZMod.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero upper kernel truncation and its finite exact filtration

The universe-one lift of ℤ/4 gives the acyclic split complex N→N²→N
in degrees −1,0,1. Its input differentials are the first-coordinate inclusion
and second-coordinate projection. The top-disk projection sends the second
coordinate unit to +1 in degree zero and preserves the upper unit.
Its kernel in degree zero is nonzero; the removed upper degree is zero.
The cofiber descendant preserves an independently supplied upper unit,
and three upper kernel stages exhaust the support interval.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ExactCategory
open scoped ZeroObject

namespace BoundedAmbientAcyclicTruncationNonzero

private abbrev E := ModuleCat.{1} ℤ

private abbrev V := ULift.{1} (ZMod 4)

private abbrev N : E := ModuleCat.of ℤ V

private abbrev P : E := ModuleCat.of ℤ (V × V)

private abbrev inl : N ⟶ P := ModuleCat.ofHom (LinearMap.inl ℤ V V)

private abbrev snd : P ⟶ N := ModuleCat.ofHom (LinearMap.snd ℤ V V)

private theorem inl_snd_zero : inl ≫ snd = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private abbrev terms (j : ℤ) : E :=
  if j = -1 then N else if j = 0 then P else if j = 1 then N else 0

private abbrev step (j : ℤ) : terms j ⟶ terms (j + 1) :=
  if h : j = -1 then by subst j; exact inl
  else if h : j = 0 then by subst j; exact snd
  else 0

private theorem step_square (j : ℤ) : step j ≫ step (j + 1) = 0 := by
  by_cases hn : j = -1
  · subst j
    change inl ≫ snd = 0
    exact inl_snd_zero
  · by_cases hz : j = 0
    · subst j
      change snd ≫ (0 : N ⟶ (0 : E)) = 0
      exact comp_zero
    · have hs : step j = 0 := by
        simp only [step, dite_eq_right hn, dite_eq_right hz]
      rw [hs]
      exact zero_comp

private abbrev raw : CochainComplex E ℤ := CochainComplex.of terms step step_square

private theorem d_neg_one_zero : raw.d (-1) 0 = inl := by
  let claim (j : ℤ) : Prop := HEq (raw.d (-1) j) inl
  have hs : HEq (step (-1)) inl := by
    simp only [step, dite_eq_left]
    rfl
  have hbase : claim ((-1 : ℤ) + 1) :=
    (heq_of_eq (CochainComplex.of_d terms step (-1))).trans hs
  have hzero : claim 0 := Eq.mp (congrArg claim (by omega : (-1 : ℤ) + 1 = 0)) hbase
  exact eq_of_heq hzero

private theorem d_zero_one : raw.d 0 1 = snd := by
  let claim (j : ℤ) : Prop := HEq (raw.d 0 j) snd
  have hs : HEq (step 0) snd := by
    simp only [step, dite_eq_right (by decide : (0 : ℤ) ≠ -1), dite_eq_left]
    rfl
  have hbase : claim ((0 : ℤ) + 1) :=
    (heq_of_eq (CochainComplex.of_d terms step 0)).trans hs
  have hone : claim 1 := Eq.mp (congrArg claim (by omega : (0 : ℤ) + 1 = 1)) hbase
  exact eq_of_heq hone

private theorem support (j : ℤ) (hj : j < -1 ∨ 1 < j) : IsZero (raw.X j) := by
  have hn : j ≠ -1 := by omega
  have hz : j ≠ 0 := by omega
  have ho : j ≠ 1 := by omega
  change IsZero (terms j)
  simp only [terms, if_neg hn, if_neg hz, if_neg ho]
  exact isZero_zero E

private theorem raw_acyclic : raw.Acyclic := by
  intro j
  by_cases hn : j = -1
  · subst j
    apply (raw.exactAt_iff' (-2) (-1) 0 (by simp) (by simp)).mpr
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change (raw.d (-1) 0).hom x = 0 at hx
    rw [d_neg_one_zero] at hx
    change (x, (0 : V)) = 0 at hx
    have hx0 := congrArg Prod.fst hx
    change x = 0 at hx0
    refine ⟨0, ?_⟩
    change (raw.d (-2) (-1)).hom 0 = x
    rw [map_zero, hx0]
  · by_cases hz : j = 0
    · subst j
      apply (raw.exactAt_iff' (-1) 0 1 (by simp) (by simp)).mpr
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      change (raw.d 0 1).hom x = 0 at hx
      rw [d_zero_one] at hx
      change x.2 = 0 at hx
      refine ⟨x.1, ?_⟩
      change (raw.d (-1) 0).hom x.1 = x
      rw [d_neg_one_zero]
      change (x.1, (0 : V)) = x
      apply Prod.ext
      · rfl
      · exact hx.symm
    · by_cases ho : j = 1
      · subst j
        apply (raw.exactAt_iff' 0 1 2 (by simp) (by simp)).mpr
        rw [ShortComplex.moduleCat_exact_iff]
        intro x _
        refine ⟨(0, x), ?_⟩
        change (raw.d 0 1).hom (0, x) = x
        rw [d_zero_one]
        rfl
      · apply (raw.exactAt_iff' (j - 1) j (j + 1) (by simp) (by simp)).mpr
        rw [ShortComplex.moduleCat_exact_iff]
        intro x _
        have hzero := support j (by omega)
        letI : Subsingleton (raw.X j) := ModuleCat.isZero_iff_subsingleton.mp hzero
        exact ⟨0, Subsingleton.elim (α := raw.X j) _ _⟩

private abbrev K : CochainComplex.Bounded E :=
  CochainComplex.Bounded.of E raw (-1) 1 support

private abbrev F : E ⥤ E := 𝟭 E

private theorem mapped_acyclic : ((F.mapHomologicalComplex (.up ℤ)).obj K.obj).Acyclic := by
  change raw.Acyclic
  exact raw_acyclic

private theorem kernel_closure {X Y : E} (f : X ⟶ Y) [Epi f]
    (_ : F.essImage X) (_ : F.essImage Y) : F.essImage (kernel f) :=
  F.obj_mem_essImage (kernel f)

private instance : F.ReflectsAdmissibleExact where
  reflects_admissibleExact _ h := h


private theorem N_nonzero : ¬ IsZero N := by
  intro hzero
  have h : (ULift.up (1 : ZMod 4) : V) = 0 :=
    (ModuleCat.isZero_iff_subsingleton.mp hzero).elim _ _
  have hdown := congrArg ULift.down h
  change (1 : ZMod 4) = 0 at hdown
  exact (by decide : (1 : ZMod 4) ≠ 0) hdown

private theorem inl_nonzero : inl ≠ 0 := by
  intro hzero
  have h := congrArg (fun f : N ⟶ P => (f.hom (ULift.up (1 : ZMod 4))).1.down) hzero
  change (1 : ZMod 4) = 0 at h
  exact (by decide : (1 : ZMod 4) ≠ 0) h

private theorem snd_nonzero : snd ≠ 0 := by
  intro hzero
  have h := congrArg
    (fun f : P ⟶ N => (f.hom (0, ULift.up (1 : ZMod 4))).down) hzero
  change (1 : ZMod 4) = 0 at h
  exact (by decide : (1 : ZMod 4) ≠ 0) h

private abbrev disk := CochainComplex.Bounded.TruncationAt.topDiskRaw (b := 1) K

private abbrev projection := CochainComplex.Bounded.TruncationAt.topDiskProjection (b := 1) K

private abbrev lowerIso := CochainComplex.Bounded.TruncationAt.topDiskLowerIso (b := 1) K

private abbrev upperIso := CochainComplex.Bounded.TruncationAt.topDiskUpperIso (b := 1) K

private theorem projection_lower_positive : projection.f 0 ≫ lowerIso.inv = snd := by
  have hd : (raw.d 0 1 : P ⟶ N) = snd := d_zero_one
  change (projection.f 0 ≫ lowerIso.inv : P ⟶ N) = snd
  erw [CochainComplex.Bounded.TruncationAt.topDiskProjection_f_lower]
  change ((raw.d 0 1 : P ⟶ N) ≫ lowerIso.hom) ≫ lowerIso.inv = snd
  have h_assoc :
      ((raw.d 0 1 : P ⟶ N) ≫ lowerIso.hom) ≫ lowerIso.inv =
        (raw.d 0 1 : P ⟶ N) ≫ (lowerIso.hom ≫ lowerIso.inv) :=
    Category.assoc _ _ _
  have h_cancel :
      (raw.d 0 1 : P ⟶ N) ≫ (lowerIso.hom ≫ lowerIso.inv) =
        (raw.d 0 1 : P ⟶ N) ≫ 𝟙 N :=
    congrArg (fun f : N ⟶ N => (raw.d 0 1 : P ⟶ N) ≫ f) lowerIso.hom_inv_id
  have h_id : (raw.d 0 1 : P ⟶ N) ≫ 𝟙 N = (raw.d 0 1 : P ⟶ N) :=
    Category.comp_id _
  exact h_assoc.trans (h_cancel.trans (h_id.trans hd))

private theorem projection_upper_identity : projection.f 1 ≫ upperIso.inv = 𝟙 N := by
  rw [CochainComplex.Bounded.TruncationAt.topDiskProjection_f_upper]
  exact upperIso.hom_inv_id

private theorem projection_nonzero : projection ≠ 0 := by
  intro hzero
  have hcomp : projection.f 1 = 0 := HomologicalComplex.congr_hom hzero 1
  have hid : (𝟙 N : N ⟶ N) = 0 := by
    rw [← projection_upper_identity, hcomp]
    exact zero_comp
  exact N_nonzero ((IsZero.iff_id_eq_zero N).mpr hid)

private abbrev truncationι :=
  CochainComplex.Bounded.TruncationAt.topTruncationRawι
    (b := 1) (a := -1) (hSupport := support) F kernel_closure K mapped_acyclic

private abbrev cofiber := HomologicalComplex.homotopyCofiber truncationι

private abbrev descendant :=
  CochainComplex.Bounded.TruncationAt.topTruncationCofiberDescRaw
    (b := 1) (a := -1) (hSupport := support) F kernel_closure K mapped_acyclic

private theorem descendant_inr :
    HomologicalComplex.homotopyCofiber.inr truncationι ≫ descendant = projection :=
  CochainComplex.Bounded.TruncationAt.topTruncationCofiber_inr_desc
    (b := 1) (a := -1) (hSupport := support) F kernel_closure K mapped_acyclic

private theorem descendant_nonzero : descendant ≠ 0 := by
  intro hzero
  apply projection_nonzero
  rw [← descendant_inr, hzero]
  exact comp_zero

private abbrev truncation :=
  CochainComplex.Bounded.TruncationAt.topTruncationRaw
    (b := 1) (a := -1) (hSupport := support) F kernel_closure K mapped_acyclic

private theorem inl_projection_zero : inl ≫ projection.f 0 = 0 := by
  apply (cancel_mono lowerIso.inv).1
  erw [Category.assoc, projection_lower_positive, inl_snd_zero, zero_comp]; rfl

private theorem truncation_cycle_nonzero : ¬ IsZero (truncation.X 0) := by
  let hLimit := CochainComplex.Bounded.TruncationAt.topTruncationTermIsLimit
    (b := 1) (a := -1) (hSupport := support) F kernel_closure K mapped_acyclic 0
  let fork := KernelFork.ofι inl inl_projection_zero
  let z := hLimit.lift fork
  have hz : z ≫ truncationι.f 0 = inl := hLimit.fac fork WalkingParallelPair.zero
  intro hzero
  have hz0 : z = 0 := hzero.eq_of_tgt _ _
  rw [hz0, zero_comp] at hz
  exact inl_nonzero hz.symm

private theorem lower_projection_unit :
    ((projection.f 0 ≫ lowerIso.inv).hom (0, ULift.up (1 : ZMod 4))).down = 1 := by
  rw [projection_lower_positive]
  rfl

private theorem descendant_upper_unit :
    (((HomologicalComplex.homotopyCofiber.inr truncationι).f 1 ≫
      descendant.f 1 ≫ upperIso.inv).hom (ULift.up (1 : ZMod 4))).down = 1 := by
  have h := HomologicalComplex.congr_hom descendant_inr (1 : ℤ)
  simp only [HomologicalComplex.comp_f] at h
  erw [← Category.assoc, h, projection_upper_identity]
  rfl

example : raw.Acyclic := raw_acyclic

example : raw.d (-1) 0 ≠ 0 := by
  rw [d_neg_one_zero]
  exact inl_nonzero

example : raw.d 0 1 ≠ 0 := by
  rw [d_zero_one]
  exact snd_nonzero


example : projection.f 0 ≫ lowerIso.inv = snd := projection_lower_positive

example : projection.f 1 ≫ upperIso.inv = 𝟙 N := projection_upper_identity

example : HomologicalComplex.homotopyCofiber.inr truncationι ≫ descendant = projection :=
  descendant_inr

example :
    HomologicalComplex.homotopyCofiber.inlX truncationι 0 (-1) (by simp) ≫
      descendant.f (-1) = 0 :=
  CochainComplex.Bounded.TruncationAt.topTruncationCofiber_inlX_desc_f
    (b := 1) (a := -1) (hSupport := support) F kernel_closure K mapped_acyclic (-1) 0 (by simp)

example : descendant ≠ 0 := descendant_nonzero

example : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map descendant) :=
  CochainComplex.Bounded.TruncationAt.topTruncationCofiberDesc_map_quasiIso
    (b := 1) (a := -1) (hSupport := support) F kernel_closure K mapped_acyclic

example : CochainComplex.Bounded.TruncationFiltration.length (-1) 1 = 3 := by decide

example (n : ℕ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj
      (CochainComplex.Bounded.TruncationFiltration.stage
        F kernel_closure K (-1) 1 support mapped_acyclic n).complex.obj).Acyclic :=
  CochainComplex.Bounded.TruncationFiltration.stage_map_acyclic
    F kernel_closure K (-1) 1 support mapped_acyclic n

example :
    IsZero ((CochainComplex.Bounded.TruncationFiltration.stage
      F kernel_closure K (-1) 1 support mapped_acyclic
      (CochainComplex.Bounded.TruncationFiltration.length (-1) 1)).complex) :=
  CochainComplex.Bounded.TruncationFiltration.terminal_isZero
    F kernel_closure K (-1) 1 support mapped_acyclic

example : ¬ IsZero (truncation.X 0) := truncation_cycle_nonzero

example : IsZero (truncation.X 1) :=
  CochainComplex.Bounded.TruncationAt.topTruncationRaw_isZero_X_upper
    (b := 1) (a := -1) (hSupport := support) F kernel_closure K mapped_acyclic

example :
    ((projection.f 0 ≫ lowerIso.inv).hom (0, ULift.up (1 : ZMod 4))).down = 1 :=
  lower_projection_unit

example :
    (((HomologicalComplex.homotopyCofiber.inr truncationι).f 1 ≫
      descendant.f 1 ≫ upperIso.inv).hom (ULift.up (1 : ZMod 4))).down = 1 :=
  descendant_upper_unit


end BoundedAmbientAcyclicTruncationNonzero
