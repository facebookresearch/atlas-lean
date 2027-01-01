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

public import MathlibExt.Algebra.Homology.CochainComplex.BoundedAmbientAcyclicCycles
public import MathlibExt.Algebra.Homology.CochainComplex.BoundedAmbientAcyclicTopTruncation
public import MathlibExt.CategoryTheory.ExactCategory.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Data.ZMod.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero source cycles in a bounded torsion complex

The universe-one lift of ZMod 4 gives the split acyclic complex
N → N × N → N in degrees minus one, zero and one. Inclusion into the
first coordinate and projection onto the second are nonzero differentials.
The all-degree source-cycle API constructs a nonzero interior cycle
object and admissible exact rows. Selected-cutoff top truncation gives
an actual short exact row of complexes and preserves ambient acyclicity.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ExactCategory
open scoped ZeroObject

namespace BoundedAmbientSourceCycleTests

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
  simp only [terms, ite_eq_right hn, ite_eq_right hz, ite_eq_right ho]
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
        refine ⟨0, ?_⟩
        change (raw.d (j - 1) j).hom 0 = x
        exact Subsingleton.elim _ _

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

private def splitRow : ShortComplex E := ShortComplex.mk inl snd inl_snd_zero

private theorem splitRow_shortExact : splitRow.ShortExact := by
  change (ShortComplex.mk inl snd inl_snd_zero).ShortExact
  exact ModuleCat.shortComplex_shortExact (ShortComplex.mk inl snd inl_snd_zero)
    Function.Exact.inl_snd LinearMap.inl_injective LinearMap.snd_surjective

private abbrev cycle0 :=
  CochainComplex.Bounded.AmbientCycles.dataAt F K (-1) 1 support mapped_acyclic kernel_closure 0

private theorem cycle_kernel_zero : inl ≫ F.map (K.obj.d 0 (0 + 1)) = 0 := by
  change inl ≫ raw.d 0 1 = 0
  rw [d_zero_one]
  exact inl_snd_zero

private def cycle_kernel_limit :
    IsLimit (KernelFork.ofι (f := F.map (K.obj.d 0 (0 + 1))) inl cycle_kernel_zero) := by
  change IsLimit (KernelFork.ofι (f := raw.d 0 1) inl _)
  let kernelLimit (d : P ⟶ N) (hd : d = snd) :
      IsLimit (KernelFork.ofι (f := d) inl (by rw [hd]; exact inl_snd_zero)) := by
    subst d
    exact splitRow_shortExact.fIsKernel
  exact kernelLimit (raw.d 0 1) d_zero_one

private def cycle0Iso : cycle0.Z ≅ N :=
  cycle0.mappedIsLimit.conePointUniqueUpToIso cycle_kernel_limit

private theorem N_nonzero : ¬ IsZero N := by
  intro hzero
  have h : (ULift.up (1 : ZMod 4) : V) = 0 :=
    (ModuleCat.isZero_iff_subsingleton.mp hzero).elim _ _
  have hdown := congrArg ULift.down h
  change (1 : ZMod 4) = 0 at hdown
  exact (by decide : (1 : ZMod 4) ≠ 0) hdown

private theorem cycle0_nonzero : ¬ IsZero cycle0.Z := by
  intro hzero
  exact N_nonzero (hzero.of_iso cycle0Iso.symm)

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

private abbrev D :=
  CochainComplex.Bounded.AmbientCycles.admissibleData
    F K (-1) 1 support mapped_acyclic kernel_closure


example : raw.Acyclic := raw_acyclic

example : raw.d (-1) 0 ≠ 0 := by
  rw [d_neg_one_zero]
  exact inl_nonzero

example : raw.d 0 1 ≠ 0 := by
  rw [d_zero_one]
  exact snd_nonzero

example : ¬ IsZero cycle0.Z := cycle0_nonzero

example (j : ℤ) :
    ((CochainComplex.Bounded.AmbientCycles.row
      F K (-1) 1 support mapped_acyclic kernel_closure j).map F).ShortExact :=
  CochainComplex.Bounded.AmbientCycles.row_map_shortExact
    F K (-1) 1 support mapped_acyclic kernel_closure j

example (j : ℤ) :
    IsAdmissibleExact (ShortComplex.mk (D.ι j) (D.q j) (D.zero j)) :=
  D.admissible j

example : D.q (-1) ≫ D.ι 0 = inl := (D.factor (-1)).trans d_neg_one_zero

example : D.q 0 ≫ D.ι 1 = snd := (D.factor 0).trans d_zero_one

private abbrev truncated :=
  CochainComplex.Bounded.topTruncation F kernel_closure K mapped_acyclic

example :
    ((CochainComplex.Bounded.topTruncationRawShortComplex
      F kernel_closure K mapped_acyclic).map (F.mapHomologicalComplex (.up ℤ))).ShortExact :=
  CochainComplex.Bounded.topTruncationRawShortComplex_map_shortExact
    F kernel_closure K mapped_acyclic

example : ((F.mapHomologicalComplex (.up ℤ)).obj truncated.obj).Acyclic :=
  CochainComplex.Bounded.topTruncation_map_acyclic F kernel_closure K mapped_acyclic

example : (4 : ℤ) • (ULift.up (1 : ZMod 4) : V) = 0 := by
  apply ULift.ext
  change (4 : ℤ) • (1 : ZMod 4) = 0
  decide

end BoundedAmbientSourceCycleTests
