/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

StacksFrontier/Homology/Injectives/KInjective/AcyclicSubobjects.lean (AxiomMath/Stacks).
Revision: ea58435651f8d008abd1b5ec5e534e75a56957bb
https://github.com/AxiomMath/Stacks
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
SPDX-License-Identifier: Apache-2.0
Upstream project authors (formalization.yaml): Kenny Lau, Brian Nugent,
Ashvin A. Swaminathan, Yunzhou Xie.
The pinned upstream file contains no file-specific copyright or author notice.
Adapted proof/source and API port by Toskua.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Short exact preimages of subobjects

Preimages of cokernel subobjects give the actual short exact extension by the kernel.
A monomorphism annihilated by a map lies below each of its subobject preimages.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- For a monomorphism `i : Y ⟶ Z` in an abelian category and a subobject `T` of `cokernel i`,
the morphism `i` factors through the preimage of `T` along `cokernel.π i`, and the resulting
sequence from `Y` to the preimage to `T` is short exact. -/
theorem pullbackPreimage_shortExact {Y Z : C}
    (i : Y ⟶ Z) [Mono i] (T : Subobject (cokernel i)) :
    ∃ s : Y ⟶ (Subobject.pullback (cokernel.π i)).obj T,
      s ≫ ((Subobject.pullback (cokernel.π i)).obj T).arrow = i ∧
      ∃ hs : s ≫ Subobject.pullbackπ (cokernel.π i) T = 0,
        ShortComplex.ShortExact
          (ShortComplex.mk s (Subobject.pullbackπ (cokernel.π i) T) hs) := by
  classical
  let q := cokernel.π i
  let P := (Subobject.pullback q).obj T
  let p := Subobject.pullbackπ q T
  let j := P.arrow
  let hp := Subobject.isPullback q T
  let s := hp.lift (0 : Y ⟶ T) i (by simp [q])
  have hsj : s ≫ j = i := hp.lift_snd 0 i (by simp [q])
  have hs : s ≫ p = 0 := by simp [s, p]
  have : Mono s := ⟨fun {_} a b hab => by
    apply (cancel_mono i).1
    have h := congrArg (fun k => k ≫ j) hab
    rw [Category.assoc, hsj, Category.assoc, hsj] at h
    exact h⟩
  have hker : IsLimit (KernelFork.ofι s hs) := by
    apply KernelFork.IsLimit.ofι' s hs
    intro W g hg
    have hgq : (g ≫ j) ≫ q = 0 := by
      calc
        (g ≫ j) ≫ q = g ≫ (j ≫ q) := Category.assoc _ _ _
        _ = g ≫ (p ≫ T.arrow) := by rw [← hp.w]
        _ = (g ≫ p) ≫ T.arrow := (Category.assoc _ _ _).symm
        _ = 0 := by simp [hg]
    let u := Abelian.monoLift i (g ≫ j) hgq
    have hui : u ≫ i = g ≫ j := Abelian.monoLift_comp i (g ≫ j) hgq
    refine ⟨u, ?_⟩
    apply hp.hom_ext
    · calc
        (u ≫ s) ≫ p = u ≫ (s ≫ p) := Category.assoc _ _ _
        _ = 0 := by simp [hs]
        _ = g ≫ p := by simp [hg]
    · calc
        (u ≫ s) ≫ j = u ≫ (s ≫ j) := Category.assoc _ _ _
        _ = g ≫ j := by rw [hsj, hui]
  have hS : (ShortComplex.mk s p hs).Exact :=
    ShortComplex.exact_of_f_is_kernel (ShortComplex.mk s p hs) hker
  have : Epi (pullback.fst T.arrow q) := Abelian.epi_pullback_of_epi_g T.arrow q
  have hpE : Epi p := by
    have h : Epi (hp.isoPullback.hom ≫ pullback.fst T.arrow q) := inferInstance
    rw [hp.isoPullback_hom_fst] at h
    exact h
  exact ⟨s, hsj, hs, ShortComplex.ShortExact.mk' hS inferInstance hpE⟩

/-- A monomorphism annihilated by a morphism `q` represents a subobject below the preimage
along `q` of any subobject of the target of `q`. -/
theorem le_pullback_of_comp_zero {D : Type u}
    [Category.{v} D] [HasZeroMorphisms D] [HasPullbacks D] {X₀ Y₀ : D} (q : X₀ ⟶ Y₀)
    (T : Subobject Y₀) {S₀ : D} (s : S₀ ⟶ X₀) [Mono s]
    (h : s ≫ q = 0) : Subobject.mk s ≤ (Subobject.pullback q).obj T := by
  have hfac : T.Factors (s ≫ q) := by
    rw [h]
    exact (Subobject.factors_iff T 0).2 ⟨0, CategoryTheory.Limits.zero_comp⟩
  have hpull : ((Subobject.pullback q).obj T).Factors s :=
    (CategoryTheory.Limits.pullback_factors_iff q T s).2 hfac
  rw [← Subobject.mk_arrow ((Subobject.pullback q).obj T)]
  exact Subobject.mk_le_mk_of_comm (Subobject.factorThru _ _ hpull)
    (Subobject.factorThru_arrow _ _ hpull)

/-- A subobject annihilated by a morphism `q` lies below the preimage along `q` of any
subobject of the target of `q`. -/
theorem le_pullback_of_comp_zero_subobject {D : Type u}
    [Category.{v} D] [HasZeroMorphisms D] [HasPullbacks D] {X₀ Y₀ : D}
    (q : X₀ ⟶ Y₀) (S : Subobject X₀) (T : Subobject Y₀)
    (h : S.arrow ≫ q = 0) : S ≤ (Subobject.pullback q).obj T := by
  simpa only [Subobject.mk_arrow] using
    (le_pullback_of_comp_zero q T S.arrow h)

end CategoryTheory.Subobject
