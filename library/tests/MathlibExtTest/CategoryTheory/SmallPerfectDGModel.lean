/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.SmallPerfectDGModel
import MathlibExt.CategoryTheory.DGModuleStablePart

/-!
# Tests for small perfect DG models

Check the bottom universe, all degrees of Hom cohomology, and essential surjectivity in the
actual homotopy category. The zero part of an acyclic cofibrant module must give a contraction.
-/

open CategoryTheory HomologicalComplex Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open WantedExt.AlgebraicGeometry.PerfectDGModuleModelsWanted

noncomputable section

example (C : DGCat ℤ) : Type := (small_perfect_dg_model ℤ C).category.carrier

universe u

variable {k : Type u} [CommRing k] (C : DGCat k)

example (X Y : (small_perfect_dg_model k C).category) (n : ℤ) :
    IsIso (homologyMap ((small_perfect_dg_model k C).realization.map X Y) n) :=
  (small_perfect_dg_model k C).quasiEquivalence.isQuasiFullyFaithful.isIso_homologyMap X Y n

example (Y : PerfectDGCategory C) :
    ∃ X : (small_perfect_dg_model k C).category,
      Nonempty (DGHomotopyCategory.of k ((small_perfect_dg_model k C).realization.obj X) ≅
        DGHomotopyCategory.of k Y) :=
  (small_perfect_dg_model k C).quasiEquivalence.essentiallySurjective Y

example (M : RightModule k C) (hM : IsCofibrantModule M)
    (h : ∀ (x : Cᵒᵖ) (i : ℤ) (v : Fiber M x (i + 1)),
      (M.toEnrichedFunctor.obj x).d (i + 1) (i + 1 + 1) v = 0 →
        ∃ u, (M.toEnrichedFunctor.obj x).d i (i + 1) u = v) :
    dgId k M ∈ dgBoundaries k M M := by
  let S : StablePart M := {
    piece := fun _ _ => ⊥
    diff := by simp
    action := by simp }
  have hd : S.Dense := by
    intro x i
    constructor
    · intro v hv
      obtain ⟨u, hu⟩ := h x i v hv
      exact ⟨u, by simp [S, hu]⟩
    · intro v hv
      exact ⟨0, by simpa [S, eq_comm] using hv⟩
  obtain ⟨f, hf, he⟩ := S.exists_endomorphism hd hM
  have hz : (DGFunctor.homEquivDGCycles k M M f).val = 0 := by
    refine DGFunctor.dgHom_ext k fun x => ?_
    rw [DGFunctor.dgApp_homEquivDGCycles_apply, ← f.dgApp_eq_dgClosedHom, map_zero]
    apply CochainComplex.HomComplex.Cochain.ext₀
    intro i
    exact ModuleCat.hom_ext (LinearMap.ext fun v => (Submodule.mem_bot k).mp (hf x i v))
  rwa [hz, sub_zero] at he
