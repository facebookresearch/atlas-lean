/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementarySubgroupProduct
import Mathlib.Data.ZMod.Basic

/-!
# Examples for elementary subgroups over product rings
-/

open Matrix
open Matrix.GeneralLinearGroup

private def upperInt : GL (Fin 2) ℤ := elementary 0 1 (by decide) 2

private def lowerMod : GL (Fin 2) (ZMod 3) := elementary 1 0 (by decide) 1

private theorem transvection_ne_one {A : Type*} [Ring A] (i j : Fin 2) (hij : i ≠ j)
    (a : A) (ha : a ≠ 0) : elementary i j hij a ≠ 1 := by
  intro h
  have hentry := congrArg (fun g : GL (Fin 2) A => (g : Matrix (Fin 2) (Fin 2) A) i j) h
  change ((elementary i j hij a : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) i j =
    (1 : Matrix (Fin 2) (Fin 2) A) i j at hentry
  apply ha
  simpa [Matrix.add_apply, Matrix.one_apply, Matrix.single, hij] using hentry

-- The two nonidentity transvections use different positions and different rings.
example :
    upperInt ≠ 1 ∧ lowerMod ≠ 1 ∧
      ∃ g ∈ elementarySubgroup (Fin 2) (ℤ × ZMod 3),
        prodSemiringEquiv (R := ℤ) (S := ZMod 3) (Fin 2) g = (upperInt, lowerMod) := by
  refine ⟨transvection_ne_one 0 1 (by decide) (2 : ℤ) (by decide),
    transvection_ne_one 1 0 (by decide) (1 : ZMod 3) (by decide), ?_⟩
  let e := prodSemiringEquiv (R := ℤ) (S := ZMod 3) (Fin 2)
  have h :
      (upperInt, lowerMod) ∈ (elementarySubgroup (Fin 2) (ℤ × ZMod 3)).map e.toMonoidHom := by
    dsimp only [e]
    rw [elementarySubgroup_map_prodSemiringEquiv]
    change upperInt ∈ elementarySubgroup (Fin 2) ℤ ∧
      lowerMod ∈ elementarySubgroup (Fin 2) (ZMod 3)
    exact ⟨elementary_mem_elementarySubgroup 0 1 (by decide) (2 : ℤ),
      elementary_mem_elementarySubgroup 1 0 (by decide) (1 : ZMod 3)⟩
  exact Subgroup.mem_map.mp h

private theorem elementarySubgroup_fin_zero (A : Type*) [Ring A] :
    elementarySubgroup (Fin 0) A = ⊥ := by
  apply le_antisymm ?_ bot_le
  rw [elementarySubgroup, Subgroup.closure_le]
  rintro _ ⟨i, _, _, _, _⟩
  exact Fin.elim0 i

-- At rank zero the transported subgroup is the identity subgroup.
example :
    (elementarySubgroup (Fin 0) (ℤ × ZMod 3)).map
        (prodSemiringEquiv (R := ℤ) (S := ZMod 3) (Fin 0)).toMonoidHom = ⊥ := by
  rw [elementarySubgroup_map_prodSemiringEquiv]
  apply le_antisymm ?_ bot_le
  rintro ⟨x, y⟩ h
  change x ∈ elementarySubgroup (Fin 0) ℤ ∧ y ∈ elementarySubgroup (Fin 0) (ZMod 3) at h
  simp only [elementarySubgroup_fin_zero, Subgroup.mem_bot] at h
  exact Subgroup.mem_bot.mpr (Prod.ext h.1 h.2)
