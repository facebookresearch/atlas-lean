/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CompleteFlag
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases

/-! # Complete flags in dimensions zero, one and two -/

open Module

variable (k : Type*) [Field k]

-- In dimension zero there is no quotient condition.
example : (0 : Module.End k (Fin 0 → k)) ∈
    (Flag.ofFinrank (n := 0) (fun _ ↦ ⊥) monotone_const
      (by intro i; fin_cases i; simp) (by simp)).unipotentEnd := by
  rw [Flag.mem_unipotentEnd_ofFinrank_iff]
  exact ⟨fun _ _ _ ↦ Submodule.zero_mem _, fun i ↦ Fin.elim0 i⟩

private def line : Flag (Submodule k k) :=
  Flag.ofFinrank (n := 1) ![⊥, ⊤]
    (Fin.monotone_iff_le_succ.mpr (by intro i; fin_cases i; exact bot_le))
    (by
      intro i
      fin_cases i
      · exact finrank_bot k k
      · exact (finrank_top k k).trans (finrank_self k)) (finrank_self k)

example (g : k ≃ₗ[k] k) : g ∈ (line k).linearStabilizer := by
  rw [Flag.mem_linearStabilizer_iff]
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp

example (u : Module.End k k) : u ∈ (line k).unipotentEnd ↔ u = LinearMap.id := by
  rw [line, Flag.mem_unipotentEnd_ofFinrank_iff]
  constructor
  · rintro ⟨_, h⟩
    exact LinearMap.ext fun x ↦ sub_eq_zero.mp ((Submodule.mem_bot k).mp (h 0 x Submodule.mem_top))
  · rintro rfl
    simp

-- The middle term of the flag is the second coordinate axis.
private def plane : Flag (Submodule k (k × k)) :=
  Flag.ofFinrank (n := 2) ![⊥, LinearMap.ker (LinearMap.fst k k k), ⊤]
    (Fin.monotone_iff_le_succ.mpr (by intro i; fin_cases i; exact bot_le; exact le_top))
    (by
      intro i
      fin_cases i
      · exact finrank_bot k (k × k)
      · change finrank k (LinearMap.ker (LinearMap.fst k k k)) = 1
        rw [LinearMap.ker_fst, LinearMap.finrank_range_of_inj LinearMap.inr_injective]
        exact finrank_self k
      · exact (finrank_top k (k × k)).trans (by simp))
    (by simp)

-- A nonidentity shear acts trivially on both quotients.
example : ((LinearEquiv.refl k k).skewProd (LinearEquiv.refl k k) LinearMap.id).toLinearMap ∈
    (plane k).unipotentEnd := by
  rw [plane, Flag.mem_unipotentEnd_ofFinrank_iff]
  constructor
  · intro i x hx
    fin_cases i <;> simp_all [LinearMap.mem_ker]
  · intro i x hx
    fin_cases i <;> simp_all [LinearMap.mem_ker, Prod.ext_iff]

-- Projection onto the axis is the identity there but kills the second quotient.
example : (LinearMap.inr k k k).comp (LinearMap.snd k k k) ∉ (plane k).unipotentEnd := by
  rw [plane, Flag.mem_unipotentEnd_ofFinrank_iff]
  rintro ⟨_, h⟩
  have hx := h 1 (1, 0) Submodule.mem_top
  change (0 : k) - 1 = 0 at hx
  simp at hx

-- Swapping coordinates fails to preserve the middle term.
example : LinearEquiv.prodComm k k k ∉ (plane k).linearStabilizer := by
  intro h
  let P := LinearMap.ker (LinearMap.fst k k k)
  have hP := Flag.mem_linearStabilizer_iff.mp h P ⟨1, rfl⟩
  have hx : ((1, 0) : k × k) ∈ P := hP ▸ ⟨(0, 1), by simp [P], rfl⟩
  simp [P] at hx
