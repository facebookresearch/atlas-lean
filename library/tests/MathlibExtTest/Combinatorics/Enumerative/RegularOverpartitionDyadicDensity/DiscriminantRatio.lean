/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.DiscriminantRatio

open MetaMathlibExt.RegularOverpartitionDyadicDensity CongruenceSubgroup UpperHalfPlane
open PowerSeries ModularForm
open scoped MatrixGroups

-- Doubling the argument gives a form of weight twelve at level six.
-- At the cusp zero its slash is twice a series of period two.
example : ∃ (H : ModularForm (Gamma0 6) 12) (u : PowerSeries ℤ)
    (O : Subalgebra ℤ ℂ) (P : PowerSeries O),
    qExpansion 1 H = PowerSeries.map (Int.castRingHom ℂ) u ∧
    PowerSeries.map (Int.castRingHom (ZMod 2)) u = 1 ∧ Module.Finite ℤ O ∧ ∀ z : ℍ, HasSum
      (fun n => coeff n (PowerSeries.map (algebraMap O ℂ) P) * Function.Periodic.qParam 2 z ^ n)
      (((H : ℍ → ℂ) ∣[(12 : ℤ)] ModularGroup.S) z / 2) := by
  obtain ⟨H, u, O, hO, hu, hr, h⟩ := descent_factor (M := 2) (N := 6)
    ⟨1, by decide⟩ (by decide)
  have hS : ModularGroup.S ∉ Gamma0 2 := by simp [Gamma0_mem, ModularGroup.S]
  obtain ⟨P, hp⟩ := h ModularGroup.S hS
  exact ⟨H, u, O, P, hu, hr, hO, hp⟩
