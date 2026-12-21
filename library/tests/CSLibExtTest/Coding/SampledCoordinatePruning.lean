/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.SampledCoordinatePruning
import Mathlib.Algebra.Field.ZMod

open Cslib.CodingTheory.SampledPruning Module

private abbrev F := ZMod 2
private abbrev V : Submodule F (Fin 2 → F) := LinearMap.ker (LinearMap.proj 0)
private def e : Fin 2 → F := ![0, 1]

-- A coordinate line survives exactly when every draw misses its unique support coordinate.
-- At three draws this gives probability 1/8, including the repeated sample (0,0,0).
example : sampleProb 3 (fun J ↦ 0 < finrank F (kernel V J)) = 1 / 8 := by
  have he (J : Fin 3 → Fin 2) : 0 < finrank F (kernel V J) ↔ ∀ j, e (J j) = 0 := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
    constructor
    · intro h j
      obtain ⟨u, hu, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      obtain ⟨h0, hj⟩ := (mem_kernel V J u).mp hu
      change u 0 = 0 at h0
      by_cases h1 : J j = 0
      · rw [h1]; rfl
      · exfalso; apply hn
        have h2 : J j = 1 := by have := (J j).isLt; apply Fin.ext; omega
        have h3 := hj j; rw [h2] at h3
        funext i; fin_cases i <;> assumption
    · intro h hz
      have hu : e ∈ kernel V J := (mem_kernel V J e).mpr ⟨rfl, h⟩
      rw [hz, Submodule.mem_bot] at hu
      have := congrFun hu 1
      exact (by decide : e 1 ≠ 0) this
  have event := funext (fun J ↦ propext (he J))
  rw [event, show sampleProb 3 (fun J ↦ ∀ j, e (J j) = 0) = _ from prob_agree e 0 3]
  rw [show hammingDist e 0 = 1 by decide]; norm_num

-- One vector-valued coordinate kills two dimensions in a single draw. The duplicate draw
-- is already at zero dimension, so ambiguity is impossible, not a second charged failure.
example : let U : Submodule F (Fin 1 → Fin 2 → F) := ⊤
    sampleProb 2 (fun J ↦ 0 < finrank F (kernel U J)) ≤ 0 := by
  intro U
  have hdim : finrank F U ≤ 2 := by simp [U, Module.finrank_pi_fintype]
  have h := kernel_probability_le (s := 2) (d := 1) (t := 2) (by decide) U hdim
    (by decide) (fun u _ v _ huv ↦ hammingDist_pos.mpr huv)
  norm_num at h ⊢; exact h

-- Zero kernel need not mean a singleton: the zero space cannot match a received one.
example : let U : Submodule F (Fin 1 → F) := ⊥
    fiber U 0 (fun _ ↦ 1) (fun _ : Fin 1 ↦ 0) = ∅ := by
  intro U
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hu, he⟩ := hu
  have hz : u = 0 := by simpa [U] using hu
  have hh := he 0
  rw [hz] at hh; exact zero_ne_one hh
