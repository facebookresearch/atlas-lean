/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.CubicParameterJordanBoundary.Main
import MathlibExt.Dynamics.CubicParameterJordanBoundary.Aperiodic
import MathlibExt.Dynamics.CubicParameterJordanBoundary.Periodic
import Mathlib.Tactic

/-!
# Checks for the cubic parameter domain
-/

open Set Metric
open MathlibExt.Dynamics.CubicParameterJordanBoundary
open MathlibExt.Dynamics.CubicParameterJordanBoundaryWanted

-- At the degenerate parameter the two critical points coincide.
private theorem critical_zero_iff (z : ℂ) : IsCriticalPoint 0 z ↔ z = 0 := by
  have hd : HasDerivAt (cubicFamily 0) (z * (3 * z + 2 * 0)) z := hasDerivAt_cub _ _
  constructor
  · intro h
    simpa using hd.unique (show HasDerivAt (cubicFamily 0) 0 z from h)
  · rintro rfl; exact hd.congr_deriv (by simp)

private theorem member_zero : (0 : ℂ) ∈ parameterSet := by
  refine ⟨immBasin 0, ⟨zero_mem_immBasin _, immBasin_subset _, isConnected_immBasin _,
    fun W hW hsub hc => subset_immBasin hc.isPreconnected hW hsub⟩, ?_⟩
  intro c hc
  rw [(critical_zero_iff c).1 hc]; exact zero_mem_immBasin _

-- The immediate basin condition holds on the open imaginary diameter, not at its ends.
example : Complex.I ∈ paramSet := mem_paramSet_on_axis (by simp) (by simp)

example : 2 * Complex.I ∉ paramSet := by
  intro h
  have hlt := norm_lt_two_of_mem_paramSet h
  norm_num [norm_mul] at hlt

-- The component containing zero gives a non-vacuous instance of the boundary theorem.
example : IsJordanCurve (frontier (connectedComponentIn parameterSet 0)) := by
  have h0 := member_zero
  apply conjecture_holds
  exact ⟨⟨0, mem_connectedComponentIn h0⟩, connectedComponentIn_subset _ _,
    isConnected_connectedComponentIn_iff.2 h0, fun W hw hs hc =>
      (hc.isPreconnected.subset_connectedComponentIn (hw (mem_connectedComponentIn h0))
        hs).antisymm hw⟩

-- A constant word has a border of every positive length, including the entire word.
example (n : ℕ) : borderCount (fun _ => false) n = n := by
  classical
  simp [borderCount, Occ]

example : ¬ Occ (fun n => decide (n = 0)) 1 1 := by
  intro h
  have := h 0 (by decide)
  simp at this

-- Even for period one the orbit set has to include the positive real radius.
example : orbitAngles 1 = {1} := by ext; simp [orbitAngles]

example : (0 : ℂ) ∈ spokes {1} := zero_mem_spokes (singleton_nonempty _)

example : -(1 : ℂ) ∉ spokes {1} := by
  rintro ⟨⟨t,z⟩, ⟨ht,hz⟩, he⟩
  change z = 1 at hz
  have h := congrArg Complex.re he
  simp [hz] at h
  linarith [ht.1]
