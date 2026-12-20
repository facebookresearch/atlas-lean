/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.DualDistanceIndependence
import Mathlib.Algebra.Field.ZMod

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode

-- In the binary even-parity code of length three, every pair of positions is jointly uniform.
open scoped Classical in
example (I : Finset (Fin 3)) (h : I.card = 2) :
    let D := Submodule.span (ZMod 2) {(1 : Fin 3 → ZMod 2)}
    let C := dual D
    (PMF.uniformFintype C).map (fun (x : C) (i : I) ↦ x.val i.val) = PMF.uniformFintype (I → ZMod 2) := by
  intro D C
  apply map_uniform_restrict_of_lt_dual_minDist
  rw [h, show dual C = D from dual_dual D, minDist_eq_minWeight]
  suffices hD : (3 : ℕ∞) ≤ minWeight D by exact lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) hD
  apply le_minWeight_iff.mpr
  intro v hv hv₀
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have ha : a ≠ 0 := fun e ↦ hv₀ (by simp [e])
  simp [hammingNorm, ha]
