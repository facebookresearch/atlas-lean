/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem92.Tower

open NumberField NumberField.RadicalTower Module

-- Starting with the rank-zero unit group modulo torsion still adjoins the imaginary unit.
example : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (i : 𝓞 K),
    i ^ 2 = -1 ∧ finrank ℚ K = 2 ∧ (discr K).natAbs ∣ 4 ^ 2 := by
  obtain ⟨F, _, _, _, hr, hd, h₂, hq⟩ := real_base (fun _ : ℕ ↦ 1) ∅ (by simp) (by simp)
  obtain ⟨K, _, _, _, _, i, _, hi, hdeg, hdisc, _⟩ := unit_layer h₂ hd hq
  simp only [Finset.card_empty, pow_zero] at hr
  simp only [hr, pow_one, one_mul] at hdeg
  exact ⟨K, inferInstance, inferInstance, i, hi, hdeg, by simpa [hdeg] using hdisc⟩

#print axioms NumberField.RadicalTower.unit_layer
