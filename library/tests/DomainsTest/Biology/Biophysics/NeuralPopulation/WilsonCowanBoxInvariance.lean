/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.NeuralPopulation.WilsonCowanBoxInvariance

/-!
# Tests for box invariance of coupled Wilson–Cowan networks

* The zero state lies in the box.
* A field with the model's equations is nonnegative on the face `E_k = 0`.
* From the zero state, a field with the model's equations has a solution that stays in the box.
-/

namespace DomainsTest.Biology.Biophysics.NeuralPopulation.WilsonCowanBoxInvariance

open Domains.Biology.Biophysics.NeuralPopulation.WilsonCowanBoxInvariance
open WantedExt.Biology.WilsonCowanConnectomeWanted (RegionalState)
open Set
open scoped NNReal

/-- The zero state lies in the box. -/
example (N : ℕ) : ((0 : Fin N → ℝ), (0 : Fin N → ℝ)) ∈ box N 1 2 := fun _ ↦
  ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩

section

variable {N : ℕ} {cEE cEI cIE cII τE τI rE rI κ : ℝ} {C : Matrix (Fin N) (Fin N) ℝ}
  {P Q : Fin N → ℝ} {SE SI : ℝ → ℝ} {F : RegionalState N → RegionalState N}

/-- On the face `E_k = 0` the excitatory rate is nonnegative. -/
example (hτE : 0 < τE) (hτI : 0 < τI) (hrE : 0 ≤ rE) (hrI : 0 ≤ rI)
    (hSE : ∀ u, 0 ≤ SE u ∧ SE u ≤ 1) (hSI : ∀ u, 0 ≤ SI u ∧ SI u ≤ 1)
    (hF : IsConnectomeField N cEE cEI cIE cII τE τI rE rI κ C P Q SE SI F)
    (x : RegionalState N) (k : Fin N) (hx : x.1 k = 0) : 0 ≤ (F x).1 k :=
  (hF.face hτE hτI hrE hrI hSE hSI x k).1 hx

/-- From the zero state there is a solution that stays in the box. -/
example (hτE : 0 < τE) (hτI : 0 < τI) {KE KI : ℝ≥0} (hSEl : LipschitzWith KE SE)
    (hSIl : LipschitzWith KI SI) (hSE : ∀ u, 0 ≤ SE u ∧ SE u ≤ 1)
    (hSI : ∀ u, 0 ≤ SI u ∧ SI u ≤ 1)
    (hF : IsConnectomeField N cEE cEI cIE cII τE τI 0 0 κ C P Q SE SI F) :
    ∃ x : ℝ → RegionalState N, x 0 = 0 ∧ ∀ t, 0 ≤ t → x t ∈ box N 0 0 := by
  have h0 : (0 : RegionalState N) ∈ box N 0 0 := fun _ ↦
    ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
  obtain ⟨x, hx0, hx, -, -⟩ :=
    hF.existsUnique_solution hτE hτI le_rfl le_rfl hSEl hSIl hSE hSI h0
  exact ⟨x, hx0, fun t ht ↦ (hx t ht).1⟩

end

end DomainsTest.Biology.Biophysics.NeuralPopulation.WilsonCowanBoxInvariance
