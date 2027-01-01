/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryFano
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

open InformationTheory

-- Two copies of a fair bit share a full bit; this joint law has two zero masses.
example : 1 ≤ finiteMutualInformation ((PMF.uniformFintype (Fin 2)).map fun a ↦ (a, a)) := by
  have hX (b : Fin 2) : ((((PMF.uniformFintype (Fin 2)).map fun a ↦ (a, a)).map Prod.fst)
      b).toReal = 1 / 2 := by
    rw [PMF.map_comp]
    change (((PMF.uniformFintype (Fin 2)).map id) b).toReal = 1 / 2
    rw [PMF.map_id]
    norm_num [PMF.uniformFintype_apply]
  have hp : (((PMF.uniformFintype (Fin 2)).map fun a ↦ (a, a)) (0, 0)).toReal +
      (((PMF.uniformFintype (Fin 2)).map fun a ↦ (a, a)) (1, 1)).toReal = 1 := by
    norm_num [PMF.map_apply, tsum_fintype, Fin.sum_univ_two, PMF.uniformFintype_apply]
  simpa [binaryEntropyBits] using binary_fano_inequality _ hX ⟨1, by norm_num⟩ hp

-- A bit that always disagrees with a fair bit also determines it.
example (q : PMF (Fin 2 × Fin 2)) (hX : ∀ a, ((q.map Prod.fst) a).toReal = 1 / 2)
    (hp : (q (0, 0)).toReal + (q (1, 1)).toReal = 0) : 1 ≤ finiteMutualInformation q := by
  simpa using binary_fano_inequality q hX ⟨0, by norm_num⟩ hp
