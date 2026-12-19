/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BalancedSignSquaredDistortion
import Mathlib.Tactic.NormNum

open InformationTheory
open scoped BigOperators

private def sgn (x : Fin 2) : ℝ := if x = 0 then 1 else -1

private noncomputable def risk (Q : PMF (Fin 2 × Fin 2)) (z : Fin 2 → ℝ) : ℝ :=
  ∑ u : Fin 2 × Fin 2, (Q u).toReal * (sgn u.1 - z u.2) ^ 2

-- At crossover 1/4 the same report costs 3/4 with its optimal real decoder,
-- but costs 1 if forced to reproduce the unshrunk signs.
example : ∃ Q : PMF (Fin 2 × Fin 2),
    Q.map Prod.fst = PMF.uniformFintype (Fin 2) ∧
    Q.map Prod.snd = PMF.uniformFintype (Fin 2) ∧
    finiteMutualInformation Q = 1 - Real.binEntropy (1 / 4) / Real.log 2 ∧
    risk Q (fun j => sgn j / 2) = 3 / 4 ∧ risk Q sgn = 1 := by
  obtain ⟨Q, hbal, hI, hcost⟩ :=
    (balanced_sign_squared_distortion (p := 1 / 4) (by norm_num) (by norm_num)).2
  refine ⟨Q, hbal.1, hbal.2, hI, ?_, ?_⟩
  · have h := hcost (fun j => sgn j / 2)
    change risk Q (fun j => sgn j / 2) = _ at h
    norm_num [sgn] at h ⊢; assumption
  · have h := hcost sgn
    change risk Q sgn = _ at h
    norm_num [sgn] at h ⊢; assumption

-- At zero information no balanced binary report beats the constant zero
-- reconstruction's squared error of one, regardless of the decoder values.
example (Q : PMF (Fin 2 × Fin 2))
    (hx : Q.map Prod.fst = PMF.uniformFintype (Fin 2))
    (hy : Q.map Prod.snd = PMF.uniformFintype (Fin 2))
    (hI : finiteMutualInformation Q = 0) (z : Fin 2 → ℝ) :
    1 ≤ risk Q z := by
  have hhalf : Real.binEntropy (1 / 2) = Real.log 2 := by
    simp [one_div]
  have hbudget : finiteMutualInformation Q ≤ 1 - Real.binEntropy (1 / 2) / Real.log 2 := by
    rw [hI, hhalf, div_self (Real.log_pos one_lt_two).ne']
    norm_num
  have h := (balanced_sign_squared_distortion (p := 1 / 2) (by norm_num) le_rfl).1
    Q ⟨hx, hy⟩ hbudget z
  change 4 * (1 / 2 : ℝ) * (1 - 1 / 2) ≤ risk Q z at h
  norm_num at h ⊢; assumption
