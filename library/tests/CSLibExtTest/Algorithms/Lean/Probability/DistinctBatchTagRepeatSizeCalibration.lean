/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.DistinctBatchTagRepeatSizeCalibration
public meta import CSLibExt.Algorithms.Lean.Probability.DistinctBatchTagRepeatSizeCalibration

import Mathlib.Tactic
open TagRepeat Finset
example : stock (fun _ : Fin 3 => (1:ℚ)) univ 2=3 := by
  simp [stock,card_powersetCard]
private def flat (_ : Fin 3) := (1/3:ℚ)
private theorem mass (U : Finset (Fin 3)) (k : ℕ) : stock flat U k=U.card.choose k*(1/3:ℚ)^k := by
  dsimp [stock,flat]; rw [sum_congr rfl (fun S sm => show (∏ _i ∈ S,(1/3:ℚ))=(1/3:ℚ)^k by
    rw [prod_const,(mem_powersetCard.mp sm).2]),sum_const,nsmul_eq_mul,card_powersetCard]
example (i : Fin 3) : tag 0 flat i=1/3 ∧ tag 1 flat i=1/3 := by
  norm_num [tag,mass,flat,card_erase_of_mem,Nat.choose]
example : hit 0 flat=1/3 ∧ hit 1 flat=2/3 := by
  norm_num [hit,tag,mass,flat,Fin.sum_univ_succ,Nat.choose]
