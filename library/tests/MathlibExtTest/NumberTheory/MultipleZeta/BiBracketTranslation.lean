/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MultipleZeta.BiBracketTranslation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the change of variables between bi-brackets and SZ qMZVs
-/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.NumberTheory.MultipleZeta.BiBracketTranslation

example : biBracketGen 0 = 1 ∧ szGen 0 = 1 := by
  constructor
  · apply MvPowerSeries.ext
    intro e
    rw [coeff_biBracketGen, List.ofFn_zero, Subsingleton.elim e 0]
    ext N
    simp [biBracket, biBracketPartial]
  · apply MvPowerSeries.ext
    intro e
    rw [coeff_szGen, List.ofFn_zero, Subsingleton.elim e 0]
    simp [szBlockIndex, szQMZV_nil]

example : coeff 2 logOneAddSeries = -(1 / 2) := by
  norm_num [logOneAddSeries]

-- At depth one there is no mixing of the variables.
example :
    let x := (MvPowerSeries.X (Sum.inl 0) : MvPowerSeries (Fin 1 ⊕ Fin 1) ℚ⟦X⟧)
    let y := (MvPowerSeries.X (Sum.inr 0) : MvPowerSeries (Fin 1 ⊕ Fin 1) ℚ⟦X⟧)
    subst x (exp ℚ) * subst y (exp ℚ) *
      MvPowerSeries.subst (Sum.elim (fun _ => subst x (exp ℚ) - 1)
        (fun _ => subst y (exp ℚ) - 1)) (szGen 1) = biBracketGen 1 := by
  have h (i : Fin 1) : Finset.Iic i = {0} := by
    ext j
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simpa [h, Fin.prod_univ_one, Fin.eq_zero] using (biBracketGen_eq_szGen_subst 1).1

-- At depth two the second logarithm is corrected by the first, but not conversely.
example :
    let l := fun i => subst (MvPowerSeries.X i : MvPowerSeries (Fin 2 ⊕ Fin 2) ℚ⟦X⟧)
      logOneAddSeries
    (∏ j : Fin 2, (1 + MvPowerSeries.X (Sum.inl j)) * (1 + MvPowerSeries.X (Sum.inr j))) *
        szGen 2 =
      MvPowerSeries.subst (Sum.elim (fun j => l (.inl j))
        (fun j => if j = 0 then l (.inr 0) else l (.inr 1) - l (.inr 0))) (biBracketGen 2) := by
  refine (biBracketGen_eq_szGen_subst 2).2.trans ?_
  refine congrArg (fun a : Fin 2 ⊕ Fin 2 → MvPowerSeries (Fin 2 ⊕ Fin 2) ℚ⟦X⟧ =>
    MvPowerSeries.subst a (biBracketGen 2)) ?_
  funext i
  cases i with
  | inl j => rfl
  | inr j => fin_cases j <;> simp [Finset.sum_filter]

end MathlibExtTest.NumberTheory.MultipleZeta.BiBracketTranslation
