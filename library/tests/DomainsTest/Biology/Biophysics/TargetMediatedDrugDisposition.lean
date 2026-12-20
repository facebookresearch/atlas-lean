/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.TargetMediatedDrugDisposition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests for `Domains.Biology.Biophysics.TargetMediatedDrugDisposition`.

* For `k_f = 1`, `k_on = 2`, `k_off = 3`, `k_e(L) = 4`, `k_in = 5`, `k_out = 6`, `k_e(RL) = 7`,
  the field at `(1, 1, 1)` is `(-2, 0, -8)`.
* For `k_f = 0`, `k_in = 2` and `k_out = 1`, the baseline is `(0, 2, 0)` and the field vanishes
  there.
* For `k_f = k_on = 0` and the other constants `1`, the curve `t ↦ (2 e^{-t}, 1, 0)` solves the
  system on `ℝ`; along it the total target has derivative `0`, and
  `antitoneOn_totalLigand_of_bolus` applies with `L₀ = 2` and `I = [0, ∞)`.
-/

open Set Real
open Domains.Biology.Biophysics.TargetMediatedDrugDisposition

namespace DomainsTest.Biology.Biophysics.TargetMediatedDrugDisposition

/-- The field at `(1, 1, 1)` for the constants `1, 2, 3, 4, 5, 6, 7` is `(-2, 0, -8)`. -/
example : field ⟨1, 2, 3, 4, 5, 6, 7⟩ ![1, 1, 1] = ![-2, 0, -8] := by
  funext i
  fin_cases i <;> norm_num [field]

/-- For `k_f = 0`, `k_in = 2` and `k_out = 1`, the baseline is `(0, 2, 0)` and the field vanishes
there. -/
example : baseline ⟨0, 1, 1, 1, 2, 1, 1⟩ = ![0, 2, 0] ∧
    field ⟨0, 1, 1, 1, 2, 1, 1⟩ (baseline ⟨0, 1, 1, 1, 2, 1, 1⟩) = 0 := by
  refine ⟨?_, field_baseline _ rfl one_ne_zero⟩
  funext i
  fin_cases i <;> norm_num [baseline]

-- The constants `k_f = k_on = 0` and `1` for the others.
private def noBinding : Rates := ⟨0, 0, 1, 1, 1, 1, 1⟩

-- The curve `t ↦ (2 e^{-t}, 1, 0)`.
private noncomputable def curve (t : ℝ) : Fin 3 → ℝ := ![2 * exp (-t), 1, 0]

-- The curve solves the system with the constants `noBinding` at every time.
private lemma hasDerivAt_curve (t : ℝ) : HasDerivAt curve (field noBinding (curve t)) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun s => 2 * exp (-s)) (field noBinding (curve t) 0) t
    refine (((hasDerivAt_neg t).exp).const_mul 2).congr_deriv ?_
    simp [field, noBinding, curve]
  · show HasDerivAt (fun _ => (1 : ℝ)) (field noBinding (curve t) 1) t
    refine (hasDerivAt_const t (1 : ℝ)).congr_deriv ?_
    simp [field, noBinding, curve]
  · show HasDerivAt (fun _ => (0 : ℝ)) (field noBinding (curve t) 2) t
    refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
    simp [field, noBinding, curve]

/-- With `k_f = k_on = 0` and the other constants `1`, along the curve `t ↦ (2 e^{-t}, 1, 0)` the
total target has derivative `0` at every time. -/
example (t : ℝ) : HasDerivAt (fun s => totalTarget (curve s)) 0 t := by
  have h := (hasDerivAt_totalLigand_totalTarget noBinding (hasDerivAt_curve t)).2
  convert h using 1
  simp [noBinding, curve]

/-- With `k_f = k_on = 0` and the other constants `1`, `antitoneOn_totalLigand_of_bolus` applies
to the curve `t ↦ (2 e^{-t}, 1, 0)` with `L₀ = 2` and `I = [0, ∞)`: its total ligand is antitone
on `[0, ∞)`. -/
example : AntitoneOn (fun t => totalLigand (curve t)) {t | t ∈ Ici (0 : ℝ) ∧ 0 ≤ t} := by
  refine antitoneOn_totalLigand_of_bolus noBinding rfl le_rfl zero_le_one zero_le_one
    zero_le_one zero_le_one zero_le_one (convex_Ici 0) (fun t _ => hasDerivAt_curve t)
    (mem_Ici.2 le_rfl) zero_le_two ?_
  funext i
  fin_cases i <;> simp [curve, noBinding]

end DomainsTest.Biology.Biophysics.TargetMediatedDrugDisposition
