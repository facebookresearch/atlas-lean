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

/-- A zero bolus permits the constant baseline trajectory. -/
example : IsDosedSolution ⟨0, 1, 1, 1, 2, 1, 1⟩ 2 (.inl 0) (fun _ => ![0, 2, 0]) := by
  refine ⟨?_, by norm_num, ?_, rfl, ?_⟩
  · intro t _
    refine (hasDerivAt_const t _).hasDerivWithinAt.congr_deriv ?_
    funext i
    fin_cases i <;> norm_num [field]
  · intro t _
    simp [baseline]
  · funext i
    fin_cases i <;> simp [baseline]

/-- A bolus of `6` in volume `2` changes only the free ligand at zero. The right derivative
includes binding at rate `3 * 2` and free ligand elimination at rate `3`. -/
example {x : ℝ → Fin 3 → ℝ} (h : IsDosedSolution ⟨0, 1, 1, 1, 2, 1, 1⟩ 2 (.inl 6) x) :
    HasDerivWithinAt x ![-9, -6, 6] (Ici 0) 0 := by
  obtain ⟨hode, -, -, -, hx⟩ := h
  refine (hode 0 le_rfl).congr_deriv ?_
  rw [hx]
  funext i
  fin_cases i <;> norm_num [field, baseline]

/-- Infusion of `6` per unit time in volume `2` starts from baseline with ligand slope `3`. -/
example {kf : ℝ} {x : ℝ → Fin 3 → ℝ}
    (h : IsDosedSolution ⟨kf, 1, 1, 1, 2, 1, 1⟩ 2 (.inr 6) x) :
    HasDerivWithinAt x ![3, 0, 0] (Ici 0) 0 := by
  obtain ⟨hode, -, -, hkf, -, hx⟩ := h
  change kf = 6 / 2 at hkf
  refine (hode 0 le_rfl).congr_deriv ?_
  rw [hx]
  funext i
  fin_cases i <;> norm_num [field, baseline, hkf]

-- The constants `k_f = k_on = 0` and `1` for the others.
private def noBinding : Rates := ⟨0, 0, 1, 1, 1, 1, 1⟩

/-- The field allows a zero binding rate, but the basic model requires a positive one. -/
example (x : ℝ → Fin 3 → ℝ) : ¬ IsDosedSolution noBinding 1 (.inl 2) x :=
  fun h => (lt_irrefl (0 : ℝ)) h.2.1.1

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
