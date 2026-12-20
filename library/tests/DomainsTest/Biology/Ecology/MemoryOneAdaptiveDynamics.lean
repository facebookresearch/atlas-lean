/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MemoryOneAdaptiveDynamics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the adaptive dynamics of memory-one strategies

* In the donation game with `b = 2`, `c = 1`, uniformly random play `(1/2, 1/2, 1/2, 1/2)` moves
  down every coordinate at rate `1/4`.
* With `b = 3`, `c = 1`, the equalizer `(3/4, 1/2, 1/2, 1/4)`, a counting strategy, is a rest
  point.
* Off the counting strategies, on the hyperplane `p_CC + p_DD = p_CD + p_DC`, the distance to them
  does not change: at `(1/2, 3/4, 1/4, 1/2)` with `b = 2`, `c = 1`, `ṗ_CD = ṗ_DC`.
* The time-reversal duality needs equal gains from switching: for `(R, S, T, P) = (1, 0, 0, 0)`
  and `q = (1/2, 1/3, 1/4, 1/5)`, `ṗ_CC` at `q̃` differs from `ṗ_DD` at `q`.
* With one round of memory, the memory-n adaptive dynamics of uniformly random play in that
  donation game also moves down every coordinate at rate `1/4`.
-/

namespace DomainsTest.Biology.Ecology.MemoryOneAdaptiveDynamics

open Domains.Biology.Ecology.MemoryOneQuadraticRatio
open Domains.Biology.Ecology.MemoryOneAdaptiveDynamics
open Domains.Biology.Ecology.MemoryNAdaptiveDynamics (IsInterior)

-- No hypotheses beyond the bounds: a vector with every entry in `(0, 1)` is interior.
private theorem isInterior_of_mem {p : Fin 4 → ℝ} (h : ∀ i, 0 < p i ∧ p i < 1) : IsInterior p :=
  fun i => ⟨(h i).1, (h i).2⟩

/- Uniformly random play in the donation game with `b = 2`, `c = 1`. -/
private theorem adaptiveDynamics_uniform :
    adaptiveDynamics (2 - 1) (-1) 2 0 ![1 / 2, 1 / 2, 1 / 2, 1 / 2] = fun _ => -1 / 4 := by
  have hq : IsInterior ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2] :=
    isInterior_of_mem fun i => by fin_cases i <;> norm_num
  have hD : commonDenominator ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2] = 1 := by
    norm_num [commonDenominator, denominatorFactor]
  funext k
  have h := commonDenominator_mul_adaptiveDynamics (b := 2) (c := 1) hq k
  rw [hD, one_mul] at h
  rw [h]
  fin_cases k <;> norm_num [rescaledField, coefF₁, coefG₁, coefH₁, coefF₂, coefG₂, coefH₂]

/- With one round of memory, the memory-n adaptive dynamics of uniformly random play. -/
open Domains.Biology.Ecology in
example (h : MemoryNAdaptiveDynamics.History 0) :
    MemoryNAdaptiveDynamics.adaptiveDynamics (2 - 1) (-1) 2 0 (fun _ => 1 / 2) h = -1 / 4 := by
  have hq : IsInterior ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2] :=
    isInterior_of_mem fun i => by fin_cases i <;> norm_num
  have hfun : (fun _ : MemoryNAdaptiveDynamics.History 0 => (1 / 2 : ℝ)) =
      fun x => ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2] (x 0) := by
    funext x
    generalize x 0 = o
    fin_cases o <;> rfl
  rw [hfun, adaptiveDynamics_comp_apply_zero _ _ _ _ hq, adaptiveDynamics_uniform]

/- The equalizer `(3/4, 1/2, 1/2, 1/4)` of the donation game with `b = 3`, `c = 1` is a rest
point. -/
example : adaptiveDynamics (3 - 1) (-1) 3 0 ![3 / 4, 1 / 2, 1 / 2, 1 / 4] = 0 := by
  have hq : IsInterior ![(3 / 4 : ℝ), 1 / 2, 1 / 2, 1 / 4] :=
    isInterior_of_mem fun i => by fin_cases i <;> norm_num
  funext k
  have h := commonDenominator_mul_adaptiveDynamics (b := 3) (c := 1) hq k
  have hF : rescaledField (3 : ℝ) 1 (![(3 / 4 : ℝ), 1 / 2, 1 / 2, 1 / 4] 0)
      (![(3 / 4 : ℝ), 1 / 2, 1 / 2, 1 / 4] 1) (![(3 / 4 : ℝ), 1 / 2, 1 / 2, 1 / 4] 2)
      (![(3 / 4 : ℝ), 1 / 2, 1 / 2, 1 / 4] 3) k = 0 := by
    fin_cases k <;> norm_num [rescaledField, coefF₁, coefG₁, coefH₁, coefF₂, coefG₂, coefH₂]
  rw [hF] at h
  exact (mul_eq_zero.mp h).resolve_left (commonDenominator_pos hq).ne'

/- On the hyperplane `p_CC + p_DD = p_CD + p_DC` the difference `p_CD - p_DC` does not change. -/
example : adaptiveDynamics (2 - 1) (-1) 2 0 ![1 / 2, 3 / 4, 1 / 4, 1 / 2] 1 =
    adaptiveDynamics (2 - 1) (-1) 2 0 ![1 / 2, 3 / 4, 1 / 4, 1 / 2] 2 := by
  have hq : IsInterior ![(1 / 2 : ℝ), 3 / 4, 1 / 4, 1 / 2] :=
    isInterior_of_mem fun i => by fin_cases i <;> norm_num
  rw [← sub_eq_zero, adaptiveDynamics_one_sub_two_donation hq]
  norm_num

/- Without equal gains from switching the vector field is not reversed by `q ↦ q̃`. -/
example : adaptiveDynamics 1 0 0 0 (dualStrategy ![1 / 2, 1 / 3, 1 / 4, 1 / 5]) 0 ≠
    adaptiveDynamics 1 0 0 0 ![1 / 2, 1 / 3, 1 / 4, 1 / 5] 3 := by
  have hq : IsInterior ![(1 / 2 : ℝ), 1 / 3, 1 / 4, 1 / 5] :=
    isInterior_of_mem fun i => by fin_cases i <;> norm_num
  rw [adaptiveDynamics_eq_div (isInterior_dual hq), adaptiveDynamics_eq_div hq]
  norm_num [gradientNumerator, payoffNumerator, payoffDenominator, quadraticForm, numeratorQ,
    numeratorC, numeratorA, denominatorQ, denominatorC, denominatorA, dualStrategy,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/- The dual of uniformly random play is itself, and `p ↦ p̃` is an involution. -/
example : dualStrategy ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2] = ![1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
  rw [dualStrategy_eq_self_iff]
  norm_num

example : dualStrategy ![(1 : ℝ), 0, 0, 1] = ![0, 1, 1, 0] := by
  funext i
  fin_cases i <;> norm_num [dualStrategy]

end DomainsTest.Biology.Ecology.MemoryOneAdaptiveDynamics
