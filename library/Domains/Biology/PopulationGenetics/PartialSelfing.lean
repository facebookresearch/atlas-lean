/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import MathlibExt.Algebra.AffineRecurrenceConvergence
import MathlibExt.Algebra.AffineRecurrenceMultiplier

/-!
# Inbreeding under partial self-fertilization

The inbreeding recursion has an explicit geometric error and a limit for every selfing rate
from zero to one.
-/

open Filter Topology MathlibExt.AffineRecurrence

namespace Domains.Biology.PopulationGenetics

/-- **Inbreeding under partial self-fertilization.** The ATLAS model considers an infinite
hermaphroditic population without selection. In each generation an individual is produced by
self-fertilization with probability `S ∈ [0, 1]` and otherwise by random outcrossing between
unrelated, distinct parents. The real sequence `F` represents inbreeding coefficients relative
to generation zero. Assume `F (t + 1) = S / 2 * (1 + F t)` for every natural `t`. The bound
`F 0 ∈ [0, 1]` records the probability interpretation; the algebra does not require it.

For `S = 1`, `1 - F t = (1 / 2) ^ t * (1 - F 0)` for every `t` and `F` tends to `1`.
For `S < 1`, the unique real fixed point is `F* = S / (2 - S)`, and `F` tends to `F*` with
`F t - F* = (S / 2) ^ t * (F 0 - F*)` for every `t`. These consequences of the assumed
recursion are derived here.

Source: [J. Felsenstein, *Theoretical Evolutionary Genetics* (December 2019, §V.9,
equations (V-21)–(V-24), pp. 231–232)][felsenstein2019pgbook] (not read; unverified).
The ATLAS page credits this source for complete selfing and the first-step argument only. -/
public theorem inbreeding_under_partial_selfing {S : ℝ} (hS : S ∈ Set.Icc 0 1)
    {F : ℕ → ℝ} (_hF₀ : F 0 ∈ Set.Icc 0 1) (hF : ∀ t, F (t + 1) = S / 2 * (1 + F t)) :
    (S = 1 → (∀ t, 1 - F t = (1 / 2 : ℝ) ^ t * (1 - F 0)) ∧ Tendsto F atTop (𝓝 1)) ∧
    (S < 1 →
      let Fstar := S / (2 - S)
      (∀ x : ℝ, x = S / 2 * (1 + x) ↔ x = Fstar) ∧
        (∀ t, F t - Fstar = (S / 2) ^ t * (F 0 - Fstar)) ∧ Tendsto F atTop (𝓝 Fstar)) := by
  have hlt : |S / 2| < 1 := abs_lt.mpr ⟨by linarith [hS.1], by linarith [hS.2]⟩
  have hrec : IsAffineRecurrence (S / 2) (S / 2) F := by
    intro t
    rw [hF, mul_add, mul_one, add_comm]
  obtain ⟨hfix, herr, -⟩ := (affineRecurrence_by_multiplier hrec).2.1 (abs_lt.mp hlt).2.ne
  have hlim := affine_tendsto_fixedPoint (fun t => hrec t) hlt
  have hstar : S / 2 / (1 - S / 2) = S / (2 - S) := by
    rw [show 1 - S / 2 = (2 - S) / 2 by ring, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hstar] at herr hfix hlim
  constructor
  · rintro rfl
    rw [show (1 : ℝ) / (2 - 1) = 1 by norm_num] at herr hlim
    refine ⟨fun t => ?_, hlim⟩
    rw [← neg_sub (F t) 1, herr, ← mul_neg, neg_sub]
  · intro _
    refine ⟨fun x => ?_, herr, hlim⟩
    rw [mul_add, mul_one, add_comm (S / 2)]
    exact hfix x

end Domains.Biology.PopulationGenetics
