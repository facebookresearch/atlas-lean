/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ExpectedUtility.AffineTransformations
public import Domains.Economics.Preference.FiniteRepresentability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A fair lottery on the worst and best prizes versus the sure middle prize

Squaring is increasing on the attained pure values 0, 1, 2, not on all real numbers. Apply
it to the prizes *before* taking expectations. The positive-affine test instead uses the general
finite-prize invariance result. These are tests of the library's actual preference and lottery APIs.
-/

@[expose] public section

namespace DomainsTest.Economics.ExpectedUtility.OrdinalCardinal

open Convexity MathlibExt.Economics MathlibExt.Economics.ExpectedUtility

/-- Prize labels are not utilities; assign their numerical values explicitly. -/
def value : Fin 3 → ℝ := ![0, 1, 2]

/-- Fair lottery on the extreme prizes. -/
noncomputable def extremes : StdSimplex ℝ (Fin 3) :=
  mix (1 / 2) (by norm_num) (by norm_num) (.single 0) (.single 2)

/-- The certain middle prize. -/
noncomputable def middle : StdSimplex ℝ (Fin 3) := .single 1

/-- The preference represented by expectations of a Bernoulli utility. -/
def byExpectation (u : Fin 3 → ℝ) : Preference (StdSimplex ℝ (Fin 3)) :=
  ⟨fun p q => expectedUtility u q ≤ expectedUtility u p, fun _ _ => le_total _ _,
    fun h g => g.trans h⟩

/-- Every pure pair has the same order under the two utilities. -/
theorem square_same_pure_order (x y : Fin 3) :
    value x ≤ value y ↔ (value x) ^ 2 ≤ (value y) ^ 2 := by
  fin_cases x <;> fin_cases y <;> norm_num [value]

/-- The exact expectations and the original lottery indifference. -/
theorem original_tie : expectedUtility value extremes = 1 ∧ expectedUtility value middle = 1 ∧
    (byExpectation value).Indiff extremes middle := by
  have hp : expectedUtility value extremes = 1 := by
    norm_num [extremes, value, expectedUtility_mix, expectedUtility_single]
  have hq : expectedUtility value middle = 1 := by simp [middle, value, expectedUtility_single]
  exact ⟨hp, hq, (show (byExpectation value).Represents (expectedUtility value) from
    fun _ _ => Iff.rfl).indiff_iff_eq _ _ |>.2 (hp.trans hq.symm)⟩

/-- Squaring before taking expectations gives 2 versus 1: the lottery is strictly preferred. -/
theorem square_prefers_extremes : let u := fun x => (value x) ^ 2
    expectedUtility u extremes = 2 ∧ expectedUtility u middle = 1 ∧
      (byExpectation u).StrictPref extremes middle := by
  intro u
  have hp : expectedUtility u extremes = 2 := by
    norm_num [u, extremes, value, expectedUtility_mix, expectedUtility_single]
  have hq : expectedUtility u middle = 1 := by norm_num [u, middle, value, expectedUtility_single]
  refine ⟨hp, hq, ?_⟩
  change expectedUtility u middle ≤ expectedUtility u extremes ∧ ¬ _
  rw [hp, hq]
  change (1 : ℝ) ≤ 2 ∧ ¬ expectedUtility u extremes ≤ expectedUtility u middle
  rw [hp, hq]
  norm_num

/-- Every positive change of unit and arbitrary change of origin preserves the original tie. -/
theorem positive_affine_tie (a b : ℝ) (ha : 0 < a) :
    (byExpectation (fun x => a * value x + b)).Indiff extremes middle := by
  have hr : IsExpectedUtilityRepresentation (byExpectation value).R value := fun _ _ => Iff.rfl
  have hv := (expectedUtility_affine_invariance_and_cubic_counterexample.1 hr ha b).2
  have hh : expectedUtility value extremes = expectedUtility value middle :=
    original_tie.1.trans original_tie.2.1.symm
  change (_ ≤ _ ∧ _ ≤ _)
  simp only [hv, hh, le_refl, and_self]

end DomainsTest.Economics.ExpectedUtility.OrdinalCardinal
