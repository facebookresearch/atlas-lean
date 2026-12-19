/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.OrderedInstanceReduction
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the reduction to ordered instances

Two agents value three goods at `1, 5, 3` and `4, 2, 6`.

* The ordered instance gives them the values `5, 3, 1` and `6, 4, 2`.
* The allocation `A'` of the ordered instance that gives the goods `0` and `2` to agent `0` and
  the good `1` to agent `1` gives them `6` and `4`, so its choosing-sequence allocation gives
  agent `0` at least `6` and agent `1` at least `4`.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible.OrderedInstanceReductionTests

/-- The values. -/
noncomputable def v : Fin 2 → Fin 3 → ℝ := ![![1, 5, 3], ![4, 2, 6]]

/-- Agent `0`'s goods, by decreasing value. -/
def σ₀ : Fin 3 ≃ Fin 3 := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

/-- Agent `1`'s goods, by decreasing value. -/
def σ₁ : Fin 3 ≃ Fin 3 := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

theorem antitone_vec {a b c : ℝ} (h1 : b ≤ a) (h2 : c ≤ b) :
    Antitone (![a, b, c] : Fin 3 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all
  linarith

theorem orderedValuation_zero : orderedValuation v 0 = ![5, 3, 1] := by
  have h : (fun k : Fin 3 => v 0 (σ₀ k)) = ![5, 3, 1] := funext fun k => by fin_cases k <;> rfl
  have ha : Antitone fun k : Fin 3 => v 0 (σ₀ k) := by
    rw [h]; exact antitone_vec (by norm_num) (by norm_num)
  exact (orderedValuation_eq_of_antitone v 0 σ₀ ha).trans h

theorem orderedValuation_one : orderedValuation v 1 = ![6, 4, 2] := by
  have h : (fun k : Fin 3 => v 1 (σ₁ k)) = ![6, 4, 2] := funext fun k => by fin_cases k <;> rfl
  have ha : Antitone fun k : Fin 3 => v 1 (σ₁ k) := by
    rw [h]; exact antitone_vec (by norm_num) (by norm_num)
  exact (orderedValuation_eq_of_antitone v 1 σ₁ ha).trans h

/-- The allocation of the ordered instance, on its goods `0, 1, 2`. -/
def A' : Fin (Fintype.card (Fin 3)) → Fin 2 := ![0, 1, 0]

theorem value_ordered_zero : value (orderedValuation v) A' 0 = 6 := by
  have hb : bundle A' 0 = {⟨0, by decide⟩, ⟨2, by decide⟩} := by decide
  have h0 : orderedValuation v 0 ⟨0, by decide⟩ = 5 := congrFun orderedValuation_zero _
  have h2 : orderedValuation v 0 ⟨2, by decide⟩ = 1 := congrFun orderedValuation_zero _
  rw [value, hb, bundleValue, Finset.sum_pair (by decide), h0, h2]
  norm_num

theorem value_ordered_one : value (orderedValuation v) A' 1 = 4 := by
  have hb : bundle A' 1 = {⟨1, by decide⟩} := by decide
  have h1 : orderedValuation v 1 ⟨1, by decide⟩ = 4 := congrFun orderedValuation_one _
  rw [value, hb, bundleValue, Finset.sum_singleton, h1]

example : 6 ≤ value v (choosingAllocation v A') 0 := by
  have h := (ordered_instance_reduction v).2.2.1 A' 0
  rwa [value_ordered_zero] at h

example : 4 ≤ value v (choosingAllocation v A') 1 := by
  have h := (ordered_instance_reduction v).2.2.1 A' 1
  rwa [value_ordered_one] at h

/-- The maximin shares agree. -/
example (i : Fin 2) : maximinShare (orderedValuation v) i = maximinShare v i :=
  (ordered_instance_reduction v).2.1 i

end MathlibExt.GameTheory.FairDivision.Indivisible.OrderedInstanceReductionTests
