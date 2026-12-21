/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.YuleMutationalBurden
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

/-!
# Tests for the discrete-time Yule process with Poisson mutations

Concrete lineages, division and burden counts, values of the first-order birth–death formula,
and a non-vacuity witness for `IsYuleModel`: independent uniform choices and independent
`Poisson(μ)` mutation counts, realized as the coordinates of a product of product measures.
The last section specializes `division_and_burden_distributions` after one and two steps,
under any `IsYuleModel`.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.YuleMutationalBurden

open Domains.Biology.CancerGenomics.YuleMutationalBurden
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-! ### Choice histories, division steps and lineages -/

example : Fintype.card (ChoiceHistory 3) = 6 := by
  simp [Fintype.card_pi, Fin.prod_univ_succ]

example : Fintype.card (ChoiceHistory 3) ≠ 3 := by
  simp [Fintype.card_pi, Fin.prod_univ_succ]

/-- The choice history in which the last cell divides at every step. -/
def lastHistory (i : ℕ) : ChoiceHistory i := fun j => Fin.last j

/-- The choice history in which cell `0` divides at every step. -/
def zeroHistory (i : ℕ) : ChoiceHistory i := fun _ => 0

example : divide (fun _ : Fin 1 => ([] : List (ℕ × Fin 2))) 0 0 0 = [(0, 0)] := by decide

example : divide (fun _ : Fin 1 => ([] : List (ℕ × Fin 2))) 0 0 1 = [(0, 1)] := by decide

example : divide (fun _ : Fin 1 => ([] : List (ℕ × Fin 2))) 0 0 1 ≠ [(0, 0)] := by decide

example : divide ![[(0, 0)], [(0, 1)]] 1 1 0 = [(0, 0)] := by decide

example : divide ![[(0, 0)], [(0, 1)]] 1 1 1 = [(1, 0), (0, 1)] := by decide

example : divide ![[(0, 0)], [(0, 1)]] 1 1 2 = [(1, 1), (0, 1)] := by decide

example : lineage 0 (lastHistory 0) 0 = [] := by decide

example : lineage 2 (lastHistory 2) 0 = [(0, 0)] := by decide

example : lineage 2 (lastHistory 2) 2 = [(1, 1), (0, 1)] := by decide

example : lineage 2 (zeroHistory 2) 0 = [(1, 0), (0, 0)] := by decide

example : lineage 2 (zeroHistory 2) 1 = [(0, 1)] := by decide

example : lineage 2 (zeroHistory 2) 1 ≠ [(1, 1), (0, 1)] := by decide

/-! ### Division and burden counts -/

example : divisionCount (lineage 2 (lastHistory 2)) 2 = 2 := by decide

example : divisionCount (lineage 2 (lastHistory 2)) 1 = 1 := by decide

example : divisionCount (lineage 2 (lastHistory 2)) 0 = 0 := by decide

example : divisionCount (lineage 2 (lastHistory 2)) 1 ≠ 2 := by decide

example : divisionCount (lineage 3 (zeroHistory 3)) 3 = 2 := by decide

/-- Summing over all six choice histories of three steps, by enumeration. -/
example : ∑ a : ChoiceHistory 3, divisionCount (lineage 3 a) 2 = 12 := by decide

/-- The same sum from `sum_divisionCount_lineage`: `[3, 2] 2^2 = 3 * 4`. -/
example : ∑ a : ChoiceHistory 3, divisionCount (lineage 3 a) 2 = 12 := by
  rw [sum_divisionCount_lineage]
  decide

example : ∑ a : ChoiceHistory 3, divisionCount (lineage 3 a) 1 ≠ 12 := by
  rw [sum_divisionCount_lineage]
  decide

/-- Mutation counts equal to one plus the step of the division. -/
def stepCounts : ℕ × Fin 2 → ℕ := fun s => s.1 + 1

example : burden stepCounts [] = 0 := by decide

example : burden stepCounts [(1, 0), (0, 1)] = 3 := by decide

example : burden stepCounts [(1, 0), (0, 1)] ≠ 2 := by decide

example : burdenCount stepCounts (lineage 2 (lastHistory 2)) 3 = 2 := by decide

example : burdenCount stepCounts (lineage 2 (lastHistory 2)) 1 = 1 := by decide

example : burdenCount stepCounts (lineage 2 (lastHistory 2)) 2 = 0 := by decide

example : burdenCount stepCounts (lineage 2 (lastHistory 2)) 3 ≠ 3 := by decide

example : burdenCount (fun _ => 0) (lineage 2 (lastHistory 2)) 0 = 3 := by decide

/-! ### The first-order birth–death formula -/

example : firstOrderDivision 1 0 1 1 = 2 := by
  rw [firstOrderDivision_one_zero]
  norm_num [show Nat.stirlingFirst 1 1 = 1 by decide]

example : firstOrderDivision (3 / 4) (1 / 4) 1 1 = 3 / 2 := by
  norm_num [firstOrderDivision, Finset.sum_range_succ, show Nat.stirlingFirst 1 1 = 1 by decide,
    show Nat.stirlingFirst 1 0 = 0 by decide]

example : firstOrderDivision (3 / 4) (1 / 4) 1 1 ≠ 2 := by
  norm_num [firstOrderDivision, Finset.sum_range_succ, show Nat.stirlingFirst 1 1 = 1 by decide,
    show Nat.stirlingFirst 1 0 = 0 by decide]

example : firstOrderDivision (3 / 4) (1 / 4) 1 0 = 0 := by
  simp [firstOrderDivision, show Nat.stirlingFirst 1 0 = 0 by decide]

example : firstOrderDivision (3 / 4) (1 / 4) 0 0 = 1 := by
  rw [firstOrderDivision_zero]
  rfl

example : ∑ ℓ ∈ range 2, firstOrderDivision (3 / 4) (1 / 4) 1 ℓ = 3 / 2 := by
  rw [sum_firstOrderDivision (by norm_num) (by norm_num)]
  norm_num

/-! ### A non-vacuity witness for `IsYuleModel` -/

/-- The uniform law on `Fin (j + 1)`. -/
noncomputable def unif (j : ℕ) : Measure (Fin (j + 1)) :=
  uniformOn Set.univ

instance (j : ℕ) : IsProbabilityMeasure (unif j) := by
  unfold unif
  infer_instance

/-- Independent uniform choices and independent `Poisson(μ)` mutation counts. -/
noncomputable def yuleMeasure (μ : ℝ≥0) :
    Measure (((j : ℕ) → Fin (j + 1)) × (ℕ × Fin 2 → ℕ)) :=
  (Measure.infinitePi unif).prod (Measure.infinitePi fun _ : ℕ × Fin 2 => poissonMeasure μ)

instance (μ : ℝ≥0) : IsProbabilityMeasure (yuleMeasure μ) := by
  unfold yuleMeasure
  infer_instance

theorem measurable_choice_coord (j : ℕ) :
    Measurable (fun ω : ((j : ℕ) → Fin (j + 1)) × (ℕ × Fin 2 → ℕ) => ω.1 j) :=
  (measurable_pi_apply j).comp measurable_fst

theorem measurable_mutation_coord (s : ℕ × Fin 2) :
    Measurable (fun ω : ((j : ℕ) → Fin (j + 1)) × (ℕ × Fin 2 → ℕ) => ω.2 s) :=
  (measurable_pi_apply s).comp measurable_snd

theorem map_fst_yuleMeasure (μ : ℝ≥0) :
    (yuleMeasure μ).map Prod.fst = Measure.infinitePi unif := by
  rw [yuleMeasure, Measure.map_fst_prod, measure_univ, one_smul]

theorem map_snd_yuleMeasure (μ : ℝ≥0) :
    (yuleMeasure μ).map Prod.snd = Measure.infinitePi fun _ : ℕ × Fin 2 => poissonMeasure μ := by
  rw [yuleMeasure, Measure.map_snd_prod, measure_univ, one_smul]

theorem map_choice_yuleMeasure (μ : ℝ≥0) (j : ℕ) :
    (yuleMeasure μ).map (fun ω => ω.1 j) = unif j := by
  rw [show (fun ω : ((j : ℕ) → Fin (j + 1)) × (ℕ × Fin 2 → ℕ) => ω.1 j) =
      (fun c : (j : ℕ) → Fin (j + 1) => c j) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply j) measurable_fst, map_fst_yuleMeasure,
    Measure.infinitePi_map_eval]

theorem map_mutation_yuleMeasure (μ : ℝ≥0) (s : ℕ × Fin 2) :
    (yuleMeasure μ).map (fun ω => ω.2 s) = poissonMeasure μ := by
  rw [show (fun ω : ((j : ℕ) → Fin (j + 1)) × (ℕ × Fin 2 → ℕ) => ω.2 s) =
      (fun u : ℕ × Fin 2 → ℕ => u s) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply s) measurable_snd, map_snd_yuleMeasure,
    Measure.infinitePi_map_eval]

/-- The coordinates of `yuleMeasure μ` satisfy `IsYuleModel`. -/
theorem isYuleModel_yuleMeasure (μ : ℝ≥0) :
    IsYuleModel (yuleMeasure μ) μ (fun j ω => ω.1 j) (fun s ω => ω.2 s) where
  measurable_choice := measurable_choice_coord
  measurable_mutations := measurable_mutation_coord
  choice_uniform j a := by
    rw [measureReal_def, ← Measure.map_apply (measurable_choice_coord j)
      (measurableSet_singleton a), map_choice_yuleMeasure, unif, uniformOn_univ,
      Measure.count_singleton, Fintype.card_fin]
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast
    rfl
  iIndepFun_choice := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_choice_coord]
    change (yuleMeasure μ).map Prod.fst =
      Measure.infinitePi (fun j => (yuleMeasure μ).map (fun ω => ω.1 j))
    simp only [map_choice_yuleMeasure, map_fst_yuleMeasure]
  hasLaw_mutations s := ⟨(measurable_mutation_coord s).aemeasurable, map_mutation_yuleMeasure μ s⟩
  iIndepFun_mutations := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_mutation_coord]
    change (yuleMeasure μ).map Prod.snd =
      Measure.infinitePi (fun s => (yuleMeasure μ).map (fun ω => ω.2 s))
    simp only [map_mutation_yuleMeasure, map_snd_yuleMeasure]
  indepFun_choice_mutations := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    change (yuleMeasure μ).map (fun ω => (ω.1, ω.2)) =
      ((yuleMeasure μ).map Prod.fst).prod ((yuleMeasure μ).map Prod.snd)
    rw [map_fst_yuleMeasure, map_snd_yuleMeasure, Measure.map_id']
    rfl

/-- Constant choices are not uniform at step `1`, so they give no model. -/
theorem not_isYuleModel_const_choice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : ℝ≥0) (U : ℕ × Fin 2 → Ω → ℕ) :
    ¬ IsYuleModel P μ (fun j _ => (0 : Fin (j + 1))) U := by
  intro h
  have := h.isProbabilityMeasure
  have h1 := h.choice_uniform 1 0
  norm_num [Set.preimage_const, measureReal_def] at h1

/-! ### The expectations in the witness model -/

example (μ : ℝ≥0) :
    ∫ ω, (divisionCount (lineage 1 fun j => ω.1 j) 1 : ℝ) ∂yuleMeasure μ = 2 := by
  rw [(isYuleModel_yuleMeasure μ).expected_divisionCount]
  norm_num [show Nat.stirlingFirst 1 1 = 1 by decide]

example (μ : ℝ≥0) :
    ∫ ω, (divisionCount (lineage 1 fun j => ω.1 j) 0 : ℝ) ∂yuleMeasure μ = 0 := by
  rw [(isYuleModel_yuleMeasure μ).expected_divisionCount]
  norm_num [show Nat.stirlingFirst 1 0 = 0 by decide]

example (μ : ℝ≥0) :
    ∫ ω, (burdenCount (fun s => ω.2 s) (lineage 1 fun j => ω.1 j) 0 : ℝ) ∂yuleMeasure μ =
      2 * Real.exp (-μ) := by
  rw [(isYuleModel_yuleMeasure μ).expected_burdenCount]
  norm_num [Finset.sum_range_succ, show Nat.stirlingFirst 1 1 = 1 by decide,
    show Nat.stirlingFirst 1 0 = 0 by decide]

example (μ : ℝ≥0) :
    ∑ ℓ ∈ range 4, ∫ ω, (divisionCount (lineage 3 fun j => ω.1 j) ℓ : ℝ) ∂yuleMeasure μ = 4 := by
  rw [(isYuleModel_yuleMeasure μ).sum_expected_divisionCount]
  norm_num

/-! ### The combined statement under any model -/

section AnyModel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : ℝ≥0}
  {C : (j : ℕ) → Ω → Fin (j + 1)} {U : ℕ × Fin 2 → Ω → ℕ}

/-- After one step both cells have one division. -/
example (h : IsYuleModel P μ C U) :
    ∫ ω, (divisionCount (lineage 1 fun j => C j ω) 1 : ℝ) ∂P = 2 := by
  rw [(division_and_burden_distributions h 1).1 1]
  norm_num [show Nat.stirlingFirst 1 1 = 1 by decide]

/-- After one step no cell has zero divisions. -/
example (h : IsYuleModel P μ C U) :
    ∫ ω, (divisionCount (lineage 1 fun j => C j ω) 0 : ℝ) ∂P ≠ 1 := by
  rw [(division_and_burden_distributions h 1).1 0]
  norm_num [show Nat.stirlingFirst 1 0 = 0 by decide]

/-- After two steps, on average two of the three cells have two divisions. -/
example (h : IsYuleModel P μ C U) :
    ∫ ω, (divisionCount (lineage 2 fun j => C j ω) 2 : ℝ) ∂P = 2 := by
  rw [(division_and_burden_distributions h 2).1 2]
  norm_num [show Nat.stirlingFirst 2 2 = 1 by decide, Nat.factorial]

/-- After one step the expected number of mutation-free cells is `2 e^{-μ}`. -/
example (h : IsYuleModel P μ C U) :
    ∫ ω, (burdenCount (fun s => U s ω) (lineage 1 fun j => C j ω) 0 : ℝ) ∂P =
      2 * Real.exp (-μ) := by
  rw [(division_and_burden_distributions h 1).2 0]
  norm_num [Finset.sum_range_succ, show Nat.stirlingFirst 1 1 = 1 by decide,
    show Nat.stirlingFirst 1 0 = 0 by decide]

/-- After one step, with no mutations (`μ = 0`), both cells are mutation-free. -/
example {U : ℕ × Fin 2 → Ω → ℕ} (h : IsYuleModel P 0 C U) :
    ∫ ω, (burdenCount (fun s => U s ω) (lineage 1 fun j => C j ω) 0 : ℝ) ∂P = 2 := by
  rw [(division_and_burden_distributions h 1).2 0]
  norm_num [Finset.sum_range_succ, show Nat.stirlingFirst 1 1 = 1 by decide,
    show Nat.stirlingFirst 1 0 = 0 by decide]

/-- After one step, with no mutations, no cell carries one mutation. -/
example {U : ℕ × Fin 2 → Ω → ℕ} (h : IsYuleModel P 0 C U) :
    ∫ ω, (burdenCount (fun s => U s ω) (lineage 1 fun j => C j ω) 1 : ℝ) ∂P ≠ 1 := by
  rw [(division_and_burden_distributions h 1).2 1]
  norm_num [Finset.sum_range_succ, show Nat.stirlingFirst 1 1 = 1 by decide,
    show Nat.stirlingFirst 1 0 = 0 by decide]

end AnyModel

end DomainsTest.Biology.CancerGenomics.YuleMutationalBurden
