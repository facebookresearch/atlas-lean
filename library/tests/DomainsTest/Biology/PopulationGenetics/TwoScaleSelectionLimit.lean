/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit
import Mathlib.Tactic.NormNum

/-!
# Tests of the two-scale selection limit

The neutral pair row contains one merger. The endpoint configurations have zero within-group
rates. A sequence of absorbing configurations tests the entire convergence theorem without
assuming the existence of the limit law.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted
open Domains.Biology.PopulationGenetics.TwoScaleSelection

namespace DomainsTest.Biology.PopulationGenetics.TwoScaleSelection

example (w θ : ℝ) (g : List ℕ → ℝ) :
    momentRow 0 0 (2 * w * θ) [0, 0] g = 2 * w * θ * (g [1] - g [0, 0]) := by
  norm_num [momentRow, mergeSum]

example (σ ρ : ℝ) (g : List ℕ → ℝ) :
    momentRow σ ρ 0 [1] g = 2 * (g [0] - g [1]) + 2 * σ * (g [2] - g [1]) +
      ρ * (g [2] - g [0, 1]) := by
  norm_num [momentRow, mergeSum, mul_comm σ 2]

example (n : ℕ+) (σ : ℝ) (f : ℝ → ℝ) :
    siteDrift n σ f 0 = 0 ∧ siteDrift n σ f (Fin.last n.val) = 0 := by
  simp [siteDrift]

example (p : CPath) : (restrictPath 0 p).val ⟨0, le_rfl, le_rfl⟩ = p 0 := rfl

example (w σ ρ : ℝ) (hw : 0 < w) (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) :
    ∃! μ, IsFlemingViotLaw w 1 σ ρ
      (LevyProkhorov.ofMeasure
        (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure unitInterval)) μ := by
  let n : ℕ → ℕ+ := fun k => ⟨k + 1, Nat.succ_pos _⟩
  let P : ProbabilityMeasure Unit := ⟨Measure.dirac (), inferInstance⟩
  let ν : State := LevyProkhorov.ofMeasure (⟨Measure.dirac 0, inferInstance⟩ :
    ProbabilityMeasure unitInterval)
  let x := fun k => (fun _ => 0 : Configuration (n k) (n k))
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) := ⊤
  let path := fun k => ContinuousMap.const ℝ≥0 (empirical (n k) (n k) (x k))
  have hn : Tendsto (fun k => (n k : ℕ)) atTop atTop := tendsto_add_atTop_nat 1
  have hratio : Tendsto (fun k => (n k : ℝ) / (n k : ℝ)) atTop (𝓝 1) := by
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun k =>
      (div_self (by exact_mod_cast (n k).ne_zero : (n k : ℝ) ≠ 0)).symm)
  have hi (k) : iIndepFun (fun i (_ : Unit) => position (n k) (x k i)) (P : Measure Unit) := by
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_
    intro S A _
    rw [show (P : Measure Unit) = Measure.dirac () from rfl]
    let B := fun i => (fun _ : Unit => position (n k) (x k i)) ⁻¹' A i
    change Measure.dirac () (⋂ i ∈ S, B i) = ∏ i ∈ S, Measure.dirac () (B i)
    by_cases h : ∀ i ∈ S, () ∈ B i
    · rw [Measure.dirac_apply_of_mem (Set.mem_iInter₂.mpr h)]
      exact (Finset.prod_eq_one fun i hi => Measure.dirac_apply_of_mem (h i hi)).symm
    · push Not at h
      obtain ⟨i, hi, hnot⟩ := h
      rw [Finset.prod_eq_zero hi (by rw [Measure.dirac_apply, Set.indicator_of_notMem hnot])]
      rw [Measure.dirac_apply, Set.indicator_of_notMem]
      exact fun h => hnot (Set.mem_iInter₂.mp h i hi)
  have hl (k i) : HasLaw (fun _ : Unit => position (n k) (x k i)) ν.toMeasure
      (P : Measure Unit) := by
    refine ⟨measurable_const.aemeasurable, ?_⟩
    have hz : position (n k) (x k i) = 0 := Subtype.ext (by simp [x, position])
    rw [Measure.map_const, measure_univ, one_smul, hz]
    rfl
  obtain ⟨_, μ, hm, hu, _⟩ := empiricalMeasure_flemingViot_limit w 1 σ ρ hw one_pos hσ hρ
    n n hn hn hratio (fun _ => ν) ν tendsto_const_nhds (fun _ => Unit) (fun _ => P)
    (fun _ => ℱ) (fun k _ _ => x k) (fun k => stronglyAdapted_const ℱ (x k))
    (fun _ _ => continuous_const.isCadlag) hi hl (by
      intro k F
      have hx (i j : Fin (n k).val) : Function.update (x k) j (x k i) = x k :=
        Function.update_eq_self j (x k)
      have hz (i : Fin (n k).val) : (x k i).val = 0 := rfl
      have gen : particleGenerator (n k) (n k) w (σ / (n k : ℝ)) (ρ / (n k : ℝ)) F (x k) = 0 := by
        simp only [particleGenerator, hx, hz, Nat.cast_zero, zero_mul, zero_div, mul_zero,
          sub_self, add_zero, Finset.sum_const_zero]
      simp only [gen, sub_self, intervalIntegral.integral_zero]
      exact martingale_const ℱ _ (0 : ℝ))
    (fun k T _ => restrictPath T (path k)) (fun _ _ _ _ => rfl)
    (fun _ _ => measurable_const.aemeasurable)
  exact ⟨μ, hm, hu⟩

end DomainsTest.Biology.PopulationGenetics.TwoScaleSelection
