/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.PerturbSeq
import Mathlib.Probability.Distributions.Bernoulli
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Batteries.Tactic.Lint

/-! # Cancellation, recovery through an intermediate gene, and the two observation families -/

open Domains.Biology.Omics.PerturbSeq Matrix Relation MeasureTheory ProbabilityTheory

namespace DomainsTest.Biology.Omics.PerturbSeq

/-- The direct coefficient from `0` to `2` is `-1`, cancelling the path through `1`.

Sources: Derived example of Park and Li, arXiv:2601.01830v2, §3, Theorem 1. -/
private def triangle : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; -1, 1, 0]

private theorem triangle_response :
    (1 - triangle)⁻¹ = !![1, 0, 0; 1, 1, 0; 0, 1, 1] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [triangle, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

-- The symbolic path-sum calculation does not depend on the magnitudes or signs of the
-- coefficients or of the guide shift. In particular `c = -(b * a)` cancels the entire shift.
example (a b c τ : ℝ) (hc : c = -(b * a)) :
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; a, 0, 0; c, b, 0]
    (1 - B)⁻¹ 2 0 * τ = 0 := by
  dsimp only
  have h : ((1 - !![0, 0, 0; a, 0, 0; c, b, 0])⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0; a, 1, 0; c + b * a, b, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    ring
  rw [h, hc]
  simp

-- A nonzero direct coefficient need not give a marginal shift in the final coordinate.
example : triangle 2 0 ≠ 0 ∧ (1 - triangle)⁻¹ 2 0 = 0 ∧
    TransGen (fun u v => u ≠ v ∧ (1 - triangle)⁻¹ v u ≠ 0) 0 2 := by
  rw [triangle_response]
  refine ⟨by norm_num [triangle], rfl, TransGen.tail (b := (1 : Fin 3)) (.single ?_) ?_⟩ <;>
    exact ⟨by decide, by norm_num⟩

-- Reachability really is recovered from the observations, including in the cancellation case.
example (P : Fin 3 → Measure ℝ) [∀ j, IsProbabilityMeasure (P j)]
    (s : Fin 3 → Option {x : ℝ // 0 < x}) : TransGen (fun u v => u ≠ v ∧
      armZeroProb (P u) triangle (fun ω _ => ω) 0 (s v) (Pi.single u 1) v ≠
        armZeroProb (P u) triangle (fun ω _ => ω) 0 (s v) 0 v) 0 2 := by
  apply (identifiable_ancestry triangle Fin.val (fun i => by simp) ?_
    (fun _ => 1) (fun _ => one_ne_zero) P (fun _ ω _ => ω) (fun _ _ => measurable_id)
    (fun _ => 0) s 0 2).mp
  · exact .single (by norm_num [triangle])
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [triangle] at *

-- Unit mean gives different observable zero masses for Poisson and size-one Gamma mixing.
example : (countLaw none 0).real {0} = Real.exp (-1) := by
  simpa [countLaw] using ProbabilityTheory.poissonMeasure_real_singleton
    (Real.exp 0).toNNReal 0

example : (countLaw (some ⟨1, zero_lt_one⟩) 0).real {0} = 1 / 2 := by
  rw [countLaw, negBinomialMeasure_real_singleton zero_lt_one (Real.exp_pos _).le,
    negBinomialReal_zero]
  norm_num

-- The negative-binomial observation is exactly the gamma mixture at the matching shape and rate.
example (s : {x : ℝ // 0 < x}) (t : ℝ) (k : ℕ) :
    (countLaw (some s) t).real {k} =
      poissonMixtureReal (gammaMeasure s.val (s.val / Real.exp t)) k := by
  rw [countLaw, negBinomialMeasure_real_singleton s.property (Real.exp_pos _).le,
    poissonMixtureReal_gammaMeasure_mean s.property (Real.exp_pos _)]

-- The two models in the overlap witness agree on the actually assigned second-guide arm.
example : twoGeneCounts 0 0 (some true) = twoGeneCounts 1 0 (some true) :=
  noOverlap_same_counts_different_ancestry.1 (some true)

/-- The two-gene graph with its only edge from `0` to `1`, of weight one.

Sources: Derived example in Park and Li's model, arXiv:2601.01830v2, §2.2. -/
private def oneEdge : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- Code zero denotes the control, and code `j.succ` denotes the single guide at `j`.

Sources: Park and Li, arXiv:2601.01830v2, §2.1 (single-guide design). -/
private def assigned : Fin 3 → Option (Fin 2) := Fin.cases none some

/-- Stratum `j` puts probability one half on its own guide, one half on control, and zero
on the other guide.

Sources: Derived overlap test for Park and Li, arXiv:2601.01830v2, §§2.1–3. -/
private noncomputable def pairedArms (j : Fin 2) : Measure (Fin 3) :=
  bernoulliMeasure j.succ 0 ⟨1 / 2, by constructor <;> norm_num⟩

/-- The Poisson count kernel at gene `i` of the graph `0 → 1`, with unit guide effects,
unit depth and zero baseline drive. Its rate depends on the actually assigned guide.

Sources: Derived test in the model of Park and Li, arXiv:2601.01830v2, §2.2, (1)–(2). -/
private noncomputable def measuredGene (i : Fin 2) : Kernel (Fin 3 × Unit) ℕ :=
  let rate (a : Fin 3) := (Real.exp (((1 - oneEdge)⁻¹ *ᵥ
    (assigned a).elim 0 (fun j => Pi.single j (1 : ℝ))) i)).toNNReal
  poissonMeasureKernel.comap (fun z => rate z.1)
    ((measurable_of_countable rate).comp measurable_fst)

-- Two different comparison populations are needed: neither contains the other guide. The
-- observed conditional count law recovers the edge in the right direction but not in reverse.
example :
    let changed (u v : Fin 2) := u ≠ v ∧
      observedArmZero ((pairedArms u).prod (Measure.dirac ())) (measuredGene v)
        (fun z => assigned z.1) (some u) ≠
      observedArmZero ((pairedArms u).prod (Measure.dirac ())) (measuredGene v)
        (fun z => assigned z.1) none
    TransGen changed 0 1 ∧ ¬ TransGen changed 1 0 := by
  classical
  have hP (u : Fin 2) : IsProbabilityMeasure (pairedArms u) := by
    unfold pairedArms
    infer_instance
  have hK (u : Fin 2) : IsMarkovKernel (measuredGene u) := by
    unfold measuredGene
    infer_instance
  have hpos (u : Fin 2) : pairedArms u {a | assigned a = some u} ≠ 0 ∧
      pairedArms u {a | assigned a = none} ≠ 0 := by
    have := hP u
    constructor <;> apply (measureReal_eq_zero_iff (measure_ne_top (pairedArms u) _)).not.mp <;>
      rw [pairedArms, bernoulliMeasure_real_apply _ MeasurableSet.of_discrete] <;>
      norm_num [assigned]
  have hi (u j : Fin 2) (T : Set Unit) (hT : MeasurableSet T) :
      IndepSet {a | assigned a = some j} ((fun _ : Fin 3 => ()) ⁻¹' T) (pairedArms u) := by
    have := hP u
    rw [indepSet_iff_measure_inter_eq_mul MeasurableSet.of_discrete (measurable_const hT)
      (pairedArms u)]
    by_cases ht : () ∈ T <;> simp [ht]
  have hr : ∀ i j : Fin 2, oneEdge i j ≠ 0 → j.val < i.val := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [oneEdge]
  have obs := identifiable_ancestry_from_observed_arms oneEdge Fin.val
    (fun i => by simpa only [Fintype.card_fin] using i.isLt) hr
    (fun _ => 1) (fun _ => one_ne_zero) pairedArms (fun _ => Measure.dirac ()) assigned
    (fun _ => MeasurableSet.of_discrete) (fun _ => ()) measurable_const hi hpos
    (fun _ _ => (0 : Fin 2 → ℝ)) (fun _ _ => measurable_const) (fun _ => 0) (fun _ => none)
    (fun _ v => measuredGene v) (by
      intro u v z
      simp [measuredGene, countLaw])
  refine ⟨(obs 0 1).mp (.single (by norm_num [oneEdge])), fun h => ?_⟩
  obtain ⟨k, _, hk⟩ := TransGen.tail'_iff.mp ((obs 1 0).mpr h)
  fin_cases k <;> norm_num [oneEdge] at hk

#print axioms Domains.Biology.Omics.PerturbSeq.observedArmZero_eq_armZeroProb
#print axioms Domains.Biology.Omics.PerturbSeq.identifiable_ancestry_from_observed_arms
#print axioms Domains.Biology.Omics.PerturbSeq.identifiable_ancestry
#print axioms Domains.Biology.Omics.PerturbSeq.noOverlap_same_counts_different_ancestry
#lint only unusedArguments in Domains.Biology.Omics.PerturbSeq

end DomainsTest.Biology.Omics.PerturbSeq
