/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SpatialTransmissionLikelihood
import Mathlib.Data.EReal.BigOperators
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-! # Checks on the discrete-time likelihood for a spatial transmission kernel -/

open MeasureTheory ProbabilityTheory
open Domains.Biology.Epidemiology.SpatialTransmission

namespace DomainsTest.Biology.Epidemiology.SpatialTransmissionLikelihood

variable {ι Θ : Type*} [Fintype ι] [DecidableEq ι]

-- Independent trials with the probabilities of the model exist for every nonnegative force of
-- infection, so the theorems on trials are not about nothing.
example (r : ι → ι → ℝ) (h : ℝ → ℝ) (I : ℕ → Finset ι)
    (hl : ∀ i s, 0 ≤ forceOfInfection r h I i s) :
    ∃ (μ : Measure (ι × ℕ → Bool)) (A : ι → ℕ → Set (ι × ℕ → Bool)),
      (∀ i s, MeasurableSet (A i s)) ∧ iIndepSet (fun p : ι × ℕ => A p.1 p.2) μ ∧
        ∀ i s, μ.real (A i s) = 1 - Real.exp (-forceOfInfection r h I i s) := by
  let q (p : ι × ℕ) : unitInterval := ⟨1 - Real.exp (-forceOfInfection r h I p.1 p.2),
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (hl _ _))),
    sub_le_self _ (Real.exp_pos _).le⟩
  let P (p : ι × ℕ) : Measure Bool := bernoulliMeasure true false (q p)
  have hm (p : ι × ℕ) : MeasurableSet ((fun w : ι × ℕ → Bool => w p) ⁻¹' {true}) :=
    measurable_pi_apply p (measurableSet_singleton true)
  refine ⟨Measure.infinitePi P, fun i s => (fun w => w (i, s)) ⁻¹' {true}, fun i s => hm (i, s),
    ?_, fun i s => ?_⟩
  · rw [iIndepSet_iff_meas_biInter hm]
    intro s
    exact (iIndepFun_infinitePi (P := P) (X := fun _ => id) fun _ => measurable_id)
      |>.measure_inter_preimage_eq_mul s (sets := fun _ => {true})
        fun _ _ => measurableSet_singleton true
  · rw [measureReal_def, (measurePreserving_eval_infinitePi P (i, s)).measure_preimage
      (measurableSet_singleton true).nullMeasurableSet]
    simp [P, q]

-- The sum over the units, grouped by their fates: infected (`M`), culled (`C`) and neither.
example (r : ι → ι → ℝ) (h : Θ → ℝ → ℝ) (I : ℕ → Finset ι) (tEnd : ℕ) (M C : Finset ι)
    (hMC : Disjoint M C) (tInf tCul : ι → ℕ) (θ : Θ) :
    logLikelihood r h I tEnd (fun i => if i ∈ M then .infected (tInf i) else
        if i ∈ C then .culled (tCul i) else .uninfected) θ =
      ((-∑ k ∈ (M ∪ C)ᶜ, cumulativeForce r (h θ) I k (tEnd - 1) : ℝ) : EReal) +
        ((-∑ l ∈ C, cumulativeForce r (h θ) I l (tCul l - 1) : ℝ) : EReal) +
        ∑ m ∈ M, (ENNReal.log (ENNReal.ofReal
          (1 - Real.exp (-forceOfInfection r (h θ) I m (tInf m)))) -
            (cumulativeForce r (h θ) I m (tInf m - 1) : ℝ)) := by
  rw [logLikelihood, ← Finset.sum_add_sum_compl (M ∪ C), Finset.sum_union hMC, add_comm,
    add_comm (∑ m ∈ M, _), ← add_assoc]
  congr 1
  · congr 1
    · rw [← Finset.sum_neg_distrib, EReal.coe_finsetSum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_compl, Finset.mem_union, not_or] at hk
      simp [hk.1, hk.2]
    · rw [← Finset.sum_neg_distrib, EReal.coe_finsetSum]
      refine Finset.sum_congr rfl fun l hl => ?_
      simp [hl, Finset.disjoint_right.1 hMC hl]
  · exact Finset.sum_congr rfl fun m hm => by simp [hm]

-- An infection on a day on which no other unit is infectious has log-likelihood `-∞`.
example (r : ι → ι → ℝ) (h : Θ → ℝ → ℝ) (I : ℕ → Finset ι) (tEnd t : ℕ) (fate : ι → Fate) (θ : Θ)
    (i : ι) (hi : fate i = .infected t) (hI : I t ⊆ {i}) :
    logLikelihood r h I tEnd fate θ = ⊥ := by
  have h0 : forceOfInfection r (h θ) I i t = 0 := by
    rw [forceOfInfection, Finset.sum_eq_zero]
    intro j hj
    exact absurd (Finset.mem_singleton.1 (hI (Finset.mem_of_mem_erase hj)))
      (Finset.ne_of_mem_erase hj)
  rw [logLikelihood, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi]
  simp [h0]

-- Unit `0` is infectious every day and unit `1` escapes on days `1` and `2`, then is infected on
-- day `3`, each with probability `1 / 2`: the likelihood is `1 / 8`.
example : logLikelihood (fun _ _ : Fin 2 => 1) (fun c _ => c) (fun _ => {0}) 5
    ![.culled 1, .infected 3] (Real.log 2) = ((-3 * Real.log 2 : ℝ) : EReal) := by
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have h0 (t : ℕ) : forceOfInfection (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ => Real.log 2)
      (fun _ => {0}) 0 t = 0 := by
    simp [forceOfInfection]
  have h1 (t : ℕ) : forceOfInfection (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ => Real.log 2)
      (fun _ => {0}) 1 t = Real.log 2 := by
    rw [forceOfInfection, Finset.erase_eq_of_notMem (by decide), Finset.sum_singleton]
  rw [logLikelihood, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cumulativeForce, h0, h1, h2]
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, ENNReal.log_ofReal_of_pos (by norm_num),
    Real.log_inv]
  norm_cast
  simp
  ring

-- One infectious unit with the constant daily hazard `c` for `T` days.
example (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (T : ℕ) :
    Real.exp (-cumulativeForce (fun a b => dist (x a) (x b)) (fun _ => c) (fun _ => {0}) 1 T) =
      Real.exp (-(c * T)) := by
  simp [cumulativeForce, forceOfInfection, Finset.erase_eq_of_notMem, mul_comm]

end DomainsTest.Biology.Epidemiology.SpatialTransmissionLikelihood
