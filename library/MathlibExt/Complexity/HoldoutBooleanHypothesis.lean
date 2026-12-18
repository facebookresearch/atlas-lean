/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HoeffdingBounded
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace MathlibExt.Complexity.Learning

open Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory Real

/-- **Selecting a Boolean predictor on a shared validation batch.**
Fix a finite nonempty list of Boolean hypotheses and a Boolean target on a finite discrete
example space with any probability law. Draw $m>0$ fresh examples independently from that
law, and select a hypothesis of least observed error. For any $t>0$, except on an event of
probability at most $2N\exp(-2mt^2)$, its true error is at most $2t$ above the best true
error in the list, where $N$ is the number of hypotheses. All hypotheses use the same
validation examples; ties in empirical error may be resolved by any fixed minimizer.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 3.40(a–b), pp. 89–90, asks about checking a hypothesis and
improving confidence in the learning setting of §3.4. The explicit shared-validation estimate
for a supplied list and arbitrary finite example law is proved here. -/
theorem holdout_boolean_hypothesis {X I : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype I] [Nonempty I] (μ : Measure X) [IsProbabilityMeasure μ]
    (label : X → Bool) (h : I → X → Bool) (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 0 < t) :
    let loss := fun i x => if h i x ≠ label x then (1:ℝ) else 0
    let risk := fun i => ∫ x, loss i x ∂μ
    let emp := fun i (s : Fin m → X) => 𝔼 j, loss i (s j)
    let batch := Measure.pi (fun _ : Fin m => μ)
    (∃ choose : (Fin m → X) → I, ∀ s i, emp (choose s) s ≤ emp i s) ∧
      ∀ choose : (Fin m → X) → I, (∀ s i, emp (choose s) s ≤ emp i s) →
      batch.real {s | ∃ i, risk i + 2*t < risk (choose s)} ≤
        2*Fintype.card I*Real.exp (-2*m*t^2) := by
  classical
  intro loss risk emp batch
  constructor
  · choose choose _ least using fun s => exists_min_image univ (fun i => emp i s) univ_nonempty
    exact ⟨choose,fun s i => least s i (mem_univ _)⟩
  intro choose best
  let bad i := {s : Fin m → X | t ≤ |emp i s-risk i|}
  have single i : batch.real (bad i) ≤ 2*exp (-2*m*t^2) := by
    let Z (j : Fin m) (s : Fin m → X) := loss i (s j)
    have meas : Measurable (loss i) := measurable_of_finite _
    have ind : iIndepFun Z batch := iIndepFun_pi fun _ => meas.aemeasurable
    have mean (j : Fin m) : (∫ s, Z j s ∂batch) = risk i := integral_comp_eval
      (μ := fun _ : Fin m => μ) (i := j) meas.aestronglyMeasurable
    have bounded j : ∀ᵐ s ∂batch, Z j s ∈ Set.Icc (0:ℝ) 1 := .of_forall fun s => by
      dsimp [Z,loss]; split <;> norm_num
    have htail := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le ind
      (fun j => (meas.comp (measurable_pi_apply j)).aemeasurable) bounded ht.le
    simp only [mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at htail
    have mp : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    convert htail using 2
    · ext s; simp [bad,emp,Z,Fintype.expect_eq_sum_div_card,div_eq_inv_mul,mp]
    · ring
  have inc : {s | ∃ i, risk i + 2*t < risk (choose s)} ⊆ ⋃ i, bad i := by
    rintro s ⟨i,strict⟩; by_contra outside
    have good j : |emp j s-risk j| < t := lt_of_not_ge (fun fail =>
      outside (Set.mem_iUnion.mpr ⟨j,fail⟩))
    have a := abs_lt.mp (good i); have b := abs_lt.mp (good (choose s)); linarith [best s i]
  calc _ ≤ batch.real (⋃ i, bad i) := measureReal_mono inc
       _ ≤ ∑ i, batch.real (bad i) := measureReal_iUnion_fintype_le ..
       _ ≤ ∑ _i : I, 2*exp (-2*m*t^2) := sum_le_sum fun i _ => single i
       _ = _ := by simp; ring

end MathlibExt.Complexity.Learning
