/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.OneRoundMarginal
public import MathlibExt.Probability.Concentration.Bernstein
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two-sided concentration of the *raw* outside linear term at a fixed history. -/

@[expose] public section

namespace FourFiveColouring

namespace LinearFlags

open Finset MeasureTheory ProbabilityTheory unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset OneRoundMarginal HistoryUnion

private theorem mass_eq {E : Type*} [Fintype E] [DecidableEq E] (q : I) (P : (E → Bool) → Prop) :
    mass (atom q) P = (randomSubsetLaw (fun _ : E => q)).real {ω | P ω} := by
  classical
  unfold mass atom
  rw [← sum_filter,sum_measureReal_singleton]
  congr 1
  ext ω
  simp

/-- **Bernstein bound for a weighted column.** For independent finite Boolean flags at rate $q$,
with weights in $[0,P]$ of sum at most $U$ and $P,t\geq0$, the probability of absolute deviation
at least $t$ from $q\sum_g a_g$ is at most $2\exp(-t^2/(2(qPU+Pt/3)))$, using zero for division by
zero.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem bernstein {E : Type*} [Fintype E] [DecidableEq E] (q : I) (a : E → ℝ)
    (ha : ∀ g, 0 ≤ a g) {P U t : ℝ} (hP : ∀ g, a g ≤ P) (hp : 0 ≤ P)
    (hU : (∑ g, a g) ≤ U) (ht : 0 ≤ t) :
    mass (atom q) (fun ω => t ≤ |(∑ g ∈ raw ω, a g) - (q : ℝ) * ∑ g, a g|) ≤
      2 * Real.exp (-(t ^ 2 / (2 * ((q : ℝ) * P * U + P * t / 3)))) := by
  classical
  let μ := randomSubsetLaw (fun _ : E => q)
  let f (g : E) (b : Bool) : ℝ := (if b then a g else 0) - (q : ℝ) * a g
  let Y (g : E) (ω : E → Bool) := f g (ω g)
  have project (g : E) (F : Bool → ℝ) :
      (∫ ω, F (ω g) ∂μ) = q * F true + (1 - (q : ℝ)) * F false := by
    let ev (ω : E → Bool) := ω g
    have mp : MeasurePreserving ev μ (bernoulliMeasure true false q) := measurePreserving_eval _ g
    have h := integral_map mp.measurable.aemeasurable (f := F)
      ((measurable_of_finite F).aestronglyMeasurable (μ := Measure.map ev μ))
    rw [mp.map_eq,integral_bernoulliMeasure] at h
    exact h.symm
  let idx := (Fintype.equivFin E).symm
  have ind : iIndepFun Y μ := iIndepFun_pi (X := f) (fun g => (measurable_of_finite _).aemeasurable)
  have mean (g : E) : ∫ ω, Y g ω ∂μ = 0 := by
    rw [show (∫ ω, Y g ω ∂μ) = _ from project g (f g)]; simp [f]; ring
  have second (g : E) : ∫ ω, (Y g ω) ^ 2 ∂μ ≤ (q : ℝ) * P * a g := by
    rw [show (∫ ω, (Y g ω) ^ 2 ∂μ) = _ from project g (fun b => (f g b) ^ 2)]
    calc
      _ = (q : ℝ) * (1 - q) * (a g) ^ 2 := by simp [f]; ring
      _ ≤ (q : ℝ) * 1 * (a g) ^ 2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self _ q.2.1) q.2.1) (sq_nonneg _)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (hP g) (ha g)
        nlinarith only [mul_le_mul_of_nonneg_left h q.2.1]
  have bdd (g : E) (ω : E → Bool) : |Y g ω| ≤ P := by
    dsimp [Y,f]
    have h := mul_le_mul_of_nonneg_right q.2.2 (ha g)
    have h' := mul_nonneg q.2.1 (ha g)
    split <;> rw [abs_le] <;> constructor <;> linarith [ha g,hP g]
  have var : (∑ i, ∫ ω, (Y (idx i) ω) ^ 2 ∂μ) ≤ (q : ℝ) * P * U := by
    refine (sum_le_sum (fun i _ => second (idx i))).trans ?_
    rw [← mul_sum, idx.sum_comp a]
    exact mul_le_mul_of_nonneg_left hU (mul_nonneg q.2.1 hp)
  have b := bernstein_inequality (P := μ) hp ht (ind.precomp idx.injective)
    (fun _ => measurable_of_finite _) (fun i => mean (idx i))
    (fun i => ae_of_all _ (bdd (idx i))) var
  have eq (ω : E → Bool) : (∑ i, Y (idx i) ω) = (∑ g ∈ raw ω, a g) - q * ∑ g, a g := by
    rw [idx.sum_comp (fun g => Y g ω)]
    simp only [Y,f,sum_sub_distrib,← mul_sum,raw,sum_filter]
  simp_rw [eq] at b
  rw [mass_eq]
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr b |>.trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end LinearFlags

end FourFiveColouring
