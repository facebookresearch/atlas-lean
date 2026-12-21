/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.CanonicalModel
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Canonical bandit model: a two-armed Bernoulli bandit

A computation from the canonical bandit model on a two-armed Bernoulli bandit, whose arm `i` pays
`1` with probability `p i` and `0` otherwise (Mathlib's `bernoulliMeasure 1 0 (p i)`), under the
win-stay, lose-shift policy: pull arm `0` first, then pull the last arm again if it paid `1` and
the other arm if it paid `0`. The arms of the first two rounds are `(0, 0)` with probability `p 0`
and `(0, 1)` with probability `1 - p 0`. Unlike a point-mass bandit with a constant policy, the
law of the second arm depends on the reward law of the first arm through the policy, so the
example exercises the alternation of policy and reward kernels in `canonicalLaw`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.Bernoulli

open MeasureTheory ProbabilityTheory unitInterval Cslib.MachineLearning.Bandit

/-- The two-armed Bernoulli bandit: arm `i` pays `1` with probability `p i` and `0` otherwise. -/
noncomputable def bernoulliBandit (p : Fin 2 → I) : StochasticBandit 2 where
  law i := bernoulliMeasure (1 : ℝ) 0 (p i)
  isProbabilityMeasure_law _ := inferInstance

/-- The arm pulled by win-stay, lose-shift after a history of `t` rounds: arm `0` in the first
round; afterwards the arm of the last round if its reward was `1`, and the other arm otherwise. -/
noncomputable def wslsArm : (t : ℕ) → History 2 t → Fin 2
  | 0, _ => 0
  | t + 1, h => if (h (Fin.last t)).2 = 1 then (h (Fin.last t)).1 else 1 - (h (Fin.last t)).1

theorem measurable_wslsArm (t : ℕ) : Measurable (wslsArm t) := by
  cases t with
  | zero => exact measurable_const
  | succ t =>
      have hev : Measurable fun h : History 2 (t + 1) => h (Fin.last t) :=
        measurable_pi_apply _
      have hfst : Measurable fun h : History 2 (t + 1) => (h (Fin.last t)).1 := hev.fst
      have hsnd : Measurable fun h : History 2 (t + 1) => (h (Fin.last t)).2 := hev.snd
      have hset : MeasurableSet {h : History 2 (t + 1) | (h (Fin.last t)).2 = 1} :=
        hsnd (measurableSet_singleton 1)
      have hsub : Measurable fun h : History 2 (t + 1) => 1 - (h (Fin.last t)).1 :=
        Measurable.sub measurable_const hfst
      exact Measurable.ite hset hfst hsub

/-- The win-stay, lose-shift policy for two arms, a deterministic policy. -/
noncomputable def winStayLoseShift : Policy 2 where
  kernel t := Kernel.deterministic (wslsArm t) (measurable_wslsArm t)
  isMarkovKernel_kernel _ := inferInstance

/-- Under win-stay, lose-shift on the two-armed Bernoulli bandit with success probabilities
`p 0` and `p 1`, the arms of the first two rounds are `(0, 0)` with probability `p 0` (the first
pull of arm `0` pays `1`) and `(0, 1)` with probability `1 - p 0`. -/
theorem map_arms_canonicalLaw_winStayLoseShift (p : Fin 2 → I) :
    (canonicalLaw (bernoulliBandit p) winStayLoseShift 2).map (fun h ↦ ((h 0).1, (h 1).1)) =
      bernoulliMeasure ((0 : Fin 2), (0 : Fin 2)) (0, 1) (p 0) := by
  have hcast0 : (0 : Fin 2) = Fin.castSucc 0 := by decide
  have hlast1 : (1 : Fin 2) = Fin.last 1 := by decide
  have hlast0 : (0 : Fin 1) = Fin.last 0 := by decide
  have hFinSub : (1 : Fin 2) - 0 = 1 := by decide
  have hsnoc10 : ∀ (h : History 2 1) (y : Fin 2 × ℝ),
      (Fin.snoc h y : History 2 2) 0 = h 0 := fun h y => by rw [hcast0, Fin.snoc_castSucc]
  have hsnoc11 : ∀ (h : History 2 1) (y : Fin 2 × ℝ),
      (Fin.snoc h y : History 2 2) 1 = y := fun h y => by rw [hlast1, Fin.snoc_last]
  have hsnoc00 : ∀ (h : History 2 0) (y : Fin 2 × ℝ),
      (Fin.snoc h y : History 2 1) 0 = y := fun h y => by rw [hlast0, Fin.snoc_last]
  have hsnoc_last0 : ∀ (h : History 2 0) (y : Fin 2 × ℝ),
      (Fin.snoc h y : History 2 1) (Fin.last 0) = y := fun h y => by rw [← hlast0, hsnoc00]
  have hwsls1 : ∀ h : History 2 1, wslsArm 1 h =
      (if (h (Fin.last 0)).2 = 1 then (h (Fin.last 0)).1 else 1 - (h (Fin.last 0)).1) :=
    fun h => rfl
  have harms : Measurable fun h : History 2 2 => ((h 0).1, (h 1).1) :=
    (measurable_pi_apply _).fst.prodMk (measurable_pi_apply _).fst
  have hsnoc1 : Measurable (fun p : (History 2 1 × Fin 2) × ℝ =>
      (Fin.snoc p.1.1 (p.1.2, p.2) : History 2 2)) := History.measurable_snoc 1
  have hG : Measurable fun q : History 2 1 × Fin 2 => ((q.1 0).1, q.2) :=
    ((measurable_pi_apply _).comp measurable_fst).fst.prodMk measurable_snd
  have hpair : Measurable fun h : History 2 1 => (h, wslsArm 1 h) :=
    measurable_id.prodMk (measurable_wslsArm 1)
  have hF : Measurable fun h : History 2 1 => ((h 0).1, wslsArm 1 h) :=
    (measurable_pi_apply _).fst.prodMk (measurable_wslsArm 1)
  have hsnoc0 : Measurable (fun p : (History 2 0 × Fin 2) × ℝ =>
      (Fin.snoc p.1.1 (p.1.2, p.2) : History 2 1)) := History.measurable_snoc 0
  have hG0 : Measurable (fun p : (History 2 0 × Fin 2) × ℝ =>
      (p.1.2, if p.2 = 1 then p.1.2 else 1 - p.1.2)) := by
    have h12 : Measurable fun p : (History 2 0 × Fin 2) × ℝ => p.1.2 :=
      measurable_snd.comp measurable_fst
    have hset : MeasurableSet {p : (History 2 0 × Fin 2) × ℝ | p.2 = 1} :=
      measurable_snd (measurableSet_singleton 1)
    exact h12.prodMk (Measurable.ite hset h12 (Measurable.sub measurable_const h12))
  have hmu2 : canonicalLaw (bernoulliBandit p) winStayLoseShift 2 =
      (((canonicalLaw (bernoulliBandit p) winStayLoseShift 1 ⊗ₘ winStayLoseShift.kernel 1) ⊗ₘ
        (bernoulliBandit p).rewardKernel 1).map fun p : (History 2 1 × Fin 2) × ℝ =>
        (Fin.snoc p.1.1 (p.1.2, p.2) : History 2 2)) :=
    canonicalLaw_succ (bernoulliBandit p) winStayLoseShift 1
  have hcomp1 : (fun h : History 2 2 => ((h 0).1, (h 1).1)) ∘
      (fun p : (History 2 1 × Fin 2) × ℝ => (Fin.snoc p.1.1 (p.1.2, p.2) : History 2 2)) =
      fun p : (History 2 1 × Fin 2) × ℝ => ((p.1.1 0).1, p.1.2) := by
    funext p
    change (((Fin.snoc p.1.1 (p.1.2, p.2) : History 2 2) 0).1,
      ((Fin.snoc p.1.1 (p.1.2, p.2) : History 2 2) 1).1) = _
    rw [hsnoc10, hsnoc11]
  have hfac1 : (fun p : (History 2 1 × Fin 2) × ℝ => ((p.1.1 0).1, p.1.2)) =
      (fun q : History 2 1 × Fin 2 => ((q.1 0).1, q.2)) ∘ Prod.fst := rfl
  have hfst1 : (((canonicalLaw (bernoulliBandit p) winStayLoseShift 1 ⊗ₘ
      winStayLoseShift.kernel 1) ⊗ₘ (bernoulliBandit p).rewardKernel 1).map Prod.fst =
      (canonicalLaw (bernoulliBandit p) winStayLoseShift 1 ⊗ₘ winStayLoseShift.kernel 1)) :=
    Measure.fst_compProd _ _
  have hk1 : winStayLoseShift.kernel 1 =
      Kernel.deterministic (wslsArm 1) (measurable_wslsArm 1) := rfl
  have hcomp2 : (fun q : History 2 1 × Fin 2 => ((q.1 0).1, q.2)) ∘
      (fun h : History 2 1 => (h, wslsArm 1 h)) =
      fun h : History 2 1 => ((h 0).1, wslsArm 1 h) := rfl
  have hmu1 : canonicalLaw (bernoulliBandit p) winStayLoseShift 1 =
      (((canonicalLaw (bernoulliBandit p) winStayLoseShift 0 ⊗ₘ winStayLoseShift.kernel 0) ⊗ₘ
        (bernoulliBandit p).rewardKernel 0).map fun p : (History 2 0 × Fin 2) × ℝ =>
        (Fin.snoc p.1.1 (p.1.2, p.2) : History 2 1)) :=
    canonicalLaw_succ (bernoulliBandit p) winStayLoseShift 0
  have hcomp3 : (fun h : History 2 1 => ((h 0).1, wslsArm 1 h)) ∘
      (fun p : (History 2 0 × Fin 2) × ℝ => (Fin.snoc p.1.1 (p.1.2, p.2) : History 2 1)) =
      fun p : (History 2 0 × Fin 2) × ℝ => (p.1.2, if p.2 = 1 then p.1.2 else 1 - p.1.2) := by
    funext p
    change (((Fin.snoc p.1.1 (p.1.2, p.2) : History 2 1) 0).1,
      wslsArm 1 (Fin.snoc p.1.1 (p.1.2, p.2) : History 2 1)) = _
    rw [hsnoc00, hwsls1, hsnoc_last0]
  have hmu0 := canonicalLaw_zero (bernoulliBandit p) winStayLoseShift
  have hk0 : winStayLoseShift.kernel 0 =
      Kernel.deterministic (wslsArm 0) (measurable_wslsArm 0) := rfl
  have hinner : ∀ d : History 2 0, ((Measure.dirac d).compProd
      (Kernel.deterministic (wslsArm 0) (measurable_wslsArm 0))) =
      Measure.dirac (d, (0 : Fin 2)) := by
    intro d
    rw [Measure.compProd_deterministic, Measure.map_dirac]
    rfl
  have hdirac : ∀ d : History 2 0,
      ((Measure.dirac (d, (0 : Fin 2)) :
        Measure (History 2 0 × Fin 2)).compProd ((bernoulliBandit p).rewardKernel 0)) =
      (((bernoulliBandit p).rewardKernel 0) (d, (0 : Fin 2))).map
        (Prod.mk (d, (0 : Fin 2))) := by
    intro d
    refine Measure.ext fun s hs => ?_
    rw [Measure.dirac_compProd_apply hs, Measure.map_apply measurable_prodMk_left hs]
  have hmk : ∀ d : History 2 0,
      Measurable (Prod.mk (d, (0 : Fin 2)) : ℝ → (History 2 0 × Fin 2) × ℝ) :=
    fun _ => measurable_prodMk_left
  have hlaw0 : (bernoulliBandit p).law (0 : Fin 2) = bernoulliMeasure 1 0 (p 0) := rfl
  have hcompG : ∀ d : History 2 0, (fun p : (History 2 0 × Fin 2) × ℝ =>
        (p.1.2, if p.2 = 1 then p.1.2 else 1 - p.1.2)) ∘ Prod.mk (d, (0 : Fin 2)) =
      fun x : ℝ => ((0 : Fin 2), if x = 1 then (0 : Fin 2) else 1) := by
    intro d
    funext x
    change ((0 : Fin 2), if x = 1 then (0 : Fin 2) else 1 - (0 : Fin 2)) = _
    rw [hFinSub]
  have hfB : Measurable fun x : ℝ => ((0 : Fin 2), if x = 1 then (0 : Fin 2) else 1) := by
    have hset : MeasurableSet {x : ℝ | x = 1} := measurable_id (measurableSet_singleton 1)
    exact measurable_const.prodMk (Measurable.ite hset measurable_const measurable_const)
  rw [hmu2, Measure.map_map harms hsnoc1, hcomp1, hfac1]
  rw [← Measure.map_map hG measurable_fst, hfst1, hk1, Measure.compProd_deterministic]
  rw [Measure.map_map hG hpair, hcomp2, hmu1, Measure.map_map hF hsnoc0, hcomp3]
  rw [hmu0, hk0, hinner, hdirac, Measure.map_map hG0 (hmk _), hcompG]
  simp only [StochasticBandit.rewardKernel_apply]
  rw [hlaw0]
  rw [map_bernoulliMeasure' 1 0 hfB (p 0)]
  simp

end CSLibExtTest.MachineLearning.Bandit.Bernoulli
