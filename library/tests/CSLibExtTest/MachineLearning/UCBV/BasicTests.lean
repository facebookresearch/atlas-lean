/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.UCBV.Basic

/-!
# UCB-V tests

* The empirical variance, the library's plug-in sample variance, has divisor $s$: the rewards $0, 2$
  have mean $1$ and variance $1$; it is $0$ with no reward and for a constant sequence, and it is
  the mean of the squares minus the square of the mean.
* The bound with the rewards $0, 2$: the square-root term, the term in $c$, and a negative
  exploration value, whose square root is $0$.
* An arm not played has index $+\infty$, so after the empty history every arm ties and `ucbvArm`,
  the arm of `ucbv`, which breaks ties toward the least arm, is arm $0$; after one round on arm $1$,
  it is the arm not yet played, arm $0$.
* With $b = 1$, $c = 0$ and $\mathcal E \equiv 2$, the variance decides between equal means: after
  the rewards $0, 2$ on arm $0$ and $1, 1$ on arm $1$, arm $0$ has the larger index, $1 + \sqrt 2$
  against $1$, so every UCB-V policy with these constants plays it.
* With $b = c = 0$ and $\mathcal E \equiv 0$, `ucbvArm` breaks a tie between played arms toward
  the least arm, and the larger mean wins.
* The specification: the least-arm policy satisfies it; with one arm every policy satisfies it; the
  policy that always plays arm $1$ of two does not; every UCB-V policy plays the arm not yet played.
* Round robin: on any reward stacks, the least-arm rule plays each of three arms once in the first
  three rounds, and each at least once in every later history.
-/

namespace CSLibExtTest.MachineLearning.UCBV

open MeasureTheory ProbabilityTheory Finset
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.UCBV
open Cslib.MachineLearning.UCB (empMean)

/-! ## The empirical variance and the bound -/

/-- The sequence $0, 2, 0, 0, \dots$. -/
def zeroTwo : ℕ → ℝ := fun m ↦ if m = 1 then 2 else 0

theorem empMean_zeroTwo : empMean zeroTwo 2 = 1 := by
  norm_num [empMean, sum_range_succ, zeroTwo]

/-- The empirical variance of $0, 2$ is $1$: the divisor is $2$, not $1$. -/
theorem empiricalVar_zeroTwo : Bootstrap.empiricalVar zeroTwo 2 = 1 := by
  norm_num [Bootstrap.empiricalVar, Bootstrap.sampleMean_range, sum_range_succ, zeroTwo]

/-- With no reward the empirical variance is $0$. -/
example (r : ℕ → ℝ) : Bootstrap.empiricalVar r 0 = 0 := by simp [Bootstrap.empiricalVar]

/-- A constant sequence has empirical variance $0$. -/
example (a : ℝ) (s : ℕ) : Bootstrap.empiricalVar (fun _ ↦ a) s = 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [Bootstrap.empiricalVar]
  · have hs' : (s : ℝ) ≠ 0 := by positivity
    have hm : MathlibExt.Probability.Causality.sampleMean (fun _ ↦ a) (range s) = a := by
      rw [Bootstrap.sampleMean_range]
      simp
      field_simp
    simp [Bootstrap.empiricalVar, hm]

/-- The mean of the squares minus the square of the mean: $(0 + 4)/2 - 1 = 1$. -/
example : (∑ m ∈ range 2, zeroTwo m ^ 2) / ((2 : ℕ) : ℝ) - empMean zeroTwo 2 ^ 2 = 1 := by
  rw [← empiricalVar_eq_sub_sq, empiricalVar_zeroTwo]

/-- With $b = 1$, $c = 0$ and $\mathcal E = 2$, the bound of $0, 2$ is $1 + \sqrt 2$. -/
example (τ : ℕ) : ucbvBound 1 0 (fun _ _ ↦ 2) zeroTwo 2 τ = 1 + √2 := by
  rw [ucbvBound, empMean_zeroTwo, empiricalVar_zeroTwo]
  norm_num

/-- With $b = 1$, $c = 1$ and $\mathcal E = 2$, the term in $c$ adds $3 \cdot 1 \cdot 2 / 2 = 3$. -/
example (τ : ℕ) : ucbvBound 1 1 (fun _ _ ↦ 2) zeroTwo 2 τ = 1 + √2 + 3 := by
  rw [ucbvBound, empMean_zeroTwo, empiricalVar_zeroTwo]
  norm_num

/-- A negative exploration value $\mathcal E = -1$ makes the square-root term $0$. -/
example (τ : ℕ) : ucbvBound 1 0 (fun _ _ ↦ -1) zeroTwo 2 τ = 1 := by
  rw [ucbvBound, empMean_zeroTwo, empiricalVar_zeroTwo]
  norm_num [Real.sqrt_eq_zero']

/-! ## The index and the arm -/

theorem pullCount_default {k : ℕ} (i : Fin k) (h : History k 0) : pullCount i h = 0 := by
  simp [pullCount]

theorem nthReward_default {k : ℕ} (i : Fin k) (h : History k 0) (m : ℕ) : nthReward i h m = 0 := by
  simp [nthReward]

section Index

variable {k : ℕ}

/-- The index of an arm not yet played is $+\infty$. -/
example (b c : ℝ) (E : ℕ → ℕ → ℝ) (i : Fin k) :
    ucbvIndex b c E (default : History k 0) i = ⊤ := by
  rw [ucbvIndex_eq_top_iff]
  simp [pullCount]

/-- After the empty history every arm has index $+\infty$, and the least arm is played. -/
theorem ucbvArm_default [NeZero k] (b c : ℝ) (E : ℕ → ℕ → ℝ) :
    ucbvArm b c E (default : History k 0) = 0 :=
  nonpos_iff_eq_zero.1 (ucbvArm_le_of_ucbvIndex_le b c E (by simp [ucbvIndex, pullCount]))

end Index

/-- One round in which arm $1$ of two is played, with reward $3$. -/
def oneRound : History 2 1 := (Fin.snoc (default : History 2 0) (1, 3) : History 2 1)

theorem pullCount_oneRound_zero : pullCount 0 oneRound = 0 := by
  rw [oneRound, pullCount_snoc, pullCount_default]
  decide

theorem pullCount_oneRound_one : pullCount 1 oneRound = 1 := by
  rw [oneRound, pullCount_snoc, pullCount_default]
  decide

/-- After that round, the index of arm $1$ is a real number and that of arm $0$ is $+\infty$. -/
theorem ucbvIndex_oneRound_lt (b c : ℝ) (E : ℕ → ℕ → ℝ) :
    ucbvIndex b c E oneRound 1 < ucbvIndex b c E oneRound 0 := by
  rw [(ucbvIndex_eq_top_iff b c E oneRound 0).2 pullCount_oneRound_zero, lt_top_iff_ne_top,
    Ne, ucbvIndex_eq_top_iff, pullCount_oneRound_one]
  exact one_ne_zero

/-- So the arm not yet played, arm $0$, is played. -/
example (b c : ℝ) (E : ℕ → ℕ → ℝ) : ucbvArm b c E oneRound = 0 := by
  have h := ucbvIndex_le_ucbvArm b c E oneRound 0
  rw [(ucbvIndex_eq_top_iff b c E oneRound 0).2 pullCount_oneRound_zero, top_le_iff,
    ucbvIndex_eq_top_iff] at h
  by_contra hne
  have h1 : ucbvArm b c E oneRound = 1 := by omega
  rw [h1, pullCount_oneRound_one] at h
  exact one_ne_zero h

/-- Arm $0$ is played twice with rewards $0$ and $2$, then arm $1$ twice with rewards $1$ and $1$:
the two arms have mean $1$, and variances $1$ and $0$. -/
def fourRounds : History 2 4 :=
  (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : History 2 0) (0, 0) : History 2 1)
    (0, 2) : History 2 2) (1, 1) : History 2 3) (1, 1) : History 2 4)

theorem pullCount_fourRounds (i : Fin 2) : pullCount i fourRounds = 2 := by
  fin_cases i <;> simp only [fourRounds, pullCount_snoc, pullCount_default] <;> decide

theorem nthReward_fourRounds_zero : nthReward 0 fourRounds = zeroTwo := by
  funext m
  simp only [fourRounds, nthReward_snoc, pullCount_snoc, pullCount_default, nthReward_default,
    zeroTwo]
  rcases m with _ | _ | m <;> norm_num

theorem nthReward_fourRounds_one (m : ℕ) (hm : m < 2) : nthReward 1 fourRounds m = 1 := by
  simp only [fourRounds, nthReward_snoc, pullCount_snoc, pullCount_default, nthReward_default]
  interval_cases m <;> norm_num

/-- With $b = 1$, $c = 0$ and $\mathcal E = 2$, the index of arm $1$, $1$, is below that of arm
$0$, $1 + \sqrt 2$: the variance decides between arms of equal means. -/
theorem ucbvIndex_fourRounds_lt :
    ucbvIndex 1 0 (fun _ _ ↦ 2) fourRounds 1 < ucbvIndex 1 0 (fun _ _ ↦ 2) fourRounds 0 := by
  rw [ucbvIndex_of_pullCount_ne_zero _ _ _ (by rw [pullCount_fourRounds]; norm_num),
    ucbvIndex_of_pullCount_ne_zero _ _ _ (by rw [pullCount_fourRounds]; norm_num),
    pullCount_fourRounds, pullCount_fourRounds, nthReward_fourRounds_zero, EReal.coe_lt_coe_iff]
  have hm : empMean (nthReward 1 fourRounds) 2 = 1 := by
    norm_num [empMean, sum_range_succ, nthReward_fourRounds_one]
  have hv : Bootstrap.empiricalVar (nthReward 1 fourRounds) 2 = 0 := by
    norm_num [Bootstrap.empiricalVar, Bootstrap.sampleMean_range, sum_range_succ,
      nthReward_fourRounds_one]
  rw [ucbvBound, ucbvBound, hm, hv, empMean_zeroTwo, empiricalVar_zeroTwo]
  norm_num

/-- So every UCB-V policy with these constants plays arm $0$ after these four rounds. -/
example (π : Policy 2) (hπ : IsUCBV 1 0 (fun _ _ ↦ 2) π) :
    π.kernel 4 fourRounds = Measure.dirac 0 :=
  hπ.kernel_eq_dirac fun j hj ↦ by
    have : j = 1 := by omega
    subst this
    exact ucbvIndex_fourRounds_lt

/-- Arm $0$ with reward $0$, then arm $1$ with reward $r$. -/
def twoRounds (r : ℝ) : History 2 2 :=
  (Fin.snoc (Fin.snoc (default : History 2 0) (0, 0) : History 2 1) (1, r) : History 2 2)

theorem ucbvIndex_twoRounds (r : ℝ) (i : Fin 2) :
    ucbvIndex 0 0 (fun _ _ ↦ 0) (twoRounds r) i = ((if i = 0 then 0 else r : ℝ) : EReal) := by
  have hc : pullCount i (twoRounds r) = 1 := by
    fin_cases i <;> simp only [twoRounds, pullCount_snoc, pullCount_default] <;> decide
  rw [ucbvIndex_of_pullCount_ne_zero _ _ _ (by rw [hc]; norm_num), hc]
  fin_cases i <;>
    simp [ucbvBound, empMean, twoRounds, nthReward_snoc, pullCount_snoc, pullCount_default,
      nthReward_default]

/-- With no exploration the index is the mean: a tie between equal rewards goes to arm $0$. -/
example : ucbvArm 0 0 (fun _ _ ↦ 0) (twoRounds 0) = 0 :=
  nonpos_iff_eq_zero.1 (ucbvArm_le_of_ucbvIndex_le 0 0 _ (by
    rw [ucbvIndex_twoRounds, ucbvIndex_twoRounds]
    split_ifs <;> exact le_rfl))

/-- And the larger reward wins: arm $1$, with reward $1$, is played. -/
example : ucbvArm 0 0 (fun _ _ ↦ 0) (twoRounds 1) = 1 := by
  have h := ucbvIndex_le_ucbvArm 0 0 (fun _ _ ↦ 0) (twoRounds 1) 1
  by_contra hne
  have h0 : ucbvArm 0 0 (fun _ _ ↦ 0) (twoRounds 1) = 0 := by omega
  rw [h0, ucbvIndex_twoRounds, ucbvIndex_twoRounds, EReal.coe_le_coe_iff] at h
  norm_num at h

/-! ## The specification -/

/-- The least-arm policy is a UCB-V policy. -/
example (b c : ℝ) (E : ℕ → ℕ → ℝ) : IsUCBV b c E (ucbv (k := 3) b c E) := isUCBV_ucbv b c E

/-- With one arm every policy is a UCB-V policy. -/
example (b c : ℝ) (E : ℕ → ℕ → ℝ) (π : Policy 1) : IsUCBV b c E π :=
  fun _ _ ↦ Filter.Eventually.of_forall fun i j ↦ by rw [Subsingleton.elim j i]

/-- The policy for two arms that always plays arm $1$. -/
noncomputable def alwaysOne : Policy 2 where
  kernel _ := Kernel.deterministic (fun _ ↦ 1) measurable_const
  isMarkovKernel_kernel _ := Kernel.isMarkovKernel_deterministic measurable_const

/-- It is not a UCB-V policy: after one round on arm $1$, arm $0$ has the larger index. -/
example (b c : ℝ) (E : ℕ → ℕ → ℝ) : ¬ IsUCBV b c E alwaysOne := by
  rw [isUCBV_iff_of_kernel_eq_deterministic b c E (fun _ ↦ measurable_const) fun _ ↦ rfl]
  intro h
  exact (ucbvIndex_oneRound_lt b c E).not_ge (h 1 oneRound 0)

/-- Every UCB-V policy plays arm $0$, the arm not yet played, after one round on arm $1$. -/
example (b c : ℝ) (E : ℕ → ℕ → ℝ) (π : Policy 2) (hπ : IsUCBV b c E π) :
    π.kernel 1 oneRound = Measure.dirac 0 := by
  refine hπ.kernel_eq_dirac fun j hj ↦ ?_
  have : j = 1 := by omega
  subst this
  exact ucbvIndex_oneRound_lt b c E

/-- Almost surely it plays an arm not played in that round. -/
example (b c : ℝ) (E : ℕ → ℕ → ℝ) (π : Policy 2) (hπ : IsUCBV b c E π) :
    ∀ᵐ i ∂π.kernel 1 oneRound, pullCount i oneRound = 0 :=
  hπ.ae_pullCount_eq_zero pullCount_oneRound_zero

/-! ## Round robin on reward stacks -/

/-- The least-arm rule plays each of three arms once in the first three rounds. -/
example (b c : ℝ) (E : ℕ → ℕ → ℝ) (x : ℕ → Fin 3 → ℝ) (i : Fin 3) :
    pullCount i (detRun (fun _ h ↦ ucbvArm b c E h) x 3) = 1 :=
  pullCount_detRun_eq_one (fun _ h j ↦ ucbvIndex_le_ucbvArm b c E h j) x i

/-- And each arm is played at least once in every later history. -/
example (b c : ℝ) (E : ℕ → ℕ → ℝ) (x : ℕ → Fin 3 → ℝ) (n : ℕ) (i : Fin 3) :
    1 ≤ pullCount i (detRun (fun _ h ↦ ucbvArm b c E h) x (n + 3)) :=
  one_le_pullCount_detRun (fun _ h j ↦ ucbvIndex_le_ucbvArm b c E h j) x (by omega) i

/-- In the first two rounds each arm is played at most once. -/
example (b c : ℝ) (E : ℕ → ℕ → ℝ) (x : ℕ → Fin 3 → ℝ) (i : Fin 3) :
    pullCount i (detRun (fun _ h ↦ ucbvArm b c E h) x 2) ≤ 1 :=
  pullCount_detRun_le_one (fun _ h j ↦ ucbvIndex_le_ucbvArm b c E h j) x 2 (by omega) i

end CSLibExtTest.MachineLearning.UCBV
