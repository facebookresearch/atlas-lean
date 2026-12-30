/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.NoisedOccupancyBellman

/-!
# Tests for noised occupancy measures

* No noise ($\kappa(z) = \delta_z$): the masses of single states under the occupancy measure
  satisfy the recursion $M(x, z) = (1 - \gamma) P(x, z) + \gamma \sum_y P(x, y) M(y, z)$.
* One state: the noised occupancy measure is the noise law itself.
* The factor $\gamma^{1/p}$ for $\gamma = 1/4$ and $p = 2$: the two images are at distance $1/2$,
  while the two laws are at distance $1$.
-/

open MeasureTheory Matrix Finset MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
  Cslib.Algorithms.Lean.MarkovDecision.Simplex
  Cslib.Algorithms.Lean.MarkovDecision.Simplex.NoisedOccupancy

namespace CSLibExtTest.Algorithms.Lean.MDP.NoisedOccupancyBellman

variable {S : Type*} [Fintype S] [DecidableEq S]

-- The mass of a set under the Bellman operator.
private lemma bellman_mass {X : Type*} [MeasurableSpace X] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (κ m : S → ProbabilityMeasure X) (x : S) (E : Set X) :
    ((bellman hP hγ0 hγ1 κ m x : Measure X) E).toReal =
      (1 - γ) * ∑ y, P x y * ((κ y : Measure X) E).toReal +
        γ * ∑ y, P x y * ((m y : Measure X) E).toReal := by
  rw [bellman, toMeasure_mixture]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _),
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sum]
  congr 1
  · refine sum_congr rfl fun y _ => ?_
    rw [Real.coe_toNNReal _ (mul_nonneg (by linarith) (nonneg_of_mem_rowStochastic hP))]
    ring
  · refine sum_congr rfl fun y _ => ?_
    rw [Real.coe_toNNReal _ (mul_nonneg hγ0 (nonneg_of_mem_rowStochastic hP))]
    ring

/-- **No noise.** On a finite set of states where every set is measurable, with the noise
$\kappa(z) = \delta_z$, the mass $M(x, z)$ that the occupancy measure from $x$ gives to the state
$z$ satisfies $M(x, z) = (1 - \gamma) P(x, z) + \gamma \sum_y P(x, y) M(y, z)$. -/
theorem no_noise [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x z : S) :
    ((noisedOccupancy hP hγ0 hγ1 diracProba x : Measure S) {z}).toReal =
      (1 - γ) * P x z + γ * ∑ y, P x y *
        ((noisedOccupancy hP hγ0 hγ1 diracProba y : Measure S) {z}).toReal := by
  have hfix := congrFun (noisedOccupancy_bellman hP hγ0 hγ1 (diracProba (X := S))).1 x
  rw [← hfix, bellman_mass]
  congr 2
  have : ∀ y, ((diracProba y : Measure S) {z}).toReal = if y = z then 1 else 0 := fun y => by
    by_cases h : y = z
    · subst h
      simp [diracProba]
    · simp [diracProba, h]
  simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **One state.** With a single state, the noised occupancy measure is the noise law. -/
theorem one_state {X : Type*} [MeasurableSpace X] {P : Matrix Unit Unit ℝ}
    (hP : P ∈ rowStochastic ℝ Unit) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (κ : Unit → ProbabilityMeasure X) : noisedOccupancy hP hγ0 hγ1 κ () = κ () := by
  have hP1 : P () () = 1 := by simpa using sum_row_of_mem_rowStochastic hP ()
  have hfix : bellman hP hγ0 hγ1 κ (fun _ => κ ()) = fun _ => κ () := by
    funext x
    apply ProbabilityMeasure.toMeasure_injective
    ext E hE
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    rw [bellman_mass]
    simp only [Fintype.univ_unit, sum_singleton, hP1, one_mul]
    ring
  exact (congrFun ((noisedOccupancy_bellman hP hγ0 hγ1 κ).2.1 _ hfix) ()).symm

/-- **The factor $\gamma^{1/p}$ for $\gamma = 1/4$ and $p = 2$.** With one state, the noise
$\delta_0$ on the real line and the laws $\delta_0$ and $\delta_1$, which are at distance $1$,
their images under the Bellman operator are at distance $1/2$. -/
theorem quarter_two :
    wasserstein 2 (diracProba (0 : ℝ)) (diracProba 1) = 1 ∧
    wasserstein 2
      (bellman (one_mem _) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
        (fun _ : Unit => diracProba (0 : ℝ)) (fun _ => diracProba (0 : ℝ)) ())
      (bellman (one_mem _) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
        (fun _ : Unit => diracProba (0 : ℝ)) (fun _ => diracProba (1 : ℝ)) ()) =
        ENNReal.ofReal (1 / 2) := by
  obtain ⟨h1, h2⟩ := bellman_wasserstein_sharp (one_mem (rowStochastic ℝ Unit))
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (by norm_num : (0 : ℝ) < 2)
  refine ⟨h1, h2.trans ?_⟩
  rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
  congr 1
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.NoisedOccupancyBellman
