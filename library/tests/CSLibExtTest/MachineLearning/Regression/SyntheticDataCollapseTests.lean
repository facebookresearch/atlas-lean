/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.VerifiedRestart
import CSLibExt.MachineLearning.Regression.SyntheticDataCollapse
import MathlibExt.Analysis.Fourier.BooleanCube
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.NormNum

/-!
# Tests for refitting least squares on its own labels

* The orthonormal unit vectors $\delta_s$ of the space $\ell^2$ of square-summable sequences, and
  the two runs from $0$ given in closed form, $e_t = \sum_{s<t} \delta_s$ and
  $a_t = \sum_{s<t} \delta_s/(s+1)$: they satisfy the two recursions, $\|e_t\|^2 = t$,
  $\|a_t\|^2 = \sum_{k=1}^{t} 1/k^2$ and $\|a_t\|^2 < \pi^2/6$.
* One example and one feature, the design $X = 1$, the first model $0$ and the noises
  $\varepsilon_s = \pm 1$ given by independent fair coins, under the law of a stream of fair
  coins, so that $\sigma = 1$ and $d = 1$; the runs are given in closed form,
  $w_t = \sum_{s<t} \varepsilon_s$ and $a_t = \sum_{s<t} \varepsilon_s/(s+1)$, and their
  least-squares properties are proved: the mean squared errors are $t$ and
  $\sum_{k=1}^{t} 1/k^2 < \pi^2/6$.

Every hypothesis of the theorems is proved for these examples.
-/

namespace Cslib.MachineLearning.SyntheticDataCollapse

open Finset Real Matrix MeasureTheory ProbabilityTheory Cslib.MachineLearning.LeastSquares
open Cslib.Algorithms.Lean.Sampling Cslib.Algorithms.Lean

-- The closed form of the accumulating run satisfies its recursion.
private lemma acc_rec {V : Type*} [AddCommGroup V] [Module ℝ V] (δ : ℕ → V) (t : ℕ) :
    ∑ s ∈ range (t + 1), ((s : ℝ) + 1)⁻¹ • δ s = ((t : ℝ) + 1)⁻¹ •
      ∑ s ∈ range (t + 1), (∑ r ∈ range s, ((r : ℝ) + 1)⁻¹ • δ r + δ s) := by
  have hS : ∀ t : ℕ, ∑ s ∈ range t, (∑ r ∈ range s, ((r : ℝ) + 1)⁻¹ • δ r + δ s) =
      (t : ℝ) • ∑ s ∈ range t, ((s : ℝ) + 1)⁻¹ • δ s := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, ih, sum_range_succ, smul_add, smul_smul]
      push_cast
      rw [mul_inv_cancel₀ (by positivity : (t : ℝ) + 1 ≠ 0), one_smul, add_smul, one_smul]
      abel
  rw [hS, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ (by positivity : (t : ℝ) + 1 ≠ 0), one_smul]

/-! ### The orthonormal vectors of $\ell^2$ -/

-- The space of square-summable real sequences.
private abbrev L2 := lp (fun _ : ℕ => ℝ) 2

-- The unit vectors of $\ell^2$.
private noncomputable def unit (s : ℕ) : L2 := lp.single 2 s (1 : ℝ)

private lemma unit_orth (s r : ℕ) (h : s ≠ r) : inner ℝ (unit s) (unit r) = 0 := by
  rw [unit, lp.inner_single_left, unit, lp.single_apply, Pi.single_eq_of_ne h, inner_zero_right]

private lemma unit_norm (s : ℕ) : ‖unit s‖ ^ 2 = 1 := by
  rw [unit, lp.norm_single (by norm_num), norm_one, one_pow]

-- The two runs from `0` with the unit vectors as increments.
example (t : ℕ) : ‖∑ s ∈ range t, unit s‖ ^ 2 = t ∧
    ‖∑ s ∈ range t, ((s : ℝ) + 1)⁻¹ • unit s‖ ^ 2 = ∑ k ∈ range t, 1 / ((k : ℝ) + 1) ^ 2 ∧
    ‖∑ s ∈ range t, ((s : ℝ) + 1)⁻¹ • unit s‖ ^ 2 < π ^ 2 / 6 := by
  obtain ⟨-, -, h3, h4, h5⟩ := replace_and_accumulate (0 : L2) unit unit_orth unit_norm
    (fun t => ∑ s ∈ range t, unit s) (fun t => ∑ s ∈ range t, ((s : ℝ) + 1)⁻¹ • unit s)
    (by simp) (fun t => by simp [sum_range_succ]) (by simp) (fun t => acc_rec unit t) t
  simp only [sub_zero, mul_one, one_mul] at h3 h4 h5
  exact ⟨h3, h4, h5 one_pos⟩

/-! ### Least squares with one feature and fair coins as noises -/

-- Independent fair coins: the fair coin stream.
private noncomputable abbrev coins : Measure (ℕ → Bool) := RandomizedConversion.fairClock

private lemma coins_eq :
    coins = Measure.infinitePi fun _ : ℕ => (PMF.uniformFintype Bool).toMeasure :=
  DDGTree.coinStream_half

-- The noise of generation `s`: the sign of the coin `s`.
private def noise (s : ℕ) (ω : ℕ → Bool) : Fin 1 → ℝ := fun _ => BooleanCube.cubeVal (ω s)

private lemma cubeVal_meas (s : ℕ) : Measurable fun ω : ℕ → Bool => BooleanCube.cubeVal (ω s) :=
  (measurable_of_finite BooleanCube.cubeVal).comp (measurable_pi_apply s)

private lemma integral_sgn (s : ℕ) : ∫ ω, BooleanCube.cubeVal (ω s) ∂coins = 0 := by
  rw [coins_eq]
  calc ∫ ω, BooleanCube.cubeVal (ω s)
          ∂(Measure.infinitePi fun _ : ℕ => (PMF.uniformFintype Bool).toMeasure)
        = ∫ b, BooleanCube.cubeVal b ∂((Measure.infinitePi fun _ : ℕ =>
            (PMF.uniformFintype Bool).toMeasure).map fun ω => ω s) :=
        (integral_map (measurable_pi_apply s).aemeasurable
          (measurable_of_finite _).aestronglyMeasurable).symm
    _ = ∫ b, BooleanCube.cubeVal b ∂(PMF.uniformFintype Bool).toMeasure := by
        rw [Measure.infinitePi_map_eval]
    _ = 0 := by
        rw [PMF.integral_eq_sum]
        simp

private lemma noise_int (s r : ℕ) (k l : Fin 1) :
    Integrable (fun ω => noise s ω k * noise r ω l) coins := by
  refine Integrable.of_bound ((cubeVal_meas s).mul (cubeVal_meas r)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [noise, Real.norm_eq_abs]
  cases ω s <;> cases ω r <;> norm_num

private lemma noise_cov (s r : ℕ) (k l : Fin 1) :
    ∫ ω, noise s ω k * noise r ω l ∂coins = if s = r ∧ k = l then 1 ^ 2 else 0 := by
  have hkl : k = l := Subsingleton.elim k l
  simp only [noise, hkl, and_true]
  split_ifs with hsr
  · subst hsr
    simp
  · have hind : IndepFun (fun ω : ℕ → Bool => BooleanCube.cubeVal (ω s))
        (fun ω => BooleanCube.cubeVal (ω r)) coins := by
      rw [coins_eq]
      exact (iIndepFun_infinitePi (P := fun _ => (PMF.uniformFintype Bool).toMeasure)
        (X := fun _ => BooleanCube.cubeVal) fun _ => measurable_of_finite _).indepFun hsr
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind (cubeVal_meas s).aestronglyMeasurable
      (cubeVal_meas r).aestronglyMeasurable]
    simp [integral_sgn]

-- The design `1`.
private lemma det_one' : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1).det := by simp

-- The replacing run from `0`.
private noncomputable def wrun (t : ℕ) (ω : ℕ → Bool) : Fin 1 → ℝ := ∑ s ∈ range t, noise s ω

-- The accumulating run from `0`.
private noncomputable def arun (t : ℕ) (ω : ℕ → Bool) : Fin 1 → ℝ :=
  ∑ s ∈ range t, ((s : ℝ) + 1)⁻¹ • noise s ω

-- The mean squared errors with one feature and fair coins as noises.
example (t : ℕ) : ∫ ω, wrun t ω ⬝ᵥ wrun t ω ∂coins = t ∧
    ∫ ω, arun t ω ⬝ᵥ arun t ω ∂coins = ∑ k ∈ range t, 1 / ((k : ℝ) + 1) ^ 2 ∧
    ∫ ω, arun t ω ⬝ᵥ arun t ω ∂coins < π ^ 2 / 6 := by
  have hw : ∀ (t : ℕ) (ω : ℕ → Bool) (θ : Fin 1 → ℝ), rss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ wrun t ω + noise t ω)
      (wrun (t + 1) ω) ≤ rss 1 (1 *ᵥ wrun t ω + noise t ω) θ := fun t ω θ =>
    rss_le_of_normal (by simp [wrun, sum_range_succ]) θ
  have ha : ∀ (t : ℕ) (ω : ℕ → Bool) (θ : Fin 1 → ℝ), ∑ s ∈ range (t + 1),
      rss (1 : Matrix (Fin 1) (Fin 1) ℝ) ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ arun s ω + noise s ω)
      (arun (t + 1) ω) ≤
      ∑ s ∈ range (t + 1), rss 1 (1 *ᵥ arun s ω + noise s ω) θ := by
    intro t ω θ
    have h := average_fit_minimizes (1 : Matrix (Fin 1) (Fin 1) ℝ) det_one' t
      (fun s => (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ arun s ω + noise s ω) θ
    simp only [transpose_one, Matrix.mul_one, inv_one, one_mulVec] at h
    have e : arun (t + 1) ω = ((t : ℝ) + 1)⁻¹ • ∑ s ∈ range (t + 1), (arun s ω + noise s ω) :=
      acc_rec (fun s => noise s ω) t
    simpa only [one_mulVec, e] using h
  obtain ⟨-, h2, h3, h4⟩ := replace_and_accumulate_least_squares coins 1 det_one' 0 1 noise
    noise_int noise_cov wrun arun (fun ω => by simp [wrun]) hw (fun ω => by simp [arun]) ha t
  simp only [sub_zero, one_mulVec, one_pow, Fintype.card_fin, Nat.cast_one, mul_one,
    one_mul] at h2 h3 h4
  exact ⟨h2, h3, h4 one_ne_zero one_pos⟩

end Cslib.MachineLearning.SyntheticDataCollapse
