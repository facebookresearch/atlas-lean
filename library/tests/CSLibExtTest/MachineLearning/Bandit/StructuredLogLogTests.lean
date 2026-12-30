/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.StructuredLogLogPolicy
public import CSLibExt.MachineLearning.Bandit.StructuredLogLogRegret
public import CSLibExt.MachineLearning.UCB.Basic

/-!
# Tests for the structured bandit whose least regret grows like `log log n`

* Both policies exist.
* The policy with forced plays of arm `1` is in the class of the lower bound with `C = 1`, so at
  every horizon `nᵢ = 2 ^ 2 ^ i` its regret under the reference parameter lies between
  `log log nᵢ / 4 - 2 log (4 √e)` and `8 log log nᵢ + 8`.
* The policy that plays arm `1` only on a large sum of the rewards of arm `0` is in no class
  `Eᵢ[T₀(nᵢ)] ≤ C √nᵢ`.
* The first theorem with no plays of arm `0` under the shifted parameter.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace CSLibExtTest.MachineLearning.Bandit.StructuredLogLog

open Cslib.MachineLearning Cslib.MachineLearning.Bandit

/-- The policy with forced plays of arm `1` exists. -/
example : ∃ π : Policy 2, ∀ t (h : History 2 t), π.kernel t h = Measure.dirac
    (if (pullCount 1 h : ℝ) < 4 * Real.log (t + 1) /
        √(2 ^ (max 1 (Nat.findGreatest (fun j => 2 ^ 2 ^ j < t + 1) (t + 1))) /
          ((max 1 (Nat.findGreatest (fun j => 2 ^ 2 ^ j < t + 1) (t + 1)) : ℕ) : ℝ)) ^ 2 then 1
      else if 0 ≤ ∑ s, (if (h s).1 = 1 then (h s).2 else 0) then 1
      else if 1 ≤ pullCount 0 h ∧ √(6 * pullCount 0 h * Real.log (t + 1)) ≤
        ∑ s, (if (h s).1 = 0 then (h s).2 else 0) then 1
      else 0) := by
  have hm : ∀ t, Measurable fun h : History 2 t =>
      if (pullCount 1 h : ℝ) < 4 * Real.log (t + 1) /
        √(2 ^ (max 1 (Nat.findGreatest (fun j => 2 ^ 2 ^ j < t + 1) (t + 1))) /
          ((max 1 (Nat.findGreatest (fun j => 2 ^ 2 ^ j < t + 1) (t + 1)) : ℕ) : ℝ)) ^ 2 then
        (1 : Fin 2)
      else if 0 ≤ UCB.rewardSum 1 h then 1
      else if 1 ≤ pullCount 0 h ∧ √(6 * pullCount 0 h * Real.log (t + 1)) ≤ UCB.rewardSum 0 h
        then 1
      else 0 := fun t =>
    Measurable.ite (measurableSet_lt ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_pullCount 1)) measurable_const) measurable_const
      (Measurable.ite (measurableSet_le measurable_const (UCB.measurable_rewardSum 1))
        measurable_const (Measurable.ite
          ((measurableSet_le measurable_const (measurable_pullCount 0)).inter
            (measurableSet_le ((measurable_of_countable
              (fun k : ℕ => √(6 * (k : ℝ) * Real.log (t + 1)))).comp (measurable_pullCount 0))
              (UCB.measurable_rewardSum 0))) measurable_const measurable_const))
  exact ⟨⟨fun t => Kernel.deterministic _ (hm t),
    fun t => Kernel.isMarkovKernel_deterministic (hm t)⟩,
    fun t h => Kernel.deterministic_apply (hm t) h⟩

/-- The policy that plays arm `1` only on a large sum of the rewards of arm `0` exists. -/
example : ∃ π : Policy 2, ∀ t (h : History 2 t), π.kernel t h = Measure.dirac
    (if 1 ≤ pullCount 0 h ∧ √(6 * pullCount 0 h * Real.log (t + 1)) ≤
        ∑ s, (if (h s).1 = 0 then (h s).2 else 0) then 1
      else 0) := by
  have hm : ∀ t, Measurable fun h : History 2 t =>
      if 1 ≤ pullCount 0 h ∧ √(6 * pullCount 0 h * Real.log (t + 1)) ≤ UCB.rewardSum 0 h
        then (1 : Fin 2)
      else 0 := fun t =>
    Measurable.ite ((measurableSet_le measurable_const (measurable_pullCount 0)).inter
      (measurableSet_le ((measurable_of_countable
        (fun k : ℕ => √(6 * (k : ℝ) * Real.log (t + 1)))).comp (measurable_pullCount 0))
        (UCB.measurable_rewardSum 0))) measurable_const measurable_const
  exact ⟨⟨fun t => Kernel.deterministic _ (hm t),
    fun t => Kernel.isMarkovKernel_deterministic (hm t)⟩,
    fun t h => Kernel.deterministic_apply (hm t) h⟩

/-- The policy with forced plays of arm `1` is in the class of the lower bound with `C = 1`: at
every horizon `nᵢ`, its regret under the reference parameter is between
`log log nᵢ / 4 - 2 log (4 √e)` and `8 log log nᵢ + 8`. -/
example (π : Policy 2) (ν₀ : StochasticBandit 2) (ν : ℕ → StochasticBandit 2)
    (h₀ : ν₀.law 0 = gaussianReal 0 1 ∧ ν₀.law 1 = gaussianReal (-1) 1)
    (hν : ∀ i, 1 ≤ i → (ν i).law 0 = gaussianReal (1 / √((2 ^ 2 ^ i : ℕ) : ℝ)) 1 ∧
      (ν i).law 1 = gaussianReal √(2 ^ i / i) 1)
    (hπ : ∀ t (h : History 2 t), π.kernel t h = Measure.dirac
      (if (pullCount 1 h : ℝ) < 4 * Real.log (t + 1) /
          √(2 ^ (max 1 (Nat.findGreatest (fun j => 2 ^ 2 ^ j < t + 1) (t + 1))) /
            ((max 1 (Nat.findGreatest (fun j => 2 ^ 2 ^ j < t + 1) (t + 1)) : ℕ) : ℝ)) ^ 2 then 1
        else if 0 ≤ ∑ s, (if (h s).1 = 1 then (h s).2 else 0) then 1
        else if 1 ≤ pullCount 0 h ∧ √(6 * pullCount 0 h * Real.log (t + 1)) ≤
          ∑ s, (if (h s).1 = 0 then (h s).2 else 0) then 1
        else 0))
    {i : ℕ} (hi : 1 ≤ i) :
    Real.log (Real.log (2 ^ 2 ^ i : ℕ)) / 4 - 2 * Real.log (4 * Real.exp (1 / 2)) ≤
        regret ν₀ π (2 ^ 2 ^ i) ∧
      regret ν₀ π (2 ^ 2 ^ i) ≤ 8 * Real.log (Real.log (2 ^ 2 ^ i : ℕ)) + 8 := by
  obtain ⟨hU1, hU2, -⟩ := structuredLogLog_regret_le π ν₀ ν h₀ hν hπ
  have hN : 4 ≤ 2 ^ 2 ^ i := by
    change 2 ^ 2 ≤ 2 ^ 2 ^ i
    exact Nat.pow_le_pow_right (by norm_num)
      (by have := Nat.one_lt_two_pow_iff.2 (show i ≠ 0 by omega); omega)
  have hE := hU2 i hi (2 ^ 2 ^ i) (Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hsq : (2 : ℝ) ≤ √((2 ^ 2 ^ i : ℕ) : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hN)
  have hL := (structuredLogLog_regret_ge ν₀ (ν i) π hi 1 h₀ (hν i hi) (by linarith)).2
  rw [show 2 * Real.exp (1 / 2) * (1 + 1) = 4 * Real.exp (1 / 2) by ring] at hL
  exact ⟨hL, hU1 _ (by omega)⟩

/-- The policy that plays arm `1` only on a large sum of the rewards of arm `0` is in no class
`Eᵢ[T₀(nᵢ)] ≤ C √nᵢ`: for every `C` some `i ≥ 1` has `Eᵢ[T₀(nᵢ)] > C √nᵢ`. -/
example (π : Policy 2) (ν₀ : StochasticBandit 2) (ν : ℕ → StochasticBandit 2)
    (h₀ : ν₀.law 0 = gaussianReal 0 1 ∧ ν₀.law 1 = gaussianReal (-1) 1)
    (hν : ∀ i, 1 ≤ i → (ν i).law 0 = gaussianReal (1 / √((2 ^ 2 ^ i : ℕ) : ℝ)) 1 ∧
      (ν i).law 1 = gaussianReal √(2 ^ i / i) 1)
    (hπ : ∀ t (h : History 2 t), π.kernel t h = Measure.dirac
      (if 1 ≤ pullCount 0 h ∧ √(6 * pullCount 0 h * Real.log (t + 1)) ≤
          ∑ s, (if (h s).1 = 0 then (h s).2 else 0) then 1
        else 0)) (C : ℝ) :
    ∃ i, 1 ≤ i ∧ C * √((2 ^ 2 ^ i : ℕ) : ℝ) <
      ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (ν i) π (2 ^ 2 ^ i) := by
  obtain ⟨hC1, -⟩ := structuredLogLog_consistent_regret_le π ν₀ ν h₀ hν hπ
  by_contra hcon
  push Not at hcon
  set K := 2 * Real.log (2 * Real.exp (1 / 2) * (1 + C))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨i₀, hi₀⟩ := pow_unbounded_of_one_lt (Real.exp (4 * (K + 1)) / Real.log 2)
    (by norm_num : (1 : ℝ) < 2)
  have hi : 1 ≤ max 1 i₀ := le_max_left _ _
  have h := (structuredLogLog_regret_ge ν₀ (ν (max 1 i₀)) π hi C h₀ (hν _ hi)
    (hcon _ hi)).2
  have hR := hC1 (2 ^ 2 ^ max 1 i₀)
  have hlogN : Real.log ((2 ^ 2 ^ max 1 i₀ : ℕ) : ℝ) = 2 ^ max 1 i₀ * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hbig : 4 * (K + 1) < Real.log (Real.log ((2 ^ 2 ^ max 1 i₀ : ℕ) : ℝ)) := by
    rw [hlogN, Real.lt_log_iff_exp_lt (by positivity)]
    have h2i : (2 : ℝ) ^ i₀ ≤ 2 ^ max 1 i₀ := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    rw [div_lt_iff₀ hl2] at hi₀
    nlinarith
  linarith

/-- With no play of arm `0` under the shifted parameter in the first `n` rounds, the regret
`R₀(n)` under the reference parameter satisfies
`R₀(n) ≥ (n / 2) exp (-n ε² / 2 - (1 + b)² R₀(n) / 2)`. -/
example (ν₀ ν : StochasticBandit 2) (π : Policy 2) (ε b : ℝ)
    (h₀ : ν₀.law 0 = gaussianReal 0 1 ∧ ν₀.law 1 = gaussianReal (-1) 1)
    (hν : ν.law 0 = gaussianReal ε 1 ∧ ν.law 1 = gaussianReal b 1) (n : ℕ)
    (hE : ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw ν π n = 0) :
    n / 2 * Real.exp (-(n * ε ^ 2 / 2) - (1 + b) ^ 2 * regret ν₀ π n / 2) ≤ regret ν₀ π n := by
  have h := structuredLogLog_tradeoff ν₀ ν π ε b h₀ hν n
  rwa [hE, add_zero] at h

end CSLibExtTest.MachineLearning.Bandit.StructuredLogLog
