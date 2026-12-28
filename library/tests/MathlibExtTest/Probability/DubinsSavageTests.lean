/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.DubinsSavage

/-!
# Tests for the Dubins–Savage inequality

* The simple random walk, as any martingale from `0` whose steps are `±1`: its conditional
  variances are `1`, so the probability that `S n ≥ a n + b` for some `n` is at most
  `1 / (1 + a b)`.
* For `a ≥ 0` and `b > 0`, a process with one nonzero step, taking the values `c = a + b` and `-1 /
  c` with the probabilities `1 / (1 + c²)` and `c² / (1 + c²)`, which make it centred with variance
  `1`: the crossing probability is exactly `1 / (1 + (a + b)²)`, and the theorem bounds it by `1 /
  (1 + a b)`.
-/

open MeasureTheory Finset

namespace MathlibExtTest.Probability.DubinsSavage

/-! ### The simple random walk -/

/-- A martingale from `0` with steps `±1` crosses the line `a n + b` with probability at most
`1 / (1 + a b)`. -/
theorem simpleWalk {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ) (hS0 : ∀ ω, S 0 ω = 0)
    (hstep : ∀ n ω, |S (n + 1) ω - S n ω| = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    μ.real {ω | ∃ n : ℕ, a * n + b ≤ S n ω} ≤ 1 / (1 + a * b) := by
  have hbound : ∀ n ω, |S n ω| ≤ n := by
    intro n ω
    induction n with
    | zero => simp [hS0]
    | succ n ih =>
      calc |S (n + 1) ω| = |S n ω + (S (n + 1) ω - S n ω)| := by ring_nf
        _ ≤ |S n ω| + |S (n + 1) ω - S n ω| := abs_add_le _ _
        _ ≤ ((n + 1 : ℕ) : ℝ) := by rw [hstep]; push_cast; linarith
  have hL2 : ∀ n, MemLp (S n) 2 μ := fun n ↦
    MemLp.of_bound (hS.integrable n).aestronglyMeasurable n
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hbound n ω)
  have hvar : ∀ k, μ[fun ω' ↦ (S (k + 1) ω' - S k ω') ^ 2 | ℱ k] =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    intro k
    have e : (fun ω' ↦ (S (k + 1) ω' - S k ω') ^ 2) = fun _ ↦ (1 : ℝ) := by
      funext ω'
      rw [← sq_abs, hstep, one_pow]
    rw [e, condExp_const (ℱ.le k)]
  have h := (hS.supermartingale.dubins_savage_ineq hL2
    (ae_of_all _ fun ω ↦ by simp [hS0]) ha hb).2 1 hvar
  simpa only [mul_one] using h

/-! ### One step taking two values -/

/-- The law on `Bool` giving `true` the probability `p`. -/
noncomputable def coin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem isProbabilityMeasure_coin {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (coin p) :=
  ⟨by simp [coin, ← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)]⟩

theorem integral_coin {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ ω, f ω ∂(coin p) = p * f true + (1 - p) * f false := by
  rw [coin, integral_add_measure
    ((Integrable.of_finite (μ := Measure.dirac true)).smul_measure ENNReal.ofReal_ne_top)
    ((Integrable.of_finite (μ := Measure.dirac false)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.2 hp1), smul_eq_mul, smul_eq_mul]

/-- Nothing is known at time `0`, and everything from time `1` on. -/
def oneStep : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' i j hij := by
    dsimp only
    split_ifs with hi hj hj
    · exact le_rfl
    · exact bot_le
    · exfalso
      omega
    · exact le_rfl
  le' _ := le_top

theorem oneStep_zero : (oneStep 0 : MeasurableSpace Bool) = ⊥ := rfl

theorem oneStep_of_ne {n : ℕ} (hn : n ≠ 0) : (oneStep n : MeasurableSpace Bool) = ⊤ := by
  change (if n = 0 then ⊥ else ⊤) = _
  simp only [hn, ↓reduceIte]

/-- The step: `c` on `true` and `-1 / c` on `false`. -/
noncomputable def step (c : ℝ) (ω : Bool) : ℝ := if ω then c else -1 / c

/-- The process: `0` at time `0`, then the step. -/
noncomputable def proc (c : ℝ) (n : ℕ) (ω : Bool) : ℝ := if n = 0 then 0 else step c ω

section OneStep

variable {c : ℝ} (hc : 0 < c)

include hc

theorem p_mem : 0 ≤ 1 / (1 + c ^ 2) ∧ 1 / (1 + c ^ 2) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by nlinarith)⟩

theorem integral_step : ∫ ω, step c ω ∂(coin (1 / (1 + c ^ 2))) = 0 := by
  rw [integral_coin (p_mem hc).1 (p_mem hc).2]
  simp only [step, Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

theorem integral_step_sq : ∫ ω, step c ω ^ 2 ∂(coin (1 / (1 + c ^ 2))) = 1 := by
  rw [integral_coin (p_mem hc).1 (p_mem hc).2]
  simp only [step, Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

theorem proc_martingale : Martingale (proc c) oneStep (coin (1 / (1 + c ^ 2))) := by
  have := isProbabilityMeasure_coin (p_mem hc).1 (p_mem hc).2
  refine ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hn : n = 0
    · subst hn
      have e : proc c 0 = fun _ ↦ 0 := by funext ω; simp [proc]
      rw [e]
      exact stronglyMeasurable_const
    · rw [oneStep_of_ne hn]
      exact (measurable_from_top (f := proc c n)).stronglyMeasurable
  · by_cases hi : i = 0
    · subst hi
      rw [oneStep_zero, condExp_bot']
      refine ae_of_all _ fun ω ↦ ?_
      by_cases hj : j = 0
      · simp [proc, hj]
      · have e : ∀ x, proc c j x = step c x := fun x ↦ by simp [proc, hj]
        simp only [e, integral_step hc, smul_zero]
        simp [proc]
    · have hj : j ≠ 0 := by omega
      have e : proc c j = proc c i := by funext ω; simp [proc, hi, hj]
      rw [e, oneStep_of_ne hi]
      exact (condExp_of_stronglyMeasurable le_rfl
        (measurable_from_top (f := proc c i)).stronglyMeasurable Integrable.of_finite).eventuallyEq

/-- The sum of the conditional variances is `0` at time `0` and `1` afterwards. -/
theorem condVar_sum (n : ℕ) (hn : n ≠ 0) (ω : Bool) :
    ∑ k ∈ range n, ((coin (1 / (1 + c ^ 2)))[fun ω' ↦ (proc c (k + 1) ω' - proc c k ω') ^ 2 |
      oneStep k]) ω = 1 := by
  have := isProbabilityMeasure_coin (p_mem hc).1 (p_mem hc).2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [sum_range_succ']
  have hzero : ∀ k ∈ range m,
      ((coin (1 / (1 + c ^ 2)))[fun ω' ↦ (proc c (k + 1 + 1) ω' - proc c (k + 1) ω') ^ 2 |
        oneStep (k + 1)]) ω = 0 := by
    intro k _
    have e : (fun ω' ↦ (proc c (k + 1 + 1) ω' - proc c (k + 1) ω') ^ 2) = fun _ ↦ (0 : ℝ) := by
      funext ω'
      simp [proc]
    rw [e, condExp_const (oneStep.le _)]
  have e : (fun ω' ↦ (proc c (0 + 1) ω' - proc c 0 ω') ^ 2) = fun ω' ↦ step c ω' ^ 2 := by
    funext ω'
    simp [proc]
  have h0 : ((coin (1 / (1 + c ^ 2)))[fun ω' ↦ (proc c (0 + 1) ω' - proc c 0 ω') ^ 2 |
      oneStep 0]) ω = 1 := by
    rw [e, oneStep_zero, condExp_bot']
    simp only [integral_step_sq hc, probReal_univ, inv_one, one_smul]
  rw [sum_congr rfl hzero, sum_const_zero, zero_add, h0]

/-- The crossing event is `{true}`, of probability `1 / (1 + c²)`, when `c = a + b` with `b > 0`.
-/
theorem crossing_prob {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : c = a + b) :
    (coin (1 / (1 + c ^ 2))).real {ω | ∃ n, a * (∑ k ∈ range n,
      ((coin (1 / (1 + c ^ 2)))[fun ω' ↦ (proc c (k + 1) ω' - proc c k ω') ^ 2 | oneStep k]) ω)
        + b ≤ proc c n ω} = 1 / (1 + c ^ 2) := by
  have hset : {ω | ∃ n, a * (∑ k ∈ range n,
      ((coin (1 / (1 + c ^ 2)))[fun ω' ↦ (proc c (k + 1) ω' - proc c k ω') ^ 2 | oneStep k]) ω)
        + b ≤ proc c n ω} = {true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn⟩
      by_cases h0 : n = 0
      · subst h0
        simp [proc] at hn
        linarith
      · rw [condVar_sum hc n h0, mul_one] at hn
        cases ω
        · simp only [proc, h0, ↓reduceIte, step, Bool.false_eq_true] at hn
          have : 0 < 1 / c := by positivity
          linarith [show -1 / c = -(1 / c) by ring]
        · rfl
    · rintro rfl
      exact ⟨1, by rw [condVar_sum hc 1 one_ne_zero]; simp [proc, step, hab]⟩
  rw [hset, coin, measureReal_def]
  simp
  positivity

/-- The theorem applies, and bounds the crossing probability `1 / (1 + (a + b)²)` by
`1 / (1 + a b)`. -/
theorem crossing_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : c = a + b) :
    1 / (1 + c ^ 2) ≤ 1 / (1 + a * b) := by
  have := isProbabilityMeasure_coin (p_mem hc).1 (p_mem hc).2
  have hL2 : ∀ n, MemLp (proc c n) 2 (coin (1 / (1 + c ^ 2))) := fun n ↦
    MemLp.of_bound (measurable_from_top (f := proc c n)).aestronglyMeasurable (|c| + |-1 / c|)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        unfold proc step
        split_ifs
        · rw [abs_zero]
          positivity
        · linarith [abs_nonneg (-1 / c)]
        · linarith [abs_nonneg c])
  have h := (Supermartingale.dubins_savage_ineq (proc_martingale hc).supermartingale hL2
    (ae_of_all _ fun ω ↦ by simp [proc]) ha hb.le).1
  rwa [crossing_prob hc ha hb hab] at h

end OneStep

end MathlibExtTest.Probability.DubinsSavage
