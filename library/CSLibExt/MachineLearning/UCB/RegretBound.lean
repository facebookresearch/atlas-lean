/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB.Basic
public import CSLibExt.MachineLearning.Bandit.RegretDecomposition
public import Mathlib.Probability.Moments.SubGaussian

/-!
# The regret bound for UCB

This module proves Theorems 7.1 and 7.2 of T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*:
on a stochastic `k`-armed bandit whose rewards are `1`-subgaussian, UCB(δ) with `δ = 1/n²` has
regret `R_n ≤ 3 ∑_i Δ_i + ∑_{i : Δ_i > 0} 16 log n / Δ_i` for every horizon `n`
(`regret_ucb_le`), and `R_n ≤ 8 √(n k log n) + 3 ∑_i Δ_i` (`regret_ucb_le_sqrt`). Both
follow from the pull-count bound `𝔼[T_i(n)] ≤ 3 + 16 log n / Δ_i²` for each arm `i` with `Δ_i > 0`
(`integral_pullCount_ucb_le`).

## Proof outline

Following the source, with `c = 1/2`:

* By the regret decomposition, `R_n = ∑_i Δ_i 𝔼[T_i(n)]`, so it is enough to show
  `𝔼[T_i(n)] ≤ 16 log n / Δ_i² + 3` for each arm `i` with `Δ_i > 0`.
* UCB(δ) is a deterministic policy, so under the canonical law `T_i(n)` has the law of its count
  on the run of UCB(δ) on reward stacks (`Bandit.integral_canonicalLaw_eq_integral_detRun`). On
  the stacks, the index of an arm after `s` plays is the mean of the first `s` entries of its stack
  plus `√(2 log (1/δ) / s)`.
* Let `a` be an optimal arm and `u = max 1 ⌈16 log n / Δ_i²⌉`. If the index of `a` stays above
  `μ_a` for every count `s ∈ [1, n]`, and the index of `i` after `u` plays is below `μ_a`, then
  arm `i` is played at most `u` times. Otherwise it is played at most `n` times.
* By the sub-Gaussian tail bound for sums of independent variables, the first event fails for a
  given `s` with probability at most `δ = 1/n²`, and the second with probability at most
  `exp (-u Δ_i² / 8) ≤ 1/n²`. So `𝔼[T_i(n)] ≤ u + n (n · n⁻² + n⁻²) ≤ u + 2`.
* For the gap-free bound, the arms of gap less than `D = 4 √(n k log n) / n` contribute at
  most `D n` in all, as the expected pull counts sum to `n`, and each other arm at most
  `3 Δ_i + 16 log n / D`.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open scoped NNReal

namespace Cslib.MachineLearning.UCB

variable {k : ℕ}

/-! ### The path of a run -/

/- The run of UCB(δ) on the stacks `x`. -/
noncomputable def ucbRun [NeZero k] (δ : ℝ) (x : ℕ → Fin k → ℝ) (n : ℕ) : History k n :=
  detRun (fun _ h ↦ ucbArm δ h) x n

theorem ucbRun_succ [NeZero k] (δ : ℝ) (x : ℕ → Fin k → ℝ) (t : ℕ) :
    ucbRun δ x (t + 1) = Fin.snoc (ucbRun δ x t) (ucbArm δ (ucbRun δ x t),
      x (pullCount (ucbArm δ (ucbRun δ x t)) (ucbRun δ x t)) (ucbArm δ (ucbRun δ x t))) :=
  rfl

theorem ucbIndex_ucbRun [NeZero k] (δ : ℝ) (x : ℕ → Fin k → ℝ) (t : ℕ) (j : Fin k) :
    ucbIndex δ (ucbRun δ x t) j =
      if pullCount j (ucbRun δ x t) = 0 then ⊤
      else ((empMean (fun m ↦ x m j) (pullCount j (ucbRun δ x t)) +
        bonus δ (pullCount j (ucbRun δ x t)) : ℝ) : EReal) :=
  ucbIndex_detRun δ _ x t j

/- On the stacks `x`, for `u ≥ 1`: if the index of the arm `a` after `s` plays (the mean of the
first `s` entries of its stack plus `bonus δ s`) is above `μa` for every count `s ∈ [1, n]`, and the
index of the arm `i` after `u` plays is below `μa`, then in its first `t ≤ n` rounds the run of
UCB(δ) plays arm `i` at most `u` times. -/
theorem pullCount_ucbRun_le [NeZero k] (δ : ℝ) (x : ℕ → Fin k → ℝ) {a i : Fin k} {μa : ℝ}
    {u n : ℕ} (hu : 1 ≤ u)
    (h1 : ∀ s ∈ Icc 1 n, μa < empMean (fun m ↦ x m a) s + bonus δ s)
    (h2 : empMean (fun m ↦ x m i) u + bonus δ u < μa) :
    ∀ t ≤ n, pullCount i (ucbRun δ x t) ≤ u
  | 0, _ => by simp [pullCount]
  | t + 1, ht => by
    have ih := pullCount_ucbRun_le δ x hu h1 h2 t (by omega)
    rw [ucbRun_succ, pullCount_snoc]
    by_cases hlt : pullCount i (ucbRun δ x t) < u
    · split_ifs <;> omega
    have heq : pullCount i (ucbRun δ x t) = u := by omega
    by_cases hA : ucbArm δ (ucbRun δ x t) = i
    swap
    · simp only [hA, ↓reduceIte]
      omega
    exfalso
    have hii : ucbIndex δ (ucbRun δ x t) i =
        ((empMean (fun m ↦ x m i) u + bonus δ u : ℝ) : EReal) := by
      rw [ucbIndex_ucbRun, heq]
      simp only [Nat.one_le_iff_ne_zero.1 hu, ↓reduceIte]
    have hidx := ucbIndex_le_ucbArm δ (ucbRun δ x t) a
    rw [hA, hii, ucbIndex_ucbRun] at hidx
    have hi : (((empMean (fun m ↦ x m i) u + bonus δ u : ℝ)) : EReal) < (μa : EReal) :=
      EReal.coe_lt_coe_iff.2 h2
    split_ifs at hidx with ha0
    · exact absurd hidx (not_le.2 (hi.trans (EReal.coe_lt_top _)))
    · have hs : pullCount a (ucbRun δ x t) ∈ Icc 1 n :=
        mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 ha0, (pullCount_le a _).trans (by omega)⟩
      exact absurd hidx (not_le.2 (hi.trans (EReal.coe_lt_coe_iff.2 (h1 _ hs))))

/- The pathwise bound, for `u ≥ 1` and every stacks `x`, arms `a`, `i` and real `μa`: in its first
`n` rounds the run of UCB(δ) plays arm `i` at most `u` times, plus `n` times the number of the
failures of the two conditions of `pullCount_ucbRun_le`. -/
theorem pullCount_ucbRun_le_add [NeZero k] (δ : ℝ) (x : ℕ → Fin k → ℝ) (a i : Fin k) (μa : ℝ)
    {u : ℕ} (hu : 1 ≤ u) (n : ℕ) :
    (pullCount i (ucbRun δ x n) : ℝ) ≤ u + n * ((∑ s ∈ Icc 1 n,
      if empMean (fun m ↦ x m a) s + bonus δ s ≤ μa then 1 else 0) +
      if μa ≤ empMean (fun m ↦ x m i) u + bonus δ u then 1 else 0) := by
  by_cases hgood : (∀ s ∈ Icc 1 n, μa < empMean (fun m ↦ x m a) s + bonus δ s) ∧
      empMean (fun m ↦ x m i) u + bonus δ u < μa
  · have h := pullCount_ucbRun_le δ x hu hgood.1 hgood.2 n le_rfl
    have hnn : (0 : ℝ) ≤ n * ((∑ s ∈ Icc 1 n,
        if empMean (fun m ↦ x m a) s + bonus δ s ≤ μa then 1 else 0) +
        if μa ≤ empMean (fun m ↦ x m i) u + bonus δ u then 1 else 0) := by
      refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg (sum_nonneg fun _ _ ↦ ?_) ?_) <;>
        split_ifs <;> norm_num
    have : (pullCount i (ucbRun δ x n) : ℝ) ≤ u := by exact_mod_cast h
    linarith
  · have hone : (1 : ℝ) ≤ (∑ s ∈ Icc 1 n,
        if empMean (fun m ↦ x m a) s + bonus δ s ≤ μa then 1 else 0) +
        if μa ≤ empMean (fun m ↦ x m i) u + bonus δ u then 1 else 0 := by
      rw [not_and_or] at hgood
      rcases hgood with h | h
      · push Not at h
        obtain ⟨s, hs, hle⟩ := h
        have h0 : (0 : ℝ) ≤ if μa ≤ empMean (fun m ↦ x m i) u + bonus δ u then 1 else 0 := by
          split_ifs <;> norm_num
        have : (1 : ℝ) ≤ ∑ s ∈ Icc 1 n,
            if empMean (fun m ↦ x m a) s + bonus δ s ≤ μa then (1 : ℝ) else 0 := by
          refine le_trans ?_ (single_le_sum (f := fun s ↦
            if empMean (fun m ↦ x m a) s + bonus δ s ≤ μa then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num) hs)
          simp [hle]
        linarith
      · rw [not_lt] at h
        have h0 : (0 : ℝ) ≤ ∑ s ∈ Icc 1 n,
            if empMean (fun m ↦ x m a) s + bonus δ s ≤ μa then (1 : ℝ) else 0 :=
          sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        simp only [h, ↓reduceIte]
        linarith
    have hn : (pullCount i (ucbRun δ x n) : ℝ) ≤ n := by exact_mod_cast pullCount_le i _
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    nlinarith

/-! ### Concentration on the stacks -/

/- The law of the stacks: the product of the reward laws over all positions and arms. -/
noncomputable abbrev stackLaw (ν : StochasticBandit k) : Measure (ℕ → Fin k → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law

variable (ν : StochasticBandit k)

/- Under the law of the stacks, the entries `x m j - μ`, `m ∈ ℕ`, of the stack of an arm `j`,
centred at any real `μ`, are independent. -/
theorem iIndepFun_entry_sub (j : Fin k) (μ : ℝ) :
    iIndepFun (fun (m : ℕ) (x : ℕ → Fin k → ℝ) ↦ x m j - μ) (stackLaw ν) :=
  ((iIndepFun_stack ν).precomp (g := fun m : ℕ ↦ (m, j)) fun _ _ h ↦ (Prod.mk.inj h).1).comp
    (fun _ r ↦ r - μ) fun _ ↦ measurable_id.sub_const _

/- Under the law of the stacks, the entries `μ - x m j`, `m ∈ ℕ`, of the stack of an arm `j` are
independent, for any real `μ`. -/
theorem iIndepFun_sub_entry (j : Fin k) (μ : ℝ) :
    iIndepFun (fun (m : ℕ) (x : ℕ → Fin k → ℝ) ↦ μ - x m j) (stackLaw ν) :=
  ((iIndepFun_stack ν).precomp (g := fun m : ℕ ↦ (m, j)) fun _ _ h ↦ (Prod.mk.inj h).1).comp
    (fun _ r ↦ μ - r) fun _ ↦ measurable_const.sub measurable_id

variable {ν}

/- If the centred reward of every arm has a sub-Gaussian moment-generating function with
parameter `c` under its law, then so has every centred entry `x m j - μ_j` under the law of the
stacks. -/
theorem hasSubgaussianMGF_entry_sub {c : ℝ≥0}
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) c (ν.law i)) (m : ℕ) (j : Fin k) :
    HasSubgaussianMGF (fun x : ℕ → Fin k → ℝ ↦ x m j - ν.mean j) c (stackLaw ν) := by
  have h := hν j
  rw [← map_stack_apply ν m j] at h
  have hm : Measurable fun x : ℕ → Fin k → ℝ ↦ x m j :=
    (measurable_pi_apply j).comp (measurable_pi_apply m)
  exact HasSubgaussianMGF.of_map hm.aemeasurable h

/- If the centred reward of every arm has a sub-Gaussian moment-generating function with
parameter `c` under its law, then so has every entry `μ_j - x m j` under the law of the
stacks. -/
theorem hasSubgaussianMGF_sub_entry {c : ℝ≥0}
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) c (ν.law i)) (m : ℕ) (j : Fin k) :
    HasSubgaussianMGF (fun x : ℕ → Fin k → ℝ ↦ ν.mean j - x m j) c (stackLaw ν) :=
  (hasSubgaussianMGF_entry_sub hν m j).neg.congr (ae_of_all _ fun x ↦ by simp)

theorem sum_range_sub (r : ℕ → ℝ) (μ : ℝ) (s : ℕ) :
    ∑ m ∈ range s, (r m - μ) = (∑ m ∈ range s, r m) - s * μ := by
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]

/- For `s ≥ 1`, the mean of the first `s` entries of arm `j`'s stack is at least `μ + c` exactly
when the sum of the first `s` entries centred at `μ` is at least `s c`. -/
theorem setOf_le_empMean_eq (j : Fin k) (μ c : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    {x : ℕ → Fin k → ℝ | μ + c ≤ empMean (fun m ↦ x m j) s} =
      {x | s * c ≤ ∑ m ∈ range s, (x m j - μ)} := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  ext x
  simp only [Set.mem_ofPred_eq, empMean, sum_range_sub, le_div_iff₀ hs']
  constructor <;> intro h <;> linarith

/- For `s ≥ 1`, the mean of the first `s` entries of arm `j`'s stack is at most `μ - c` exactly
when the sum of `μ` minus the first `s` entries is at least `s c`. -/
theorem setOf_empMean_le_eq (j : Fin k) (μ c : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    {x : ℕ → Fin k → ℝ | empMean (fun m ↦ x m j) s ≤ μ - c} =
      {x | s * c ≤ ∑ m ∈ range s, (μ - x m j)} := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  ext x
  simp only [Set.mem_ofPred_eq, empMean, div_le_iff₀ hs']
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  constructor <;> intro h <;> linarith

/- For `s ≥ 1`, the exponent of the sub-Gaussian tail bound for a sum of `s` variables with
parameter `1`, at the level `s c`, is `-(s c²) / 2`. -/
theorem tail_exponent_eq {s : ℕ} (hs : 1 ≤ s) (c : ℝ) :
    -((s : ℝ) * c) ^ 2 / (2 * s * ((1 : ℝ≥0) : ℝ)) = -(s * c ^ 2) / 2 := by
  have hs' : (s : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-! ### The pull-count bound -/

theorem log_one_div_one_div_sq (n : ℕ) : log (1 / (1 / (n : ℝ) ^ 2)) = 2 * log n := by
  rw [one_div_one_div, Real.log_pow]
  push_cast
  ring

theorem measurable_empMean_entry (j : Fin k) (s : ℕ) :
    Measurable fun x : ℕ → Fin k → ℝ ↦ empMean (fun m ↦ x m j) s :=
  (Finset.measurable_sum _ fun m _ ↦
    (measurable_pi_apply j).comp (measurable_pi_apply m)).div_const _

/-- **Pull-count bound for UCB(δ).** Let `ν = (P_1, …, P_k)` be a stochastic `k`-armed bandit
(`StochasticBandit`), `k ≥ 1`, whose reward laws are `1`-subgaussian: for every arm `i`, the
centred reward `x ↦ x - μ_i`, where `μ_i` is the mean (`StochasticBandit.mean`) of arm `i`, has a
sub-Gaussian moment-generating function (`HasSubgaussianMGF`) with parameter `1` under `P_i`. Let
`μ*` be the largest mean (`StochasticBandit.maxMean`) and `Δ_i = μ* - μ_i` the suboptimality gap of
arm `i`. For every horizon `n ≥ 0` and every arm `i` with `Δ_i > 0`, the pull count (`pullCount`)
`T_i(n)` of arm `i` over the first `n` rounds of the policy UCB(δ) (`ucb`) with `δ = 1/n²`, where
`1/0 = 0`, satisfies `𝔼_{ν,π}[T_i(n)] ≤ 3 + 16 log n / Δ_i²`, where `log` is the real logarithm and
the expectation is taken under the canonical bandit model `ℙ_{ν,π}` (`canonicalLaw`) of `ν` and
this policy `π`.

For `n = 0`, `δ = 0`, the pull count over no round is `0` and `log 0 = 0`. The source takes
`n ≥ 1`, a special case. In Lean, the bound is written `16 log n / Δ_i² + 3`, `log` is `Real.log`,
and the arms are `Fin k`, the source's arm `i` being `i - 1`.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, the proof of Theorem 7.1 (its last
display), with Corollary 5.5. -/
theorem integral_pullCount_ucb_le [NeZero k]
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) 1 (ν.law i)) {i : Fin k}
    (hΔ : 0 < ν.maxMean - ν.mean i) (n : ℕ) :
    ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (ucb (1 / (n : ℝ) ^ 2)) n ≤
      16 * log n / (ν.maxMean - ν.mean i) ^ 2 + 3 := by
  set Δ := ν.maxMean - ν.mean i with hΔdef
  have hlogn : 0 ≤ log n := log_natCast_nonneg n
  have hRHS : 0 ≤ 16 * log n / Δ ^ 2 := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ∀ h : History k 0, (pullCount i h : ℝ) = 0 := fun h ↦ by
      simp [pullCount_le i h |>.antisymm (Nat.zero_le _)]
    simp only [this, integral_zero]
    linarith
  set δ : ℝ := 1 / (n : ℝ) ^ 2 with hδ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hδpos : 0 < δ := by positivity
  have hlogδ : log (1 / δ) = 2 * log n := log_one_div_one_div_sq n
  obtain ⟨a, ha⟩ := ν.exists_mean_eq_maxMean
  set μa := ν.maxMean
  set u : ℕ := max 1 ⌈16 * log n / Δ ^ 2⌉₊ with hudef
  have hu1 : 1 ≤ u := le_max_left _ _
  have huR : (0 : ℝ) < u := by exact_mod_cast hu1
  have huge : 16 * log n / Δ ^ 2 ≤ u :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hule : (u : ℝ) ≤ 16 * log n / Δ ^ 2 + 1 := by
    rw [hudef, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hRHS).le
  have huΔ : 16 * log n ≤ u * Δ ^ 2 := by
    have := huge
    rwa [div_le_iff₀ (by positivity)] at this
  -- The events.
  set E₁ : ℕ → Set (ℕ → Fin k → ℝ) := fun s ↦
    {x | empMean (fun m ↦ x m a) s + bonus δ s ≤ μa} with hE₁
  set E₂ : Set (ℕ → Fin k → ℝ) := {x | μa ≤ empMean (fun m ↦ x m i) u + bonus δ u} with hE₂
  have hE₁m : ∀ s, MeasurableSet (E₁ s) := fun s ↦
    measurableSet_le ((measurable_empMean_entry a s).add_const _) measurable_const
  have hE₂m : MeasurableSet E₂ :=
    measurableSet_le measurable_const ((measurable_empMean_entry i u).add_const _)
  -- The probabilities.
  have hP₁ : ∀ s ∈ Icc 1 n, (stackLaw ν).real (E₁ s) ≤ δ := by
    intro s hs
    have hs1 := (mem_Icc.1 hs).1
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
    have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
      (iIndepFun_sub_entry ν a (ν.mean a)) (n := s)
      (fun m _ ↦ hasSubgaussianMGF_sub_entry hν m a) (ε := s * bonus δ s)
      (mul_nonneg hsR.le (Real.sqrt_nonneg _))
    rw [← setOf_empMean_le_eq a _ _ hs1, tail_exponent_eq hs1] at h
    have hset : E₁ s = {x | empMean (fun m ↦ x m a) s ≤ ν.mean a - bonus δ s} := by
      ext x
      simp only [hE₁, Set.mem_ofPred_eq, ha]
      constructor <;> intro h <;> linarith
    rw [hset]
    refine h.trans_eq ?_
    rw [bonus, sq_sqrt (by rw [hlogδ]; positivity), hlogδ]
    have : -((s : ℝ) * (2 * (2 * log n) / s)) / 2 = -(2 * log n) := by
      field_simp
    rw [this, exp_neg, ← log_rpow hnR, exp_log (by positivity), hδ]
    norm_num
  have hbu : bonus δ u ≤ Δ / 2 := by
    rw [bonus, hlogδ, ← sqrt_sq (by positivity : 0 ≤ Δ / 2)]
    refine sqrt_le_sqrt ?_
    rw [div_le_iff₀ huR]
    nlinarith
  have hP₂ : (stackLaw ν).real E₂ ≤ 1 / (n : ℝ) ^ 2 := by
    have hc : 0 ≤ Δ - bonus δ u := by linarith
    have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
      (iIndepFun_entry_sub ν i (ν.mean i)) (n := u)
      (fun m _ ↦ hasSubgaussianMGF_entry_sub hν m i) (ε := u * (Δ - bonus δ u))
      (mul_nonneg huR.le hc)
    rw [← setOf_le_empMean_eq i _ _ hu1, tail_exponent_eq hu1] at h
    have hset : E₂ = {x | ν.mean i + (Δ - bonus δ u) ≤ empMean (fun m ↦ x m i) u} := by
      ext x
      simp only [hE₂, Set.mem_ofPred_eq, hΔdef]
      constructor <;> intro h <;> linarith
    rw [hset]
    refine h.trans ?_
    have hc2 : Δ / 2 ≤ Δ - bonus δ u := by linarith
    calc exp (-(u * (Δ - bonus δ u) ^ 2) / 2) ≤ exp (-(2 * log n)) := by
          refine exp_le_exp.2 ?_
          have : (Δ / 2) ^ 2 ≤ (Δ - bonus δ u) ^ 2 := by gcongr
          nlinarith
      _ = 1 / (n : ℝ) ^ 2 := by
          rw [exp_neg, ← log_rpow hnR, exp_log (by positivity)]
          norm_num
  -- The pathwise bound and its integral.
  set F : (ℕ → Fin k → ℝ) → ℝ := fun x ↦ u + n * ((∑ s ∈ Icc 1 n, (E₁ s).indicator 1 x) +
    E₂.indicator 1 x) with hF
  have hpath : ∀ x, (pullCount i (ucbRun δ x n) : ℝ) ≤ F x := fun x ↦ by
    refine (pullCount_ucbRun_le_add δ x a i μa hu1 n).trans_eq ?_
    simp only [hF, Set.indicator_apply, Pi.one_apply, hE₁, hE₂, Set.mem_ofPred_eq]
  have hI₁ : ∀ s, Integrable ((E₁ s).indicator (1 : (ℕ → Fin k → ℝ) → ℝ)) (stackLaw ν) :=
    fun s ↦ (integrable_const (1 : ℝ)).indicator (hE₁m s)
  have hI₂ : Integrable (E₂.indicator (1 : (ℕ → Fin k → ℝ) → ℝ)) (stackLaw ν) :=
    (integrable_const (1 : ℝ)).indicator hE₂m
  have hFint : Integrable F (stackLaw ν) :=
    (integrable_const _).add (((integrable_finsetSum _ fun s _ ↦ hI₁ s).add hI₂).const_mul _)
  have hFeq : ∫ x, F x ∂stackLaw ν =
      u + n * ((∑ s ∈ Icc 1 n, (stackLaw ν).real (E₁ s)) + (stackLaw ν).real E₂) := by
    have hS : Integrable (fun x ↦ ∑ s ∈ Icc 1 n, (E₁ s).indicator (1 : (ℕ → Fin k → ℝ) → ℝ) x +
        E₂.indicator 1 x) (stackLaw ν) := (integrable_finsetSum _ fun s _ ↦ hI₁ s).add hI₂
    rw [hF, integral_add (integrable_const _) (hS.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul,
      integral_add (integrable_finsetSum _ fun s _ ↦ hI₁ s) hI₂,
      integral_finsetSum _ fun s _ ↦ hI₁ s, integral_indicator_one hE₂m]
    congr 3
    exact sum_congr rfl fun s _ ↦ integral_indicator_one (hE₁m s)
  have hmeasT : Measurable fun x : ℕ → Fin k → ℝ ↦ (pullCount i (ucbRun δ x n) : ℝ) :=
    (measurable_of_countable Nat.cast).comp ((measurable_pullCount i).comp
      (measurable_detRun (fun t ↦ measurable_ucbArm δ t) n))
  have hTint : Integrable (fun x : ℕ → Fin k → ℝ ↦ (pullCount i (ucbRun δ x n) : ℝ))
      (stackLaw ν) :=
    (integrable_const (n : ℝ)).mono' hmeasT.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast pullCount_le i _)
  rw [integral_canonicalLaw_eq_integral_detRun ν (ucb δ) (fun t ↦ measurable_ucbArm δ t)
    (fun t ↦ ucb_kernel δ t) n (g := fun h ↦ (pullCount i h : ℝ))
    ((measurable_of_countable Nat.cast).comp (measurable_pullCount i))]
  calc ∫ x, (pullCount i (detRun (fun _ h ↦ ucbArm δ h) x n) : ℝ) ∂stackLaw ν
      ≤ ∫ x, F x ∂stackLaw ν := integral_mono hTint hFint hpath
    _ ≤ u + n * ((∑ _s ∈ Icc 1 n, δ) + 1 / (n : ℝ) ^ 2) := by
        rw [hFeq]
        gcongr with s hs
        · exact hP₁ s hs
    _ = u + 1 + 1 / n := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, hδ]
        field_simp
        push_cast
        ring
    _ ≤ 16 * log n / Δ ^ 2 + 3 := by
        have : 1 / (n : ℝ) ≤ 1 := by
          rw [div_le_one hnR]
          exact_mod_cast hn
        linarith

/-! ### The regret bounds -/

/- If the centred reward of every arm is `1`-subgaussian under its law, the bandit has finite
means. -/
theorem hasFiniteMeans_of_hasSubgaussianMGF
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) 1 (ν.law i)) : ν.HasFiniteMeans := fun i ↦
  ((hν i).integrable.add (integrable_const (ν.mean i))).congr (ae_of_all _ fun r ↦ by simp)

/- For a bandit with `k ≥ 1` arms and finite means, every policy and every horizon, the regret is
the sum, over the arms of positive gap, of the gap times the expected pull count under the
canonical law. -/
theorem regret_eq_sum_filter [NeZero k] (hν : ν.HasFiniteMeans) (p : Policy k) (n : ℕ) :
    regret ν p n = ∑ i with 0 < ν.maxMean - ν.mean i,
      (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν p n := by
  rw [regret_eq_sum_sub_mul_integral_pullCount ν p hν n, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [le_antisymm (not_lt.1 h) (sub_nonneg.2 (ν.mean_le_maxMean i)), zero_mul]

/- For a bandit with `k ≥ 1` arms, the sum of the gaps over the arms of positive gap is the sum of
all the gaps, as the other gaps are `0`. -/
theorem sum_filter_gap [NeZero k] :
    ∑ i with 0 < ν.maxMean - ν.mean i, (ν.maxMean - ν.mean i) = ∑ i, (ν.maxMean - ν.mean i) := by
  rw [sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rfl
  · exact (le_antisymm (not_lt.1 h) (sub_nonneg.2 (ν.mean_le_maxMean i))).symm

/-- **Regret bound for UCB.** Let `ν = (P_1, …, P_k)` be a stochastic `k`-armed bandit
(`StochasticBandit`), `k ≥ 1`, whose reward laws are `1`-subgaussian: for every arm `i`, the
centred reward `x ↦ x - μ_i`, where `μ_i` is the mean (`StochasticBandit.mean`) of arm `i`, has a
sub-Gaussian moment-generating function (`HasSubgaussianMGF`) with parameter `1` under `P_i`. Let
`μ*` be the largest mean (`StochasticBandit.maxMean`) and `Δ_i = μ* - μ_i` the suboptimality gap of
arm `i`. For every horizon `n ≥ 0`, the regret (`regret`) `R_n` over `n` rounds of the policy
UCB(δ) (`ucb`) with `δ = 1/n²`, where `1/0 = 0`, on `ν` satisfies
`R_n ≤ 3 ∑_{i=1}^k Δ_i + ∑_{i : Δ_i > 0} 16 log n / Δ_i`, where `log` is the real logarithm.

For `n = 0`, `δ = 0`, the regret over no round is `0` and `log 0 = 0`. The source takes `n ≥ 1`, a
special case. In Lean, the arms are `Fin k`, the source's arm `i` being `i - 1`, and `log` is
`Real.log`.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Theorem 7.1 and its proof. -/
theorem regret_ucb_le [NeZero k] (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i))
    (n : ℕ) :
    regret ν (ucb (1 / (n : ℝ) ^ 2)) n ≤
      3 * ∑ i, (ν.maxMean - ν.mean i) +
        ∑ i with 0 < ν.maxMean - ν.mean i, 16 * Real.log n / (ν.maxMean - ν.mean i) := by
  rw [regret_eq_sum_filter (hasFiniteMeans_of_hasSubgaussianMGF hν), ← sum_filter_gap, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hΔ := (mem_filter.1 hi).2
  calc (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (ucb (1 / (n : ℝ) ^ 2)) n
      ≤ (ν.maxMean - ν.mean i) * (16 * log n / (ν.maxMean - ν.mean i) ^ 2 + 3) :=
        mul_le_mul_of_nonneg_left (integral_pullCount_ucb_le hν hΔ n) hΔ.le
    _ = 3 * (ν.maxMean - ν.mean i) + 16 * Real.log n / (ν.maxMean - ν.mean i) := by
        field_simp
        ring

/- Under any probability measure on histories of `n` rounds, the expected pull counts of the arms
sum to `n`. -/
theorem sum_integral_pullCount {n : ℕ} (μ : Measure (History k n)) [IsProbabilityMeasure μ] :
    ∑ i, ∫ h, (pullCount i h : ℝ) ∂μ = n := by
  have hint : ∀ i : Fin k, Integrable (fun h ↦ (pullCount i h : ℝ)) μ := fun i ↦
    (integrable_const (n : ℝ)).mono'
      ((measurable_of_countable Nat.cast).comp (measurable_pullCount i)).aestronglyMeasurable
      (ae_of_all _ fun h ↦ by simpa using pullCount_le i h)
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [← Nat.cast_sum, sum_pullCount]
  simp

/-- **Gap-free regret bound for UCB.** Let `ν = (P_1, …, P_k)` be a stochastic `k`-armed bandit
(`StochasticBandit`), `k ≥ 1`, whose reward laws are `1`-subgaussian: for every arm `i`, the
centred reward `x ↦ x - μ_i`, where `μ_i` is the mean (`StochasticBandit.mean`) of arm `i`, has a
sub-Gaussian moment-generating function (`HasSubgaussianMGF`) with parameter `1` under `P_i`. Let
`μ*` be the largest mean (`StochasticBandit.maxMean`) and `Δ_i = μ* - μ_i` the suboptimality gap of
arm `i`. For every horizon `n ≥ 0`, the regret (`regret`) `R_n` over `n` rounds of the policy
UCB(δ) (`ucb`) with `δ = 1/n²`, where `1/0 = 0`, on `ν` satisfies
`R_n ≤ 8 √(n k log n) + 3 ∑_{i=1}^k Δ_i`, where `log` is the real logarithm and `√` the real square
root.

For `n = 0`, `δ = 0`, the regret over no round is `0` and `log 0 = 0`. The source takes `n ≥ 1`, a
special case. In Lean, the arms are `Fin k`, the source's arm `i` being `i - 1`, `log` is
`Real.log` and `√` is `Real.sqrt`.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Theorem 7.2 and its proof. -/
theorem regret_ucb_le_sqrt [NeZero k]
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) (n : ℕ) :
    regret ν (ucb (1 / (n : ℝ) ^ 2)) n ≤
      8 * √(n * k * Real.log n) + 3 * ∑ i, (ν.maxMean - ν.mean i) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hlogn : 0 ≤ Real.log n := log_natCast_nonneg n
  set S := √(n * k * Real.log n) with hS
  have hS0 : 0 ≤ S := sqrt_nonneg _
  -- Small horizons: `log n = 0`, and the first bound gives the claim.
  by_cases hpos : 0 < Real.log n
  swap
  · have hlog0 : Real.log n = 0 := le_antisymm (not_lt.1 hpos) hlogn
    have h := regret_ucb_le hν n
    simp only [hlog0, mul_zero, zero_div, sum_const_zero, add_zero] at h
    linarith
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0] at hpos
    · exact_mod_cast h0
  have hSpos : 0 < S := sqrt_pos.2 (by positivity)
  have hS2 : S ^ 2 = n * k * Real.log n := sq_sqrt (by positivity)
  set D := 4 * S / n with hD
  have hDpos : 0 < D := by positivity
  have hP := hasFiniteMeans_of_hasSubgaussianMGF hν
  rw [regret_eq_sum_sub_mul_integral_pullCount ν _ hP n]
  set E : Fin k → ℝ := fun i ↦ ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (ucb (1 / (n : ℝ) ^ 2)) n
  have hE0 : ∀ i, 0 ≤ E i := fun i ↦ integral_nonneg fun h ↦ Nat.cast_nonneg _
  have harm : ∀ i, (ν.maxMean - ν.mean i) * E i ≤
      D * E i + (3 * (ν.maxMean - ν.mean i) + 16 * Real.log n / D) := by
    intro i
    have hΔ0 : 0 ≤ ν.maxMean - ν.mean i := sub_nonneg.2 (ν.mean_le_maxMean i)
    by_cases hlt : ν.maxMean - ν.mean i < D
    · have : (ν.maxMean - ν.mean i) * E i ≤ D * E i :=
        mul_le_mul_of_nonneg_right hlt.le (hE0 i)
      have : 0 ≤ 16 * Real.log n / D := by positivity
      linarith
    · have hΔD : D ≤ ν.maxMean - ν.mean i := not_lt.1 hlt
      have hΔpos : 0 < ν.maxMean - ν.mean i := hDpos.trans_le hΔD
      have h1 : (ν.maxMean - ν.mean i) * E i ≤
          3 * (ν.maxMean - ν.mean i) + 16 * Real.log n / (ν.maxMean - ν.mean i) := by
        calc (ν.maxMean - ν.mean i) * E i
            ≤ (ν.maxMean - ν.mean i) * (16 * log n / (ν.maxMean - ν.mean i) ^ 2 + 3) :=
              mul_le_mul_of_nonneg_left (integral_pullCount_ucb_le hν hΔpos n) hΔ0
          _ = 3 * (ν.maxMean - ν.mean i) + 16 * Real.log n / (ν.maxMean - ν.mean i) := by
              field_simp
              ring
      have h2 : 16 * Real.log n / (ν.maxMean - ν.mean i) ≤ 16 * Real.log n / D :=
        div_le_div_of_nonneg_left (by positivity) hDpos hΔD
      have : 0 ≤ D * E i := mul_nonneg hDpos.le (hE0 i)
      linarith
  calc ∑ i, (ν.maxMean - ν.mean i) * E i
      ≤ ∑ i, (D * E i + (3 * (ν.maxMean - ν.mean i) + 16 * Real.log n / D)) :=
        sum_le_sum fun i _ ↦ harm i
    _ = D * n + 3 * ∑ i, (ν.maxMean - ν.mean i) + k * (16 * Real.log n / D) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_integral_pullCount, ← mul_sum,
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = 8 * S + 3 * ∑ i, (ν.maxMean - ν.mean i) := by
        have : (k : ℝ) * (16 * Real.log n / D) = 4 * S := by
          rw [hD]
          field_simp
          nlinarith [hS2]
        rw [this, hD]
        field_simp
        ring

end Cslib.MachineLearning.UCB
