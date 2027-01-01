/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import MathlibExt.Probability.Moments.StrictJensenMGF

/-!
# A discounted reward at the end, or a cost for every step

A task is completed at a random time $T \in \{0, 1, 2, \dots\} \cup \{\infty\}$, where $\infty$
means that it is never completed. One can pay $1$ at completion and discount by $\gamma$ per
step, or charge a cost for every step before completion. Do these two rewards rank two ways of
working in the same order, and how do they compare with the mean time?

**Setting.** A probability measure on a set $\Omega$ and a measurable completion time
$T : \Omega \to \{0, 1, 2, \dots\} \cup \{\infty\}$. The reward at completion is
$G = \mathbb E[\gamma^T]$ with $\gamma^0 = 1$ and $\gamma^\infty = 0$; the step cost is
$C = \mathbb E[\sum_{i < T} \gamma^i]$, with $\sum_{i < \infty} \gamma^i = 1/(1 - \gamma)$ for
$|\gamma| < 1$.

* `discountAt`: the reward $\gamma^t$ of one completion time $t$, and $0$ for $t = \infty$.
* `stepCostAt`: the sum $\sum_{i < t} \gamma^i$ over the steps before one completion time $t$.
* `goalReward`: the mean reward at completion $G = \mathbb E[\gamma^T]$.
* `stepCost`: the mean step cost $C = \mathbb E[\sum_{i < T} \gamma^i]$.
* `stepCost_affine_goalReward`: for $|\gamma| < 1$, $C = (1 - G)/(1 - \gamma)$, so a larger $G$ is
  exactly a smaller $C$, also when the task may never be completed; for $0 \le \gamma < 1$ both are
  discounted by $\gamma$.
* `goalReward_eq_rpow_iff`: for $0 < \gamma < 1$ and a finite time with finite mean,
  $\mathbb E[\gamma^T] = \gamma^{\mathbb E T}$ exactly when $T$ is almost surely constant, and
  $\mathbb E[\gamma^T] > \gamma^{\mathbb E T}$ otherwise.
* `exists_goalReward_late_le`: for $0 \le \gamma < 1$ and $G > 0$, there is $n_0$ with
  $\gamma^{n_0} < G$ such that every way of working that never ends before $n_0$ (almost surely)
  has a reward at completion at most $\gamma^{n_0}$, even one that always succeeds.
* `stepCost_mean_bounds`: for $|\gamma| \le 1$ and a finite time with finite $\mathbb E[T^2]$,
  $0 \le \mathbb E T - C \le (1 - \gamma)\,\mathbb E[T(T - 1)]/2$, so a way of working with the
  smaller mean time has the smaller step cost $C$ when the gap of the means exceeds this bound for
  the slower one.
* `setIntegral_discount_bounds`: for $|\gamma| \le 1$, an event $R$ and a finite time with
  finite $\mathbb E[T^2]$, $\mathbb E[\gamma^T \mathbf 1_R]$ lies between
  $\Pr(R) - (1 - \gamma)\,\mathbb E[T \mathbf 1_R]$ and that value plus
  $(1 - \gamma)^2\,\mathbb E[T(T - 1)\mathbf 1_R]/2$.

**Reading.** For a discount $0 \le \gamma < 1$ it does not matter whether the goal is paid or the
steps are charged. For $0 < \gamma < 1$ both rewards prefer a finite completion time that is not
almost surely constant to a sure time equal to its mean, and they can prefer a quick gamble to a
slow certain success: for $\gamma = 99/100$, a way of working that succeeds at time $1$ with
probability $1/2$ and never otherwise has $G = 99/200 = 0.495$, more than
$(99/100)^{70} \approx 0.4948$, the reward of a certain success at time $70$. For
$0 \le \gamma \le 1$, when $R$ is the event that an answer is right and $T$ its length, a reward
$\gamma^T$ for a right answer and $0$ for a wrong one is, to first order in $1 - \gamma$, a price
$1 - \gamma$ per token of the right answers only: two ways of working that give right answers of
length $2$ with probability $1/2$ and wrong answers of length $1$ or of length $100$ otherwise have
the same reward $\gamma^2/2$, while a price $c$ per token of every answer differs between them by
$99c/2$. When the task may never be completed, $\mathbb E T = \infty$, and the undiscounted cost per
step cannot compare two such ways of working, which is one reason for time limits or for a price for
giving up (not formalized). Not claimed: which reward is easier to learn from, rewards that depend
on the state, and the limit $\gamma \to 1$.
-/

@[expose] public section

namespace MathlibExt.Probability.DiscountedCompletionTime

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The reward of a completion time.** For a real number $\gamma$ and a time
$t \in \{0, 1, 2, \dots\} \cup \{\infty\}$, the value is $\gamma^t$ for finite $t$, with
$\gamma^0 = 1$, and $0$ for $t = \infty$; for $0 \le \gamma < 1$ it is a reward $1$ paid at
completion, discounted by $\gamma$ per step, and nothing when the task is never completed.

Source: introduced here. -/
noncomputable def discountAt (γ : ℝ) (t : ℕ∞) : ℝ :=
  if t = ⊤ then 0 else γ ^ t.toNat

/-- **The cost of the steps before a completion time.** For a real number $\gamma$ and a time
$t \in \{0, 1, 2, \dots\} \cup \{\infty\}$, the value is $\sum_{i < t} \gamma^i$ for finite $t$ (the
empty sum $0$ for $t = 0$) and $\sum_{i = 0}^\infty \gamma^i$ for $t = \infty$, this last sum being
taken to be $0$ when it does not converge, that is for $|\gamma| \ge 1$; for $0 \le \gamma < 1$ it
is a cost $1$ for every step before completion, discounted by $\gamma$ per step.

Source: introduced here. -/
noncomputable def stepCostAt (γ : ℝ) (t : ℕ∞) : ℝ :=
  if t = ⊤ then ∑' i : ℕ, γ ^ i else ∑ i ∈ range t.toNat, γ ^ i

/-- **The mean reward at completion.** For a measure $\mu$ on a set $\Omega$, a completion time
$T : \Omega \to \{0, 1, 2, \dots\} \cup \{\infty\}$ and a real number $\gamma$, the value is
$\int g(T)\,d\mu$, where $g(t) = \gamma^t$ for finite $t$ (with $\gamma^0 = 1$) and $g(\infty) = 0$,
the integral being taken to be $0$ when $g(T)$ is not integrable. For a probability measure, a
measurable $T$ and $|\gamma| \le 1$ it is the mean $\mathbb E[\gamma^T]$ with $\gamma^\infty = 0$.

Source: introduced here. -/
noncomputable def goalReward (μ : Measure Ω) (T : Ω → ℕ∞) (γ : ℝ) : ℝ :=
  ∫ ω, discountAt γ (T ω) ∂μ

/-- **The mean step cost.** For a measure $\mu$ on a set $\Omega$, a completion time
$T : \Omega \to \{0, 1, 2, \dots\} \cup \{\infty\}$ and a real number $\gamma$, the value is
$\int c(T)\,d\mu$, where $c(t) = \sum_{i < t} \gamma^i$ for finite $t$ and
$c(\infty) = \sum_{i = 0}^\infty \gamma^i$ (taken to be $0$ for $|\gamma| \ge 1$), the integral
being taken to be $0$ when $c(T)$ is not integrable. For a probability measure and $|\gamma| < 1$ it
is the mean $\mathbb E[\sum_{i < T} \gamma^i]$ with $\sum_{i < \infty} \gamma^i = 1/(1 - \gamma)$.

Source: introduced here. -/
noncomputable def stepCost (μ : Measure Ω) (T : Ω → ℕ∞) (γ : ℝ) : ℝ :=
  ∫ ω, stepCostAt γ (T ω) ∂μ

-- The reward of a finite time.
private theorem discountAt_coe (γ : ℝ) (n : ℕ) : discountAt γ n = γ ^ n := by
  simp [discountAt]

-- The cost of a finite time.
private theorem stepCostAt_coe (γ : ℝ) (n : ℕ) : stepCostAt γ n = ∑ i ∈ range n, γ ^ i := by
  simp [stepCostAt]

-- The reward of a time lies in `[-1, 1]` for `|γ| ≤ 1`.
private theorem abs_discountAt_le {γ : ℝ} (hγ : |γ| ≤ 1) (t : ℕ∞) : |discountAt γ t| ≤ 1 := by
  unfold discountAt
  split_ifs
  · simp
  · rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg γ) hγ

-- The two rewards of one time, for `|γ| < 1`.
private theorem stepCostAt_eq {γ : ℝ} (hγ : |γ| < 1) (t : ℕ∞) :
    stepCostAt γ t = (1 - discountAt γ t) / (1 - γ) := by
  have h1 : 1 - γ ≠ 0 := by
    have := (abs_lt.1 hγ).2
    linarith
  unfold stepCostAt discountAt
  split_ifs
  · rw [tsum_geometric_of_abs_lt_one hγ, sub_zero, one_div]
  · rw [eq_div_iff h1, mul_comm, mul_neg_geom_sum]

-- The reward of a measurable time is integrable for `|γ| ≤ 1`.
private theorem integrable_discountAt [IsProbabilityMeasure μ] {T : Ω → ℕ∞} (hT : Measurable T)
    {γ : ℝ} (hγ : |γ| ≤ 1) : Integrable (fun ω => discountAt γ (T ω)) μ :=
  Integrable.of_bound ((Measurable.of_discrete (f := discountAt γ)).comp hT).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_discountAt_le hγ _)

-- The step cost as a function of the reward.
private theorem stepCost_eq [IsProbabilityMeasure μ] {T : Ω → ℕ∞} (hT : Measurable T) {γ : ℝ}
    (hγ : |γ| < 1) : stepCost μ T γ = (1 - goalReward μ T γ) / (1 - γ) := by
  unfold stepCost goalReward
  simp only [stepCostAt_eq hγ]
  rw [integral_div, integral_sub (integrable_const 1) (integrable_discountAt hT hγ.le),
    integral_const, probReal_univ, one_smul]

/-- **For $|\gamma| < 1$ the mean step cost $C = \mathbb E[\sum_{i < T} \gamma^i]$ is
$(1 - G)/(1 - \gamma)$, where $G = \mathbb E[\gamma^T]$ is the mean reward at completion, so a
larger $G$ is exactly a smaller $C$; for $0 \le \gamma < 1$ both are discounted by $\gamma$.** Let
$\mu$ be a probability measure on a set $\Omega$, let
$T, T' : \Omega \to \{0, 1, 2, \dots\} \cup \{\infty\}$ be measurable completion times, and let
$\gamma$ be a real number with $|\gamma| < 1$, for instance $0 \le \gamma < 1$. Let
$G = \mathbb E[\gamma^T]$, with $\gamma^0 = 1$ and $\gamma^\infty = 0$, and
$C = \mathbb E[\sum_{i < T} \gamma^i]$, with $\sum_{i < \infty} \gamma^i = 1/(1 - \gamma)$, and let
$G', C'$ be the same means for $T'$. Then

1. $C = (1 - G)/(1 - \gamma)$;
2. $G < G'$ exactly when $C' < C$;
3. $G = G'$ exactly when $C = C'$.

Only $0 \le \gamma < 1$ reads as a discount; for other $\gamma$ these are numbers.

Source: derived here. -/
theorem stepCost_affine_goalReward [IsProbabilityMeasure μ] {T T' : Ω → ℕ∞}
    (hT : Measurable T) (hT' : Measurable T') {γ : ℝ} (hγ : |γ| < 1) :
    stepCost μ T γ = (1 - goalReward μ T γ) / (1 - γ) ∧
    (goalReward μ T γ < goalReward μ T' γ ↔ stepCost μ T' γ < stepCost μ T γ) ∧
    (goalReward μ T γ = goalReward μ T' γ ↔ stepCost μ T γ = stepCost μ T' γ) := by
  have h1 : 0 < 1 - γ := by
    have := (abs_lt.1 hγ).2
    linarith
  refine ⟨stepCost_eq hT hγ, ?_, ?_⟩
  · rw [stepCost_eq hT hγ, stepCost_eq hT' hγ, div_lt_div_iff_of_pos_right h1]
    constructor <;> intro h <;> linarith
  · rw [stepCost_eq hT hγ, stepCost_eq hT' hγ, div_left_inj₀ h1.ne']
    constructor <;> intro h <;> linarith

/-- **For $0 < \gamma < 1$ and a completion time $T$ with values in $\{0, 1, 2, \dots\}$ and finite
mean, $\mathbb E[\gamma^T] = \gamma^{\mathbb E T}$ exactly when $T$ is almost surely constant, and
$\mathbb E[\gamma^T] > \gamma^{\mathbb E T}$ otherwise.** Let $\mu$ be a probability measure on a
set $\Omega$, let $T : \Omega \to \{0, 1, 2, \dots\}$ be measurable with $\mathbb E T < \infty$, and
let $0 < \gamma < 1$. Then

1. $\mathbb E[\gamma^T]$ is the value at $\gamma$ of the generating function
   $s \mapsto \mathbb E[s^T]$ of $T$;
2. $\gamma^{\mathbb E T} = \mathbb E[\gamma^T]$ exactly when $T = c$ almost surely for some
   $c \in \{0, 1, 2, \dots\}$;
3. if no such $c$ exists, then $\gamma^{\mathbb E T} < \mathbb E[\gamma^T]$.

Source: derived here. -/
theorem goalReward_eq_rpow_iff [IsProbabilityMeasure μ] {T : Ω → ℕ} (hT : Measurable T)
    (hint : Integrable (fun ω => (T ω : ℝ)) μ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    goalReward μ (fun ω => (T ω : ℕ∞)) γ = pgf T μ γ ∧
    (γ ^ (∫ ω, (T ω : ℝ) ∂μ) = goalReward μ (fun ω => (T ω : ℕ∞)) γ ↔
      ∃ c : ℕ, ∀ᵐ ω ∂μ, T ω = c) ∧
    ((¬∃ c : ℕ, ∀ᵐ ω ∂μ, T ω = c) →
      γ ^ (∫ ω, (T ω : ℝ) ∂μ) < goalReward μ (fun ω => (T ω : ℕ∞)) γ) := by
  have hG : goalReward μ (fun ω => (T ω : ℕ∞)) γ = pgf T μ γ := by
    unfold goalReward
    simp only [discountAt_coe]
    rfl
  have hlog : Real.log γ ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.1 h with h | h | h <;> linarith
  have hstrict : (¬∃ c : ℕ, ∀ᵐ ω ∂μ, T ω = c) →
      γ ^ (∫ ω, (T ω : ℝ) ∂μ) < goalReward μ (fun ω => (T ω : ℕ∞)) γ := by
    intro hnc
    have hnc' : ¬∃ c : ℝ, (fun ω => (T ω : ℝ)) =ᵐ[μ] fun _ => c := by
      rintro ⟨c, hc⟩
      obtain ⟨ω₀, hω₀⟩ := hc.exists
      refine hnc ⟨T ω₀, ?_⟩
      filter_upwards [hc] with ω hω
      have h' : (T ω : ℝ) = (T ω₀ : ℝ) := hω.trans hω₀.symm
      exact_mod_cast h'
    have hexp : ∀ ω, Real.exp (Real.log γ * (T ω : ℝ)) = γ ^ T ω := fun ω => by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log hγ0]
    have hint' : Integrable (fun ω => Real.exp (Real.log γ * (T ω : ℝ))) μ := by
      simp only [hexp]
      exact integrable_pow_of_abs_le_one hT (by rw [abs_of_pos hγ0]; exact hγ1.le)
    have h := exp_mul_integral_lt_mgf hlog hint hint' hnc'
    rw [mgf] at h
    simp only [hexp] at h
    rw [hG, pgf_def, Real.rpow_def_of_pos hγ0]
    exact h
  refine ⟨hG, ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩, hstrict⟩
  · by_contra hnc
    exact (hstrict hnc).ne h
  · have hE : ∫ ω, (T ω : ℝ) ∂μ = c := by
      rw [integral_congr_ae (g := fun _ => (c : ℝ)) (by
        filter_upwards [hc] with ω hω
        rw [hω])]
      simp
    have hG' : goalReward μ (fun ω => (T ω : ℕ∞)) γ = γ ^ c := by
      unfold goalReward
      rw [integral_congr_ae (g := fun _ => γ ^ c) (by
        filter_upwards [hc] with ω hω
        rw [hω, discountAt_coe])]
      simp
    rw [hE, hG', Real.rpow_natCast]

/-- **For $0 \le \gamma < 1$ and a completion time $T$ with $\mathbb E[\gamma^T] > 0$, there is
$n_0$ with $\gamma^{n_0} < \mathbb E[\gamma^T]$ such that every way of working that never ends
before $n_0$ (almost surely) has a mean reward at completion at most $\gamma^{n_0}$, even one that
always succeeds.** Let $\mu$ be a probability measure on a set $\Omega$, let
$T : \Omega \to \{0, 1, 2, \dots\} \cup \{\infty\}$, let $0 \le \gamma < 1$, and let
$G = \mathbb E[\gamma^T] > 0$, with $\gamma^0 = 1$ and $\gamma^\infty = 0$. Then there is
$n_0 \in \{0, 1, 2, \dots\}$ with $\gamma^{n_0} < G$ such that every measurable
$T' : \Omega \to \{0, 1, 2, \dots\} \cup \{\infty\}$ with $T' \ge n_0$ almost surely has
$\mathbb E[\gamma^{T'}] \le \gamma^{n_0}$, also when $T'$ is finite almost surely.

Source: derived here. -/
theorem exists_goalReward_late_le [IsProbabilityMeasure μ] {T : Ω → ℕ∞} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hG : 0 < goalReward μ T γ) :
    ∃ n₀ : ℕ, γ ^ n₀ < goalReward μ T γ ∧ ∀ T' : Ω → ℕ∞, Measurable T' →
      (∀ᵐ ω ∂μ, (n₀ : ℕ∞) ≤ T' ω) → goalReward μ T' γ ≤ γ ^ n₀ := by
  obtain ⟨n₀, hn₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).eventually
    (gt_mem_nhds hG)).exists
  refine ⟨n₀, hn₀, fun T' hT' hlate => ?_⟩
  have hγabs : |γ| ≤ 1 := by rw [abs_of_nonneg hγ0]; exact hγ1.le
  calc goalReward μ T' γ ≤ ∫ _, γ ^ n₀ ∂μ := by
        refine integral_mono_ae (integrable_discountAt hT' hγabs) (integrable_const _) ?_
        filter_upwards [hlate] with ω hω
        unfold discountAt
        split_ifs with htop
        · positivity
        · have : n₀ ≤ (T' ω).toNat := by
            rw [← ENat.natCast_le_natCast, ENat.natCast_toNat htop]
            exact hω
          exact pow_le_pow_of_le_one hγ0 hγ1.le this
    _ = γ ^ n₀ := by simp

-- The gap between a time and its step cost lies in `[0, (1 - γ) n (n - 1) / 2]`.
private theorem gap_bounds {γ : ℝ} (hγ : |γ| ≤ 1) (n : ℕ) :
    0 ≤ (n : ℝ) - ∑ i ∈ range n, γ ^ i ∧
    (n : ℝ) - ∑ i ∈ range n, γ ^ i ≤ (1 - γ) * ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
  have hγ1 : γ ≤ 1 := (abs_le.1 hγ).2
  have hpow : ∀ i : ℕ, γ ^ i ≤ 1 := fun i =>
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg γ) hγ)
  have hstep : ∀ i : ℕ, 1 - γ ^ i ≤ (1 - γ) * i := fun i => by
    rw [← mul_neg_geom_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc ∑ j ∈ range i, γ ^ j ≤ ∑ _j ∈ range i, (1 : ℝ) := sum_le_sum fun j _ => hpow j
      _ = i := by simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    obtain ⟨h1, h2⟩ := ih
    have := hstep n
    have := hpow n
    constructor
    · linarith
    · nlinarith

-- A natural time is at most its square.
private theorem integrable_of_sq {T : Ω → ℕ} (hT : Measurable T)
    (hT2 : Integrable (fun ω => (T ω : ℝ) ^ 2) μ) : Integrable (fun ω => (T ω : ℝ)) μ :=
  hT2.mono' (measurable_from_nat.comp hT).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      rcases Nat.eq_zero_or_pos (T ω) with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ T ω := by exact_mod_cast h
        nlinarith)

-- The step cost of a natural time is integrable.
private theorem integrable_stepCostAt {T : Ω → ℕ} (hT : Measurable T)
    (hT1 : Integrable (fun ω => (T ω : ℝ)) μ) {γ : ℝ} (hγ : |γ| ≤ 1) :
    Integrable (fun ω => stepCostAt γ (T ω)) μ :=
  hT1.mono' ((Measurable.of_discrete (f := stepCostAt γ)).comp
      (measurable_from_nat.comp hT)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [stepCostAt_coe, Real.norm_eq_abs]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ range (T ω), |γ ^ i| ≤ ∑ _i ∈ range (T ω), (1 : ℝ) :=
            sum_le_sum fun i _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg γ) hγ
        _ = T ω := by simp)

-- The mean gap between a time and its step cost.
private theorem integral_gap {T : Ω → ℕ} (hT : Measurable T)
    (hT1 : Integrable (fun ω => (T ω : ℝ)) μ) {γ : ℝ} (hγ : |γ| ≤ 1) :
    (∫ ω, (T ω : ℝ) ∂μ) - stepCost μ (fun ω => (T ω : ℕ∞)) γ =
      ∫ ω, ((T ω : ℝ) - ∑ i ∈ range (T ω), γ ^ i) ∂μ := by
  unfold stepCost
  rw [← integral_sub hT1 (integrable_stepCostAt hT hT1 hγ)]
  simp only [stepCostAt_coe]

/-- **For $|\gamma| \le 1$ and a completion time $T$ with values in $\{0, 1, 2, \dots\}$ and finite
$\mathbb E[T^2]$, the mean step cost $C = \mathbb E[\sum_{i < T} \gamma^i]$ satisfies
$0 \le \mathbb E T - C \le (1 - \gamma)\,\mathbb E[T(T - 1)]/2$.** Let $\mu$ be a measure on a set
$\Omega$, for instance a probability measure, and write $\mathbb E$ for the integral against $\mu$.
Let $T, S : \Omega \to \{0, 1, 2, \dots\}$ be measurable with $\mathbb E[T^2] < \infty$ and
$\mathbb E[S^2] < \infty$, and let $\gamma$ be a real number with $|\gamma| \le 1$. Let
$C_T = \mathbb E[\sum_{i < T} \gamma^i]$ and $C_S = \mathbb E[\sum_{i < S} \gamma^i]$; for
$\gamma = 1$ they are $\mathbb E T$ and $\mathbb E S$. Then

1. $0 \le \mathbb E T - C_T$;
2. $\mathbb E T - C_T \le (1 - \gamma)\,\mathbb E[T(T - 1)]/2$;
3. if $\mathbb E S < \mathbb E T - (1 - \gamma)\,\mathbb E[T(T - 1)]/2$, then $C_S < C_T$: the way
   of working $S$, with the smaller mean time, has the smaller step cost as soon as the gap of the
   means exceeds $(1 - \gamma)\,\mathbb E[T(T - 1)]/2$ for the slower one $T$.

Only $0 \le \gamma \le 1$ reads as a discount; for other $\gamma$ these are numbers.

Source: derived here. -/
theorem stepCost_mean_bounds {T S : Ω → ℕ} (hT : Measurable T)
    (hS : Measurable S) (hT2 : Integrable (fun ω => (T ω : ℝ) ^ 2) μ)
    (hS2 : Integrable (fun ω => (S ω : ℝ) ^ 2) μ) {γ : ℝ} (hγ : |γ| ≤ 1) :
    0 ≤ (∫ ω, (T ω : ℝ) ∂μ) - stepCost μ (fun ω => (T ω : ℕ∞)) γ ∧
    (∫ ω, (T ω : ℝ) ∂μ) - stepCost μ (fun ω => (T ω : ℕ∞)) γ ≤
      (1 - γ) * (∫ ω, (T ω : ℝ) * ((T ω : ℝ) - 1) ∂μ) / 2 ∧
    ((∫ ω, (S ω : ℝ) ∂μ) <
        (∫ ω, (T ω : ℝ) ∂μ) - (1 - γ) * (∫ ω, (T ω : ℝ) * ((T ω : ℝ) - 1) ∂μ) / 2 →
      stepCost μ (fun ω => (S ω : ℕ∞)) γ < stepCost μ (fun ω => (T ω : ℕ∞)) γ) := by
  have hT1 := integrable_of_sq hT hT2
  have hS1 := integrable_of_sq hS hS2
  have hTT : Integrable (fun ω => (T ω : ℝ) * ((T ω : ℝ) - 1)) μ := by
    have := hT2.sub hT1
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  have hlow : ∀ {X : Ω → ℕ}, Measurable X → Integrable (fun ω => (X ω : ℝ)) μ →
      0 ≤ (∫ ω, (X ω : ℝ) ∂μ) - stepCost μ (fun ω => (X ω : ℕ∞)) γ := fun hX hX1 => by
    rw [integral_gap hX hX1 hγ]
    exact integral_nonneg fun ω => (gap_bounds hγ _).1
  have hup : (∫ ω, (T ω : ℝ) ∂μ) - stepCost μ (fun ω => (T ω : ℕ∞)) γ ≤
      (1 - γ) * (∫ ω, (T ω : ℝ) * ((T ω : ℝ) - 1) ∂μ) / 2 := by
    rw [integral_gap hT hT1 hγ, mul_div_assoc, ← integral_div, ← integral_const_mul]
    refine integral_mono (hT1.sub (integrable_stepCostAt hT hT1 hγ) |>.congr
      (Filter.Eventually.of_forall fun ω => by simp [stepCostAt_coe])) ?_ fun ω => ?_
    · exact (hTT.div_const 2).const_mul _
    · have := (gap_bounds hγ (T ω)).2
      simp only
      linarith
  refine ⟨hlow hT hT1, hup, fun h => ?_⟩
  have := hlow hS hS1
  linarith

/-- **For $|\gamma| \le 1$, an event $R$ and a completion time $T$ with values in
$\{0, 1, 2, \dots\}$ and finite $\mathbb E[T^2]$, the mean of $\gamma^T$ on $R$ lies between
$\Pr(R) - (1 - \gamma)\,\mathbb E[T \mathbf 1_R]$ and that value plus
$(1 - \gamma)^2\,\mathbb E[T(T - 1)\mathbf 1_R]/2$.** Let $\mu$ be a probability measure on a set
$\Omega$, let $R \subseteq \Omega$ be measurable, let $T : \Omega \to \{0, 1, 2, \dots\}$ be
measurable with $\mathbb E[T^2] < \infty$, and let $\gamma$ be a real number with $|\gamma| \le 1$;
$\gamma^0 = 1$. Then
$$\Pr(R) - (1 - \gamma)\,\mathbb E[T \mathbf 1_R] \le \mathbb E[\gamma^T \mathbf 1_R] \le
\Pr(R) - (1 - \gamma)\,\mathbb E[T \mathbf 1_R] + \frac{(1 - \gamma)^2}{2}\,
\mathbb E[T(T - 1)\mathbf 1_R].$$

Source: derived here. -/
theorem setIntegral_discount_bounds [IsProbabilityMeasure μ] {T : Ω → ℕ} (hT : Measurable T)
    (hT2 : Integrable (fun ω => (T ω : ℝ) ^ 2) μ) {R : Set Ω} (hR : MeasurableSet R) {γ : ℝ}
    (hγ : |γ| ≤ 1) :
    μ.real R - (1 - γ) * ∫ ω in R, (T ω : ℝ) ∂μ ≤ ∫ ω in R, γ ^ T ω ∂μ ∧
    ∫ ω in R, γ ^ T ω ∂μ ≤ μ.real R - (1 - γ) * (∫ ω in R, (T ω : ℝ) ∂μ) +
      (1 - γ) ^ 2 * (∫ ω in R, (T ω : ℝ) * ((T ω : ℝ) - 1) ∂μ) / 2 := by
  have hγ1 : γ ≤ 1 := (abs_le.1 hγ).2
  have hT1 := integrable_of_sq hT hT2
  have hTT : Integrable (fun ω => (T ω : ℝ) * ((T ω : ℝ) - 1)) μ := by
    refine (hT2.sub hT1).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  set D : Ω → ℝ := fun ω => (T ω : ℝ) - ∑ i ∈ range (T ω), γ ^ i with hD
  have hDint : Integrable D μ := hT1.sub (integrable_stepCostAt hT hT1 hγ) |>.congr
    (Filter.Eventually.of_forall fun ω => by simp [hD, stepCostAt_coe])
  -- `γ ^ n = 1 - (1 - γ) n + (1 - γ) (n - ∑_{i<n} γ ^ i)`
  have hpt : ∀ ω, γ ^ T ω = 1 - (1 - γ) * (T ω : ℝ) + (1 - γ) * D ω := fun ω => by
    have := mul_neg_geom_sum γ (T ω)
    simp only [hD]
    linarith
  have hsplit : ∫ ω in R, γ ^ T ω ∂μ =
      μ.real R - (1 - γ) * (∫ ω in R, (T ω : ℝ) ∂μ) + (1 - γ) * ∫ ω in R, D ω ∂μ := by
    simp only [hpt]
    have hA : IntegrableOn (fun ω => 1 - (1 - γ) * (T ω : ℝ)) R μ :=
      ((integrable_const 1).sub (hT1.const_mul (1 - γ))).integrableOn
    have hB : IntegrableOn (fun ω => (1 - γ) * D ω) R μ := (hDint.const_mul (1 - γ)).integrableOn
    rw [integral_add hA hB, integral_sub (integrable_const 1).integrableOn
        (hT1.const_mul (1 - γ)).integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, integral_const_mul, integral_const_mul]
  have hDnonneg : 0 ≤ ∫ ω in R, D ω ∂μ :=
    setIntegral_nonneg hR fun ω _ => (gap_bounds hγ _).1
  have hDle : ∫ ω in R, D ω ∂μ ≤
      (1 - γ) * (∫ ω in R, (T ω : ℝ) * ((T ω : ℝ) - 1) ∂μ) / 2 := by
    rw [mul_div_assoc, ← integral_div, ← integral_const_mul]
    exact setIntegral_mono_on hDint.integrableOn ((hTT.div_const 2).const_mul _).integrableOn
      hR fun ω _ => by
        have := (gap_bounds hγ (T ω)).2
        simp only [hD]
        linarith
  have h1 : 0 ≤ 1 - γ := by linarith
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    nlinarith [mul_nonneg h1 hDnonneg]
  · rw [hsplit]
    have := mul_le_mul_of_nonneg_left hDle h1
    nlinarith

end MathlibExt.Probability.DiscountedCompletionTime
