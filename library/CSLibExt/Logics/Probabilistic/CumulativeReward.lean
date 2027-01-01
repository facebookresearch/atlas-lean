/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.AdversaryPathLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Expected cumulative reward to reach a target

For a Markov decision process with a reward structure and a target set `T`, the cumulative reward
`cumulativeReward r T π` of an infinite path `π` is the sum of the state and action rewards before
the first visit to `T`, and `∞` if the path never visits `T`. Its expectation under an adversary is
`expectedReward`, with infimum `minExpectedReward` and supremum `maxExpectedReward` over all
adversaries. The main result, `expectedReward_extremal`, says that one deterministic memoryless
adversary attains the infimum from every state, that another attains the supremum, and that the
infimum is infinite exactly when every adversary reaches `T` with probability less than one.

## Implementation notes

All adversaries, which may be randomized and depend on the history, are compared with functions on
the states through the one-step formula `AdversaryPathLaw.lintegral_hist_step`. Let `V 0, …, V n` be
functions on the states with values in `[0, ∞]` that vanish on `T`. Suppose that for each `k < n`,
after every history that ends outside `T` and for every action to which the adversary then gives
positive probability, `V k` at the last state is at most (at least) the cost of the step plus the
expectation of `V (k + 1)` at the next state. Then `V 0` at the starting state is at most (at least)
the expected cost of the first `n` steps, where costs stop at the first visit to `T`, plus the
expectation of `V n` at the state at time `n`, counted only on the paths that avoid `T` up to time
`n` (`le_partialCost_add`, a case of `le_iterate`, and `iterate_le`).

* Minimum. Zero rewards can make a path that never reaches `T` look free, so value iteration is run
  with an extra cost `ε > 0` per step. An action attaining the minimum in each state then gives an
  adversary that reaches `T` almost surely wherever the value is finite. One choice of actions
  serves for arbitrarily small `ε`, and it is optimal for the original rewards.
* Maximum. In a state from which some adversary avoids `T` forever with positive probability, the
  actions attain the maximum in the limit of value iteration for the probability of avoiding `T`. In
  the other states every adversary reaches `T` almost surely, value iteration for the maximal cost
  is bounded, and the actions attain the maximum in its limit.

## References

* [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for
  probabilistic systems* (§5.3)][forejt2011automated] (not read; unverified)
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Cslib.Probabilistic.CumulativeReward

open MarkovDecisionProcessWanted RegularSafetyPropertyWanted AdversaryPathLaw

variable {S A AP : Type*} [Fintype S] [Fintype A] {M : MDP S A AP} {s : S}
variable (L : PathLaw M) (σ : Adversary M)

/-! ### Paths that avoid the target -/

variable (T : Set S)

open scoped Classical in
/-- The indicator of the paths that avoid `T` up to time `n`. -/
private noncomputable def ind (n : ℕ) (x : InfinitePath M s) : ℝ≥0∞ :=
  if ∀ i ≤ n, x.states i ∉ T then 1 else 0

private theorem ind_le_one (n : ℕ) (x : InfinitePath M s) : ind T n x ≤ 1 := by
  unfold ind
  split_ifs <;> simp

private theorem ind_anti {m n : ℕ} (h : m ≤ n) (x : InfinitePath M s) : ind T n x ≤ ind T m x := by
  unfold ind
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (fun i hi ↦ h1 i (hi.trans h)) h2
  · exact zero_le
  · exact le_rfl

open scoped Classical in
private theorem ind_succ_mul (n : ℕ) (x : InfinitePath M s) {v : S → ℝ≥0∞}
    (hv : ∀ t ∈ T, v t = 0) :
    ind T (n + 1) x * v (x.states (n + 1)) = ind T n x * v (x.states (n + 1)) := by
  by_cases h : x.states (n + 1) ∈ T
  · rw [hv _ h, mul_zero, mul_zero]
  · congr 1
    unfold ind
    refine if_congr ⟨fun H i hi ↦ H i (by omega), fun H i hi ↦ ?_⟩ rfl rfl
    rcases hi.lt_or_eq with hi | rfl
    · exact H i (by omega)
    · exact h

private theorem states_eq_prefix_last (x : InfinitePath M s) {i n : ℕ} (hi : i ≤ n) :
    ((hist x n).prefix i).last = x.states i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [hist_prefix, hist_last]

open scoped Classical in
private noncomputable def indH (n : ℕ) (ρ : History M) : ℝ≥0∞ :=
  if ∀ i ≤ n, (ρ.prefix i).last ∉ T then 1 else 0

open scoped Classical in
private theorem indH_hist (n : ℕ) (x : InfinitePath M s) : indH T n (hist x n) = ind T n x := by
  unfold ind indH
  exact if_congr (forall₂_congr fun i hi ↦ by rw [states_eq_prefix_last x hi]) rfl rfl

private theorem measurable_ind (n : ℕ) : Measurable fun x : InfinitePath M s ↦ ind T n x := by
  simpa only [indH_hist] using measurable_hist (s := s) (M := M) n (indH T n)

private theorem measurableSet_avoid (n : ℕ) :
    MeasurableSet {x : InfinitePath M s | ∀ i ≤ n, x.states i ∉ T} := by
  have : {x : InfinitePath M s | ∀ i ≤ n, x.states i ∉ T} =
      ⋂ i, ⋂ (_ : i ≤ n), {x | x.states i ∉ T} := by
    ext x
    simp
  rw [this]
  exact .iInter fun i ↦ .iInter fun _ ↦ measurableSet_setOfPred.2 (measurable_states i (· ∉ T))

/-- The expected cost of the first `n` steps, where costs stop at the first visit to `T`: the sum
over `i < n` of the expectation of the cost of the step at time `i` on the paths that avoid `T` up
to time `i`, and zero on the other paths. -/
private noncomputable def partialCost (c : S → A → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, ∫⁻ x, ind T i x * c (x.states i) (x.actions i) ∂L.μ σ s

/-- The probability of avoiding `T` up to time `n`. -/
private noncomputable def survival (n : ℕ) : ℝ≥0∞ :=
  L.μ σ s {x | ∀ i ≤ n, x.states i ∉ T}

private theorem lintegral_ind (n : ℕ) : ∫⁻ x, ind T n x ∂L.μ σ s = survival (s := s) L σ T n := by
  have : (fun x : InfinitePath M s ↦ ind T n x) =
      {x : InfinitePath M s | ∀ i ≤ n, x.states i ∉ T}.indicator 1 := by
    ext x
    by_cases h : ∀ i ≤ n, x.states i ∉ T <;> simp [ind, h, Set.indicator]
  rw [this, lintegral_indicator_one (measurableSet_avoid T n), survival]

private theorem step_eq (n : ℕ) (G : History M → ℝ≥0∞) (c : S → A → ℝ≥0∞) (v : S → ℝ≥0∞)
    (hv : ∀ t ∈ T, v t = 0) :
    ∫⁻ x, ind T n x * G (hist x n) * c (x.states n) (x.actions n) ∂L.μ σ s +
        ∫⁻ x, ind T (n + 1) x * G (hist x n) * v (x.states (n + 1)) ∂L.μ σ s =
      ∫⁻ x, ind T n x * G (hist x n) * ∑ a, σ.actionLaw (hist x n) a *
        (c (x.states n) a + ∑ t, weight M (x.states n) a t * v t) ∂L.μ σ s := by
  have hm : Measurable fun x : InfinitePath M s ↦
      ind T n x * G (hist x n) * c (x.states n) (x.actions n) := by
    simpa only [indH_hist, hist_last] using
      measurable_step (s := s) (M := M) n fun ρ a _ ↦ indH T n ρ * G ρ * c ρ.last a
  have h := lintegral_hist_step (s := s) L σ n fun ρ a t ↦ indH T n ρ * G ρ * (c ρ.last a + v t)
  simp only [indH_hist, hist_last] at h
  rw [← lintegral_add_left hm]
  convert h using 1
  · refine lintegral_congr fun x ↦ ?_
    have := ind_succ_mul T n x hv
    rw [mul_right_comm _ _ (v _), this]
    ring
  · refine lintegral_congr fun x ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : σ.actionLaw (hist x n) a = 0
    · simp [ha]
    · have hen : Enabled M (x.states n) a := by
        simpa only [hist_last] using σ.admissible _ _ (pos_iff_ne_zero.2 ha)
      have hs : ∑ t, weight M (x.states n) a t * (ind T n x * G (hist x n) *
          (c (x.states n) a + v t)) = ind T n x * G (hist x n) *
          ((∑ t, weight M (x.states n) a t) * c (x.states n) a +
            ∑ t, weight M (x.states n) a t * v t) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hs, sum_weight hen, one_mul]
      ring

private theorem sum_actionLaw (ρ : History M) : ∑ a, σ.actionLaw ρ a = 1 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional A)]
  exact PMF.tsum_coe _

/-- Let the functions `V k` on the states vanish on `T`. Suppose that for each `k < n`, after every
history `ρ` that ends outside `T` and for every action to which `σ` then gives positive probability,
`V k` at the last state of `ρ` is at most the cost of the step plus the expectation of `V (k + 1)`
at the next state. Weight the paths by a function `G` of their first `m` steps. Then the weighted
expectation of `V 0` at the state at time `m`, on the paths that avoid `T` up to time `m`, is at
most the sum of two terms: the weighted expected costs of the steps at the times `m + i` with
`i < n`, each on the paths that avoid `T` up to time `m + i`; and the weighted expectation of `V n`
at the state at time `m + n`, on the paths that avoid `T` up to time `m + n`. -/
private theorem le_iterate (m : ℕ) (G : History M → ℝ≥0∞) (c : S → A → ℝ≥0∞) (n : ℕ)
    (V : ℕ → S → ℝ≥0∞) (hT : ∀ k, ∀ t ∈ T, V k t = 0)
    (h : ∀ k < n, ∀ ρ : History M, ρ.last ∉ T → ∀ a, σ.actionLaw ρ a ≠ 0 →
      V k ρ.last ≤ c ρ.last a + ∑ t, weight M ρ.last a t * V (k + 1) t) :
    ∫⁻ x, ind T m x * G (hist x m) * V 0 (x.states m) ∂L.μ σ s ≤
      ∑ i ∈ Finset.range n, ∫⁻ x, ind T (m + i) x * G (hist x m) *
        c (x.states (m + i)) (x.actions (m + i)) ∂L.μ σ s +
      ∫⁻ x, ind T (m + n) x * G (hist x m) * V n (x.states (m + n)) ∂L.μ σ s := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ih fun k hk ↦ h k (hk.trans n.lt_succ_self)).trans ?_
    rw [Finset.sum_range_succ, add_assoc]
    refine add_le_add_right ?_ _
    have := step_eq (s := s) L σ T (m + n) (fun ρ ↦ G (ρ.prefix m)) c (V (n + 1)) (hT _)
    simp only [hist_prefix] at this
    rw [← add_assoc, this]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x.states (m + n) ∈ T
    · simp [hT n _ hx]
    refine mul_le_mul_right ?_ _
    calc V n (x.states (m + n)) = ∑ a, σ.actionLaw (hist x (m + n)) a * V n (x.states (m + n)) := by
          rw [← Finset.sum_mul, sum_actionLaw, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ ↦ by
          by_cases ha : σ.actionLaw (hist x (m + n)) a = 0
          · simp [ha]
          · have := h n n.lt_succ_self (hist x (m + n)) (by rwa [hist_last]) a ha
            rw [hist_last] at this
            exact mul_le_mul_right this _

/-- Let the functions `V k` on the states vanish on `T`. Suppose that for each `k < n`, after every
history `ρ` that ends outside `T` and for every action to which `σ` then gives positive probability,
`V k` at the last state of `ρ` is at least the cost of the step plus the expectation of `V (k + 1)`
at the next state. Then `V 0` at the starting state `s` is at least the expected cost of the first
`n` steps, where costs stop at the first visit to `T`, plus the expectation of `V n` at the state at
time `n` on the paths that avoid `T` up to time `n`. -/
private theorem iterate_le (c : S → A → ℝ≥0∞) (n : ℕ)
    (V : ℕ → S → ℝ≥0∞) (hT : ∀ k, ∀ t ∈ T, V k t = 0)
    (h : ∀ k < n, ∀ ρ : History M, ρ.last ∉ T → ∀ a, σ.actionLaw ρ a ≠ 0 →
      c ρ.last a + ∑ t, weight M ρ.last a t * V (k + 1) t ≤ V k ρ.last) :
    partialCost (s := s) L σ T c n + ∫⁻ x, ind T n x * V n (x.states n) ∂L.μ σ s ≤ V 0 s := by
  have := L.isProbabilityMeasure σ s
  induction n with
  | zero =>
    simp only [partialCost, Finset.range_zero, Finset.sum_empty, zero_add]
    calc ∫⁻ x, ind T 0 x * V 0 (x.states 0) ∂L.μ σ s ≤ ∫⁻ _, V 0 s ∂L.μ σ s :=
          lintegral_mono fun x ↦ by
            rw [x.starts]
            exact mul_le_of_le_one_left' (ind_le_one T 0 x)
      _ = V 0 s := by simp
  | succ n ih =>
    refine le_trans ?_ (ih fun k hk ↦ h k (hk.trans n.lt_succ_self))
    rw [partialCost, Finset.sum_range_succ, add_assoc]
    refine add_le_add_right ?_ _
    have := step_eq (s := s) L σ T n (fun _ ↦ 1) c (V (n + 1)) (hT _)
    simp only [mul_one] at this
    rw [this]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x.states n ∈ T
    · have : ind T n x = 0 := ite_eq_right fun H ↦ H n le_rfl hx
      simp [this]
    refine mul_le_mul_right ?_ _
    calc _ ≤ ∑ a, σ.actionLaw (hist x n) a * V n (x.states n) := Finset.sum_le_sum fun a _ ↦ by
          by_cases ha : σ.actionLaw (hist x n) a = 0
          · simp [ha]
          · have := h n n.lt_succ_self (hist x n) (by rwa [hist_last]) a ha
            rw [hist_last] at this
            exact mul_le_mul_right this _
      _ = V n (x.states n) := by rw [← Finset.sum_mul, sum_actionLaw, one_mul]

/-- The case `m = 0` and `G = 1` of `le_iterate`: under its hypotheses, `V 0` at the starting state
`s` is at most the expected cost of the first `n` steps, where costs stop at the first visit to `T`,
plus the expectation of `V n` at the state at time `n` on the paths that avoid `T` up to that
time. -/
private theorem le_partialCost_add (c : S → A → ℝ≥0∞) (n : ℕ)
    (V : ℕ → S → ℝ≥0∞) (hT : ∀ k, ∀ t ∈ T, V k t = 0)
    (h : ∀ k < n, ∀ ρ : History M, ρ.last ∉ T → ∀ a, σ.actionLaw ρ a ≠ 0 →
      V k ρ.last ≤ c ρ.last a + ∑ t, weight M ρ.last a t * V (k + 1) t) :
    V 0 s ≤ partialCost (s := s) L σ T c n + ∫⁻ x, ind T n x * V n (x.states n) ∂L.μ σ s := by
  have := L.isProbabilityMeasure σ s
  by_cases hs : s ∈ T
  · simp [hT 0 s hs]
  have key := le_iterate (s := s) L σ T 0 (fun _ ↦ 1) c n V hT h
  simp only [mul_one, zero_add] at key
  refine le_trans (le_of_eq ?_) key
  have : ∀ x : InfinitePath M s, ind T 0 x * V 0 (x.states 0) = V 0 s := fun x ↦ by
    have : ind T 0 x = 1 := ite_eq_left fun i hi ↦ by rw [Nat.le_zero.1 hi, x.starts]; exact hs
    rw [this, x.starts, one_mul]
  simp [this]

/-! ### The cumulative reward and its expectation -/

open scoped Classical in
/-- **Cumulative reward to reach a target.** Let $M$ be a Markov decision process with finite sets
$S$ of states and $A$ of actions, $r = (r_{\mathrm{state}}, r_{\mathrm{action}})$ a reward structure
for $M$ with values in the nonnegative reals, and $T \subseteq S$ a set of target states. For an
infinite path $\pi = s_0 a_0 s_1 a_1 \cdots$ of $M$, the cumulative reward $F^T_r(\pi)$ is $\infty$
if $s_i \notin T$ for every $i$, and otherwise
$$F^T_r(\pi) = \sum_{i=0}^{k-1} \bigl(r_{\mathrm{state}}(s_i) +
  r_{\mathrm{action}}(s_i, a_i)\bigr), \qquad k = \min\{j \mid s_j \in T\}.$$
It is $0$ if $s_0 \in T$, and it is $\infty$ on a path that avoids $T$ even when all its rewards are
$0$.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for
probabilistic systems* (§5.3)][forejt2011automated] (not read; unverified). -/
@[expose] noncomputable def cumulativeReward (r : RewardStructure M) (T : Set S)
    (π : InfinitePath M s) : ℝ≥0∞ :=
  if ∃ k, π.states k ∈ T then
    ∑ i ∈ Finset.range (sInf {k | π.states k ∈ T}),
      ((r.state (π.states i) : ℝ≥0∞) + r.action (π.states i, π.actions i))
  else ∞

/-- **Expected cumulative reward under an adversary.** Let $\mu$ be the path law of a Markov
decision process with finite sets of states and actions, $\sigma$ an adversary, $s$ a state, $r$ a
reward structure and $T$ a set of target states. The expected cumulative reward to reach $T$ is
$E^\sigma_s(F^T_r) = \int F^T_r \, d\mu_{\sigma,s} \in [0, \infty]$, where, for an infinite path
from $s$, $F^T_r$ is the sum of the state and action rewards before the first visit to $T$, and
$\infty$ if the path never visits $T$. The integrand is measurable by
`measurable_cumulativeReward`.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for
probabilistic systems* (§5.3)][forejt2011automated] (not read; unverified). -/
@[expose] noncomputable def expectedReward (L : PathLaw M) (σ : Adversary M) (s : S)
    (r : RewardStructure M) (T : Set S) : ℝ≥0∞ :=
  ∫⁻ π, cumulativeReward r T π ∂L.μ σ s

/-- **Minimum expected cumulative reward.** Let $M$ be a Markov decision process with finite sets
of states and actions, $r$ a reward structure for $M$, $T$ a set of target states and $s$ a state.
For an adversary $\sigma$ let $E^\sigma_s(F^T_r) \in [0, \infty]$ be the expectation, over the
infinite paths from $s$ under $\sigma$, of the cumulative reward $F^T_r$: the sum of the state and
action rewards before the first visit to $T$, and $\infty$ on the paths that never visit $T$.
The minimum expected cumulative reward is the infimum
$E^{\min}_s(F^T_r) = \inf_\sigma E^\sigma_s(F^T_r)$ over all adversaries $\sigma$, which may be
randomized and depend on the history.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for
probabilistic systems* (§5.3)][forejt2011automated] (not read; unverified). -/
@[expose] noncomputable def minExpectedReward (L : PathLaw M) (s : S)
    (r : RewardStructure M) (T : Set S) : ℝ≥0∞ :=
  ⨅ σ : Adversary M, expectedReward L σ s r T

/-- **Maximum expected cumulative reward.** Let $M$ be a Markov decision process with finite sets
of states and actions, $r$ a reward structure for $M$, $T$ a set of target states and $s$ a state.
For an adversary $\sigma$ let $E^\sigma_s(F^T_r) \in [0, \infty]$ be the expectation, over the
infinite paths from $s$ under $\sigma$, of the cumulative reward $F^T_r$: the sum of the state and
action rewards before the first visit to $T$, and $\infty$ on the paths that never visit $T$.
The maximum expected cumulative reward is the supremum
$E^{\max}_s(F^T_r) = \sup_\sigma E^\sigma_s(F^T_r)$ over all adversaries $\sigma$, which may be
randomized and depend on the history.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for
probabilistic systems* (§5.3)][forejt2011automated] (not read; unverified). -/
@[expose] noncomputable def maxExpectedReward (L : PathLaw M) (s : S)
    (r : RewardStructure M) (T : Set S) : ℝ≥0∞ :=
  ⨆ σ : Adversary M, expectedReward L σ s r T

variable (r : RewardStructure M)

private noncomputable def cost (r : RewardStructure M) (u : S) (a : A) : ℝ≥0∞ :=
  (r.state u : ℝ≥0∞) + r.action (u, a)

private theorem cumulativeReward_of_never {x : InfinitePath M s} (h : ∀ k, x.states k ∉ T) :
    cumulativeReward r T x = ∞ := by
  rw [cumulativeReward, ite_eq_right (by simpa using h)]

private theorem cumulativeReward_of_reach {x : InfinitePath M s} (h : ∃ k, x.states k ∈ T) :
    cumulativeReward r T x = ∑' i, ind T i x * cost r (x.states i) (x.actions i) := by
  rw [cumulativeReward, ite_eq_left h, tsum_eq_sum (s := Finset.range (sInf {k | x.states k ∈ T}))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have : ind T i x = 1 := ite_eq_left fun j (hj : j ≤ i) (hjT : x.states j ∈ T) ↦
      Nat.notMem_of_lt_sInf (hj.trans_lt (Finset.mem_range.1 hi)) hjT
    rw [this, one_mul, cost]
  · intro i hi
    have : ind T i x = 0 := ite_eq_right fun H ↦
      H _ (not_lt.1 fun h' ↦ hi (Finset.mem_range.2 h'))
        (Nat.sInf_mem (s := {k | x.states k ∈ T}) h)
    rw [this, zero_mul]

private theorem measurable_cost_term (c : S → A → ℝ≥0∞) (i : ℕ) :
    Measurable fun x : InfinitePath M s ↦ ind T i x * c (x.states i) (x.actions i) := by
  simpa only [indH_hist, hist_last] using
    measurable_step (s := s) (M := M) i fun ρ a _ ↦ indH T i ρ * c ρ.last a

private theorem measurableSet_never :
    MeasurableSet {x : InfinitePath M s | ∀ k, x.states k ∉ T} := by
  simp only [Set.ofPred_forall]
  exact .iInter fun i ↦ measurableSet_setOfPred.2 (measurable_states i (· ∉ T))

/-- **Measurability of the cumulative reward.** For a reward structure $r$ and a target set $T$ of a
Markov decision process with finite sets of states and actions, the cumulative reward $F^T_r$ is a
measurable function on the infinite paths from a state, for the σ-algebra generated by the
cylinders of histories.

The proof is given here. -/
theorem measurable_cumulativeReward :
    Measurable (cumulativeReward r T : InfinitePath M s → ℝ≥0∞) := by
  classical
  have : (cumulativeReward r T : InfinitePath M s → ℝ≥0∞) = fun x ↦
      if x ∈ {x : InfinitePath M s | ∀ k, x.states k ∉ T} then ∞ else
        ∑' i, ind T i x * cost r (x.states i) (x.actions i) := by
    funext x
    split_ifs with h
    · exact cumulativeReward_of_never T r h
    · exact cumulativeReward_of_reach T r (by simpa using h)
  rw [this]
  exact .ite (measurableSet_never T) measurable_const
    (by
      simp only [ENNReal.tsum_eq_iSup_nat]
      exact .iSup fun n ↦ Finset.measurable_sum _ fun i _ ↦ measurable_cost_term T (cost r) i)

private theorem partialCost_le_expectedReward (n : ℕ) :
    partialCost (s := s) L σ T (cost r) n ≤ expectedReward L σ s r T := by
  rw [partialCost, ← lintegral_finsetSum _ fun i _ ↦ measurable_cost_term T (cost r) i]
  refine lintegral_mono fun x ↦ ?_
  by_cases h : ∃ k, x.states k ∈ T
  · rw [cumulativeReward_of_reach T r h]
    exact sum_le_tsum _
  · rw [cumulativeReward_of_never T r (by simpa using h)]
    exact le_top

private theorem expectedReward_eq_iSup
    (h : L.μ σ s {x | ∀ k, x.states k ∉ T} = 0) :
    expectedReward L σ s r T = ⨆ n, partialCost (s := s) L σ T (cost r) n := by
  simp only [partialCost]
  rw [← ENNReal.tsum_eq_iSup_nat, ← lintegral_tsum fun i ↦
    (measurable_cost_term T (cost r) i).aemeasurable, expectedReward]
  refine lintegral_congr_ae ?_
  have : ∀ᵐ x ∂L.μ σ s, ¬ ∀ k, x.states k ∉ T := measure_eq_zero_iff_ae_notMem.1 h
  filter_upwards [this] with x hx
  exact cumulativeReward_of_reach T r (by simpa using hx)

private theorem expectedReward_eq_top
    (h : L.μ σ s {x | ∀ k, x.states k ∉ T} ≠ 0) : expectedReward L σ s r T = ∞ := by
  refine top_unique ?_
  calc ∞ = ∫⁻ _ in {x : InfinitePath M s | ∀ k, x.states k ∉ T}, ∞ ∂L.μ σ s := by
        rw [setLIntegral_const, ENNReal.top_mul h]
    _ = ∫⁻ x in {x : InfinitePath M s | ∀ k, x.states k ∉ T}, cumulativeReward r T x ∂L.μ σ s :=
        setLIntegral_congr_fun (measurableSet_never T) fun x hx ↦
          (cumulativeReward_of_never T r hx).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

private theorem survival_anti : Antitone (survival (s := s) L σ T) := fun _ _ h ↦
  measure_mono fun _ hx i hi ↦ hx i (hi.trans h)

private theorem never_le_survival (n : ℕ) :
    L.μ σ s {x | ∀ k, x.states k ∉ T} ≤ survival (s := s) L σ T n :=
  measure_mono fun _ hx i _ ↦ hx i

private theorem tendsto_survival :
    Tendsto (survival (s := s) L σ T) atTop (𝓝 (L.μ σ s {x | ∀ k, x.states k ∉ T})) := by
  have := L.isProbabilityMeasure σ s
  have h : {x : InfinitePath M s | ∀ k, x.states k ∉ T} =
      ⋂ n, {x | ∀ i ≤ n, x.states i ∉ T} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun H _ i _ ↦ H i, fun H k ↦ H k k le_rfl⟩
  rw [h]
  exact tendsto_measure_iInter_atTop (fun n ↦ (measurableSet_avoid T n).nullMeasurableSet)
    (fun _ _ h x hx i hi ↦ hx i (hi.trans h)) ⟨0, measure_ne_top _ _⟩

private theorem prob_reach_lt_one_iff :
    L.μ σ s {x | ∃ k, x.states k ∈ T} < 1 ↔ L.μ σ s {x | ∀ k, x.states k ∉ T} ≠ 0 := by
  have := L.isProbabilityMeasure σ s
  have h : {x : InfinitePath M s | ∃ k, x.states k ∈ T} = {x | ∀ k, x.states k ∉ T}ᶜ := by
    ext x
    simp
  rw [h, prob_le_one.lt_iff_ne, Ne, prob_compl_eq_one_iff (measurableSet_never T)]

/-! ### One-step operators -/

private noncomputable def next (M : MDP S A AP) (c : S → A → ℝ≥0∞) (v : S → ℝ≥0∞) (u : S) (a : A) :
    ℝ≥0∞ :=
  c u a + ∑ t, weight M u a t * v t

open scoped Classical in
private noncomputable def acts (M : MDP S A AP) (u : S) : Finset A := {a | Enabled M u a}

private theorem mem_acts {u : S} {a : A} : a ∈ acts M u ↔ Enabled M u a := by simp [acts]

private theorem acts_nonempty (M : MDP S A AP) (u : S) : (acts M u).Nonempty :=
  (M.no_deadlocks u).imp fun _ h ↦ mem_acts.2 h

open scoped Classical in
private noncomputable def minOp (M : MDP S A AP) (T : Set S) (c : S → A → ℝ≥0∞) (v : S → ℝ≥0∞)
    (u : S) : ℝ≥0∞ :=
  if u ∈ T then 0 else (acts M u).inf' (acts_nonempty M u) (next M c v u)

open scoped Classical in
private noncomputable def maxOp (M : MDP S A AP) (T : Set S) (c : S → A → ℝ≥0∞) (v : S → ℝ≥0∞)
    (u : S) : ℝ≥0∞ :=
  if u ∈ T then 0 else (acts M u).sup' (acts_nonempty M u) (next M c v u)

private theorem next_mono {c c' : S → A → ℝ≥0∞} (hc : c ≤ c') {v w : S → ℝ≥0∞} (h : v ≤ w)
    (u : S) (a : A) : next M c v u a ≤ next M c' w u a :=
  add_le_add (hc u a) (Finset.sum_le_sum fun t _ ↦ mul_le_mul_right (h t) _)

private theorem minOp_mono {c c' : S → A → ℝ≥0∞} (hc : c ≤ c') {v w : S → ℝ≥0∞} (h : v ≤ w) :
    minOp M T c v ≤ minOp M T c' w := fun u ↦ by
  unfold minOp
  split_ifs
  · exact le_rfl
  · exact Finset.inf'_mono_fun fun a _ ↦ next_mono hc h u a

private theorem maxOp_mono {c c' : S → A → ℝ≥0∞} (hc : c ≤ c') {v w : S → ℝ≥0∞} (h : v ≤ w) :
    maxOp M T c v ≤ maxOp M T c' w := fun u ↦ by
  unfold maxOp
  split_ifs
  · exact le_rfl
  · exact Finset.sup'_mono_fun fun a _ ↦ next_mono hc h u a

private theorem tendsto_next (c : S → A → ℝ≥0∞) {f : ℕ → S → ℝ≥0∞} {v : S → ℝ≥0∞}
    (h : Tendsto f atTop (𝓝 v)) (u : S) (a : A) :
    Tendsto (fun n ↦ next M c (f n) u a) atTop (𝓝 (next M c v u a)) :=
  tendsto_const_nhds.add (tendsto_finsetSum _ fun t _ ↦
    ENNReal.Tendsto.const_mul (tendsto_pi_nhds.1 h t) (.inr (weight_ne_top u a t)))

private theorem tendsto_minOp (c : S → A → ℝ≥0∞) {f : ℕ → S → ℝ≥0∞} {v : S → ℝ≥0∞}
    (h : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun n ↦ minOp M T c (f n)) atTop (𝓝 (minOp M T c v)) := by
  refine tendsto_pi_nhds.2 fun u ↦ ?_
  unfold minOp
  split_ifs
  · exact tendsto_const_nhds
  · exact .finset_inf'_nhds_apply _ fun a _ ↦ tendsto_next c h u a

private theorem tendsto_maxOp (c : S → A → ℝ≥0∞) {f : ℕ → S → ℝ≥0∞} {v : S → ℝ≥0∞}
    (h : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun n ↦ maxOp M T c (f n)) atTop (𝓝 (maxOp M T c v)) := by
  refine tendsto_pi_nhds.2 fun u ↦ ?_
  unfold maxOp
  split_ifs
  · exact tendsto_const_nhds
  · exact .finset_sup'_nhds_apply _ fun a _ ↦ tendsto_next c h u a

omit [Fintype S] in
private theorem fixed_of_tendsto {F : (S → ℝ≥0∞) → S → ℝ≥0∞} {f₀ v : S → ℝ≥0∞}
    (hv : Tendsto (fun n ↦ F^[n] f₀) atTop (𝓝 v))
    (hF : Tendsto (fun n ↦ F (F^[n] f₀)) atTop (𝓝 (F v))) : F v = v := by
  refine tendsto_nhds_unique hF ?_
  have := (tendsto_add_atTop_iff_nat 1).2 hv
  simpa only [Function.iterate_succ_apply'] using this

/-- Let `a` be a nondecreasing sequence of finite values in `[0, ∞]`, `K` in `[0, ∞]` and `N` a
natural number, with `a (n + N) ≤ K + a n / 2` for every `n`. Then `a n ≤ 2 * K` for every `n`. This
is a finite bound only if `K` is finite. -/
private theorem le_two_mul_of_half {a : ℕ → ℝ≥0∞} (hmono : Monotone a) (hfin : ∀ n, a n ≠ ∞)
    {K : ℝ≥0∞} {N : ℕ} (h : ∀ n, a (n + N) ≤ K + a n / 2) (n : ℕ) : a n ≤ 2 * K := by
  have h1 : a n / 2 + a n / 2 ≤ K + a n / 2 := by
    rw [ENNReal.add_halves]
    exact (hmono (Nat.le_add_right n N)).trans (h n)
  have h2 : a n / 2 ≤ K :=
    (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top (hfin n) two_ne_zero)).1 h1
  calc a n = a n / 2 + a n / 2 := (ENNReal.add_halves _).symm
    _ ≤ K + K := add_le_add h2 h2
    _ = 2 * K := (two_mul K).symm

/-! ### The minimum -/

private theorem minOp_of_mem (c : S → A → ℝ≥0∞) (v : S → ℝ≥0∞) {u : S} (h : u ∈ T) :
    minOp M T c v u = 0 := ite_eq_left h

private theorem maxOp_of_mem (c : S → A → ℝ≥0∞) (v : S → ℝ≥0∞) {u : S} (h : u ∈ T) :
    maxOp M T c v u = 0 := ite_eq_left h

private theorem minOp_le (c : S → A → ℝ≥0∞) (v : S → ℝ≥0∞) (u : S) {a : A} (ha : Enabled M u a) :
    minOp M T c v u ≤ next M c v u a := by
  unfold minOp
  split_ifs
  · exact zero_le
  · exact Finset.inf'_le _ (mem_acts.2 ha)

private theorem le_maxOp (c : S → A → ℝ≥0∞) (v : S → ℝ≥0∞) {u : S} (hu : u ∉ T) {a : A}
    (ha : Enabled M u a) : next M c v u a ≤ maxOp M T c v u := by
  rw [maxOp, ite_eq_right hu]
  exact Finset.le_sup' _ (mem_acts.2 ha)

private theorem exists_minOp_eq (c : S → A → ℝ≥0∞) (v : S → ℝ≥0∞) {u : S} (hu : u ∉ T) :
    ∃ a, Enabled M u a ∧ minOp M T c v u = next M c v u a := by
  obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_inf' (acts_nonempty M u) (next M c v u)
  exact ⟨a, mem_acts.1 ha, by rw [minOp, ite_eq_right hu, h]⟩

private theorem exists_maxOp_eq (c : S → A → ℝ≥0∞) (v : S → ℝ≥0∞) {u : S} (hu : u ∉ T) :
    ∃ a, Enabled M u a ∧ maxOp M T c v u = next M c v u a := by
  obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup' (acts_nonempty M u) (next M c v u)
  exact ⟨a, mem_acts.1 ha, by rw [maxOp, ite_eq_right hu, h]⟩

/-- For a choice `d u` of an enabled action in each state `u`, the adversary that takes `d u` after
every history that ends in `u`. -/
private noncomputable def detAdversary (d : S → A) (hd : ∀ u, Enabled M u (d u)) : Adversary M where
  actionLaw ρ := PMF.pure (d ρ.last)
  admissible ρ a ha := by
    by_cases h : a = d ρ.last
    · exact h ▸ hd ρ.last
    · simp [PMF.pure_apply, h] at ha

private theorem detAdversary_deterministic (d : S → A) (hd : ∀ u, Enabled M u (d u)) :
    (detAdversary d hd).Deterministic := fun ρ ↦ ⟨d ρ.last, rfl⟩

private theorem detAdversary_memoryless (d : S → A) (hd : ∀ u, Enabled M u (d u)) :
    (detAdversary d hd).Memoryless := fun ρ η h ↦ by
  simp only [detAdversary, h]

private theorem eq_of_detAdversary {d : S → A} {hd : ∀ u, Enabled M u (d u)} {ρ : History M} {a : A}
    (h : (detAdversary d hd).actionLaw ρ a ≠ 0) : a = d ρ.last := by
  by_contra hne
  exact h (by simp [detAdversary, PMF.pure_apply, hne])

omit [Fintype S] in
private theorem iterate_zero_of_mem {F : (S → ℝ≥0∞) → S → ℝ≥0∞} {f₀ : S → ℝ≥0∞} {u : S}
    (h₀ : f₀ u = 0) (hF : ∀ v, F v u = 0) (n : ℕ) : F^[n] f₀ u = 0 := by
  cases n with
  | zero => exact h₀
  | succ n => rw [Function.iterate_succ_apply', hF]

private theorem iterate_ne_top {c : S → A → ℝ≥0∞} (hc : ∀ u a, c u a ≠ ∞)
    {F : (S → ℝ≥0∞) → S → ℝ≥0∞} (hF : ∀ v u, F v u = 0 ∨ ∃ a, F v u ≤ next M c v u a) (n : ℕ)
    (u : S) : F^[n] 0 u ≠ ∞ := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases hF (F^[n] 0) u with h | ⟨a, h⟩
    · simp [h]
    · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hc u a, ?_⟩) h
      exact ENNReal.sum_ne_top.2 fun t _ ↦ ENNReal.mul_ne_top (weight_ne_top u a t) (ih t)

/-- Suppose that the adversary `σ` reaches `T` from `s` almost surely and that the costs of all
steps are at most a finite constant `C`. Then there is a finite `B` such that, for every time `m`,
almost every path from `s` that avoids `T` up to time `m` is at time `m` in a state where all
iterates from zero of the minimal one-step operator `minOp M T c` are at most `B`. -/
private theorem exists_bound (hr : L.μ σ s {x | ∀ k, x.states k ∉ T} = 0) (c : S → A → ℝ≥0∞)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hc : ∀ u a, c u a ≤ C) :
    ∃ B ≠ ∞, ∀ m, ∀ᵐ x ∂L.μ σ s, ∀ k, ind T m x * (minOp M T c)^[k] 0 (x.states m) ≤ B := by
  classical
  have := L.isProbabilityMeasure σ s
  let f : ℕ → S → ℝ≥0∞ := fun k ↦ (minOp M T c)^[k] 0
  have hfmono : Monotone f :=
    (show Monotone (minOp M T c) from fun _ _ h ↦ minOp_mono T le_rfl h).monotone_iterate_of_le_map
      fun _ ↦ zero_le
  have hf0 (k : ℕ) (t : S) (ht : t ∈ T) : f k t = 0 :=
    iterate_zero_of_mem (F := minOp M T c) (f₀ := 0) rfl (fun v ↦ minOp_of_mem T c v ht) k
  have hftop (k : ℕ) (u : S) : f k u ≠ ∞ :=
    iterate_ne_top (M := M) (c := c) (fun u a ↦ ne_top_of_le_ne_top hC (hc u a))
      (fun v u ↦ .inr ((M.no_deadlocks u).imp fun _ h ↦ minOp_le T c v u h)) k u
  -- The event of avoiding `T` up to time `m` and being in `u` then.
  let E : ℕ → S → Set (InfinitePath M s) := fun m u ↦
    {x | (∀ i ≤ m, x.states i ∉ T) ∧ x.states m = u}
  let U : Finset S := {u | ∃ m, L.μ σ s (E m u) ≠ 0}
  have hU (m : ℕ) : ∀ᵐ x ∂L.μ σ s, (∀ i ≤ m, x.states i ∉ T) → x.states m ∈ U := by
    have : ∀ᵐ x ∂L.μ σ s, ∀ u, u ∉ U → x ∉ E m u := by
      refine ae_all_iff.2 fun u ↦ ?_
      by_cases hu : u ∈ U
      · exact .of_forall fun _ h ↦ absurd hu h
      · have h0 : L.μ σ s (E m u) = 0 := by
          by_contra h
          exact hu (Finset.mem_filter.2 ⟨Finset.mem_univ _, m, h⟩)
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _ using hx
    filter_upwards [this] with x hx hav
    by_contra hu
    exact hx _ hu ⟨hav, rfl⟩
  choose! m hm using fun u (hu : u ∈ U) ↦ (Finset.mem_filter.1 hu).2
  -- A horizon after which each of these events has lost half of its probability.
  obtain ⟨N, hN⟩ : ∃ N, ∀ u ∈ U, survival (s := s) L σ T N ≤ L.μ σ s (E (m u) u) / 2 := by
    have ht := tendsto_survival (s := s) L σ T
    rw [hr] at ht
    exact ((Finset.eventually_all U).2 fun u hu ↦
      ht.eventually_le_const (ENNReal.half_pos (hm u hu))).exists
  let a : ℕ → ℝ≥0∞ := fun k ↦ U.sup (f k)
  have ha : ∀ k, a k ≤ 2 * (N * C) := by
    refine le_two_mul_of_half (N := N) (fun i j h ↦ Finset.sup_mono_fun fun u _ ↦ hfmono h u)
      (fun k ↦ ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun u _ ↦
        (hftop k u).lt_top).ne) fun k ↦ Finset.sup_le fun u hu ↦ ?_
    set q := L.μ σ s (E (m u) u) with hq
    have hq0 : q ≠ 0 := hm u hu
    have hqt : q ≠ ∞ := measure_ne_top _ _
    let G : History M → ℝ≥0∞ := fun ρ ↦ if ρ.last = u then 1 else 0
    have hE : MeasurableSet (E (m u) u) :=
      (measurableSet_avoid T (m u)).inter
        (measurableSet_setOfPred.2 (measurable_states (m u) (· = u)))
    have hindE (x : InfinitePath M s) :
        ind T (m u) x * G (hist x (m u)) = (E (m u) u).indicator 1 x := by
      by_cases h1 : ∀ i ≤ m u, x.states i ∉ T <;> by_cases h2 : x.states (m u) = u <;>
        simp [ind, G, E, hist_last, h1, h2, Set.indicator]
    have key := le_iterate (s := s) L σ T (m u) G c N (fun j ↦ f (k + (N - j)))
      (fun j t ht ↦ hf0 _ t ht) fun j hj ρ _ b hb ↦ by
        have : k + (N - j) = k + (N - (j + 1)) + 1 := by omega
        simp only [f, this]
        rw [Function.iterate_succ_apply']
        exact minOp_le T c _ _ (σ.admissible ρ b (pos_iff_ne_zero.2 hb))
    have hleft : ∫⁻ x, ind T (m u) x * G (hist x (m u)) *
        f (k + (N - 0)) (x.states (m u)) ∂L.μ σ s = f (k + N) u * q := by
      have : ∀ x : InfinitePath M s, ind T (m u) x * G (hist x (m u)) *
          f (k + (N - 0)) (x.states (m u)) = f (k + N) u * (E (m u) u).indicator 1 x := fun x ↦ by
        rw [hindE]
        by_cases hx : x ∈ E (m u) u
        · simp [hx, hx.2]
        · simp [hx]
      simp_rw [this]
      rw [lintegral_const_mul _ (measurable_one.indicator hE), lintegral_indicator_one hE]
    have hcost : ∀ i ∈ Finset.range N, ∫⁻ x, ind T (m u + i) x * G (hist x (m u)) *
        c (x.states (m u + i)) (x.actions (m u + i)) ∂L.μ σ s ≤ C * q := fun i _ ↦ by
      calc _ ≤ ∫⁻ x, C * (E (m u) u).indicator 1 x ∂L.μ σ s := lintegral_mono fun x ↦ by
            rw [← hindE, mul_comm C]
            exact mul_le_mul' (mul_le_mul_left (ind_anti T (Nat.le_add_right _ _) x) _) (hc _ _)
        _ = _ := by rw [lintegral_const_mul _ (measurable_one.indicator hE),
            lintegral_indicator_one hE]
    have hlast : ∫⁻ x, ind T (m u + N) x * G (hist x (m u)) *
        f (k + (N - N)) (x.states (m u + N)) ∂L.μ σ s ≤ a k * (q / 2) := by
      calc _ ≤ ∫⁻ x, a k * ind T (m u + N) x ∂L.μ σ s := by
            refine lintegral_mono_ae ?_
            filter_upwards [hU (m u + N)] with x hx
            rw [Nat.sub_self, add_zero]
            by_cases h1 : ∀ i ≤ m u + N, x.states i ∉ T
            · have h2 : f k (x.states (m u + N)) ≤ a k := Finset.le_sup (hx h1)
              have h3 : G (hist x (m u)) ≤ 1 := by
                simp only [G]
                split_ifs <;> simp
              calc _ ≤ ind T (m u + N) x * 1 * a k := by gcongr
                _ = _ := by ring
            · have : ind T (m u + N) x = 0 := ite_eq_right h1
              simp [this]
        _ = a k * survival (s := s) L σ T (m u + N) := by
            rw [lintegral_const_mul _ (measurable_ind T _), lintegral_ind]
        _ ≤ _ := by
            gcongr
            exact (survival_anti L σ T (Nat.le_add_left N (m u))).trans (hN u hu)
    have h1 : f (k + N) u * q ≤ (N * C + a k / 2) * q := by
      calc _ = _ := hleft.symm
        _ ≤ _ := key
        _ ≤ N * (C * q) + a k * (q / 2) :=
          add_le_add ((Finset.sum_le_card_nsmul _ _ _ hcost).trans (by simp)) hlast
        _ = _ := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
          ring
    exact (ENNReal.mul_le_mul_iff_left hq0 hqt).1 h1
  refine ⟨2 * (N * C), by finiteness, fun j ↦ ?_⟩
  filter_upwards [hU j] with x hx k
  by_cases h1 : ∀ i ≤ j, x.states i ∉ T
  · exact (mul_le_of_le_one_left' (ind_le_one T j x)).trans
      ((Finset.le_sup (f := f k) (hx h1)).trans (ha k))
  · have : ind T j x = 0 := ite_eq_right h1
    simp [this]

private theorem exists_cost_le : ∃ C ≠ ∞, ∀ u a, cost r u a ≤ C := by
  refine ⟨∑ u, ∑ a, cost r u a, ?_, fun u a ↦ ?_⟩
  · exact ENNReal.sum_ne_top.2 fun u _ ↦ ENNReal.sum_ne_top.2 fun a _ ↦
      ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩
  · exact (Finset.single_le_sum (f := cost r u) (fun _ _ ↦ zero_le) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun u ↦ ∑ a, cost r u a) (fun _ _ ↦ zero_le) (Finset.mem_univ u))

/-- The supremum over `n` of the finite-horizon Bellman iterates: the `n`-th is the `n`-th iterate
from zero of the minimal one-step operator, for the rewards of `r` with an extra cost `ε` per step.
That operator sends a function `v` to the function
that is zero on `T` and, at a state outside `T`, is the minimum over the enabled actions of the cost
of the step plus the expectation of `v` at the next state. It is not claimed here to be a minimum
expected cost to reach `T`. -/
private noncomputable def minValue (r : RewardStructure M) (T : Set S) (ε : ℝ≥0∞) (u : S) :
    ℝ≥0∞ :=
  ⨆ n, (minOp M T fun u a ↦ cost r u a + ε)^[n] 0 u

private theorem minOp_minValue (ε : ℝ≥0∞) :
    minOp M T (fun u a ↦ cost r u a + ε) (minValue r T ε) = minValue r T ε := by
  have hmono : Monotone fun n ↦ (minOp M T fun u a ↦ cost r u a + ε)^[n] 0 :=
    (show Monotone (minOp M T fun u a ↦ cost r u a + ε) from
      fun _ _ h ↦ minOp_mono T le_rfl h).monotone_iterate_of_le_map fun _ ↦ zero_le
  have ht : Tendsto (fun n ↦ (minOp M T fun u a ↦ cost r u a + ε)^[n] 0) atTop
      (𝓝 (minValue r T ε)) :=
    tendsto_pi_nhds.2 fun u ↦ tendsto_atTop_iSup fun _ _ h ↦ hmono h u
  exact fixed_of_tendsto ht (tendsto_minOp T _ ht)

private theorem minValue_of_mem (ε : ℝ≥0∞) {u : S} (h : u ∈ T) : minValue r T ε u = 0 := by
  rw [← minOp_minValue, minOp_of_mem T _ _ h]

/-- For every extra cost `ε > 0`, possibly infinite, there is a choice of an enabled action in each
state whose deterministic memoryless adversary has, for every path law and from every state,
expected cumulative reward to reach `T` at most `minValue r T ε`. -/
private theorem exists_policy_le {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (d : S → A) (hd : ∀ u, Enabled M u (d u)), ∀ (L : PathLaw M) (s : S),
      expectedReward L (detAdversary d hd) s r T ≤ minValue r T ε s := by
  have : ∀ u, ∃ a, Enabled M u a ∧ (u ∉ T →
      minValue r T ε u = next M (fun u a ↦ cost r u a + ε) (minValue r T ε) u a) := fun u ↦ by
    by_cases hu : u ∈ T
    · exact (M.no_deadlocks u).imp fun a h ↦ ⟨h, fun h' ↦ absurd hu h'⟩
    · obtain ⟨a, ha, h⟩ := exists_minOp_eq T (fun u a ↦ cost r u a + ε) (minValue r T ε) hu
      exact ⟨a, ha, fun _ ↦ by rw [← h, minOp_minValue]⟩
  choose d hd hmin using this
  refine ⟨d, hd, fun L s ↦ ?_⟩
  by_cases htop : minValue r T ε s = ∞
  · exact htop ▸ le_top
  have hle (n : ℕ) : partialCost (s := s) L (detAdversary d hd) T (fun u a ↦ cost r u a + ε) n ≤
      minValue r T ε s :=
    le_self_add.trans (iterate_le (s := s) L (detAdversary d hd) T _ n (fun _ ↦ minValue r T ε)
      (fun _ t ht ↦ minValue_of_mem T r ε ht) fun k _ ρ hρ a ha ↦ by
        rw [eq_of_detAdversary ha]
        exact (hmin ρ.last hρ).ge)
  have hnever : L.μ (detAdversary d hd) s {x | ∀ k, x.states k ∉ T} = 0 := by
    by_contra h0
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (mul_ne_zero h0 hε) htop
    refine hn.not_ge (le_trans ?_ (hle n))
    calc _ = ∑ _i ∈ Finset.range n, L.μ (detAdversary d hd) s {x | ∀ k, x.states k ∉ T} * ε := by
          simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
          calc _ ≤ survival (s := s) L (detAdversary d hd) T i * ε := by
                gcongr
                exact never_le_survival L _ T i
            _ = ∫⁻ x, ind T i x * ε ∂L.μ (detAdversary d hd) s := by
                rw [lintegral_mul_const _ (measurable_ind T i), lintegral_ind]
            _ ≤ _ := lintegral_mono fun x ↦ by gcongr; exact le_add_self
  rw [expectedReward_eq_iSup L _ T r hnever]
  refine iSup_le fun n ↦ le_trans (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun x ↦ ?_) (hle n)
  gcongr
  exact le_self_add

/-- Suppose that the adversary `σ` reaches `T` from `s` almost surely. Then there is a finite `B`
such that, for every `ε ≤ 1` and every `n`, `minValue r T ε s` is at most the expected reward of the
first `n` steps under `σ`, where rewards stop at the first visit to `T`, plus `n * ε`, plus `B`
times the probability under `σ` of avoiding `T` up to time `n`. -/
private theorem exists_minValue_le (hr : L.μ σ s {x | ∀ k, x.states k ∉ T} = 0) :
    ∃ B ≠ ∞, ∀ ε ≤ 1, ∀ n : ℕ,
      minValue r T ε s ≤
      partialCost (s := s) L σ T (cost r) n + n * ε + B * survival (s := s) L σ T n := by
  have := L.isProbabilityMeasure σ s
  obtain ⟨C, hC, hc⟩ := exists_cost_le r
  obtain ⟨B, hB, h⟩ := exists_bound (s := s) L σ T hr (fun u a ↦ cost r u a + 1) (C := C + 1)
    (by finiteness) fun u a ↦ by gcongr; exact hc u a
  refine ⟨B, hB, fun ε hε n ↦ ?_⟩
  have hle : minValue r T ε ≤ minValue r T 1 := fun u ↦ iSup_mono fun n ↦ by
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact minOp_mono T (fun u a ↦ by gcongr) ih u
  have key := le_partialCost_add (s := s) L σ T (fun u a ↦ cost r u a + ε) n
    (fun _ ↦ minValue r T ε) (fun _ t ht ↦ minValue_of_mem T r ε ht) fun k _ ρ hρ a ha ↦ by
      conv_lhs => rw [← minOp_minValue]
      exact minOp_le T _ _ _ (σ.admissible ρ a (pos_iff_ne_zero.2 ha))
  refine key.trans (add_le_add ?_ ?_)
  · calc _ ≤ ∑ i ∈ Finset.range n,
          (∫⁻ x, ind T i x * cost r (x.states i) (x.actions i) ∂L.μ σ s + ε) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc _ ≤ ∫⁻ x, ind T i x * cost r (x.states i) (x.actions i) + ε ∂L.μ σ s :=
                lintegral_mono fun x ↦ by
                  rw [mul_add]
                  gcongr
                  exact mul_le_of_le_one_left' (ind_le_one T i x)
            _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
      _ = _ := by rw [Finset.sum_add_distrib, partialCost]; simp
  · rw [← lintegral_ind, ← lintegral_const_mul _ (measurable_ind T n)]
    refine lintegral_mono_ae ?_
    filter_upwards [h n] with x hx
    by_cases h1 : ∀ i ≤ n, x.states i ∉ T
    · have h2 : ind T n x = 1 := ite_eq_left h1
      simp only [h2, one_mul, mul_one] at hx ⊢
      exact (hle _).trans (iSup_le hx)
    · have h2 : ind T n x = 0 := ite_eq_right h1
      simp [h2]

/-- **The minimum is attained** by one deterministic memoryless adversary from all states. -/
private theorem exists_min :
    ∃ (d : S → A) (hd : ∀ u, Enabled M u (d u)), ∀ (L : PathLaw M) (s : S) (σ : Adversary M),
      expectedReward L (detAdversary d hd) s r T ≤ expectedReward L σ s r T := by
  let ε : ℕ → ℝ≥0∞ := fun m ↦ ((m : ℝ≥0∞) + 1)⁻¹
  have hε0 (m : ℕ) : ε m ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness)
  have hε1 (m : ℕ) : ε m ≤ 1 := ENNReal.inv_le_one.2 le_add_self
  have hεt : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  choose d hd hle using fun m ↦ exists_policy_le T r (hε0 m)
  -- Some choice of actions is used for arbitrarily small perturbations.
  obtain ⟨d₀, hd₀⟩ := Finite.exists_infinite_fiber d
  have hfreq : ∃ᶠ m in atTop, d m = d₀ :=
    Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hd₀)
  have hen : ∀ u, Enabled M u (d₀ u) := by
    obtain ⟨m, hm⟩ := hfreq.exists
    exact hm ▸ hd m
  refine ⟨d₀, hen, fun L s σ ↦ ?_⟩
  by_cases hr : L.μ σ s {x | ∀ k, x.states k ∉ T} = 0
  swap
  · exact expectedReward_eq_top L σ T r hr ▸ le_top
  obtain ⟨B, hB, h⟩ := exists_minValue_le (s := s) L σ T r hr
  have h1 (n : ℕ) : expectedReward L (detAdversary d₀ hen) s r T ≤
      expectedReward L σ s r T + B * survival (s := s) L σ T n := by
    have ht : Tendsto (fun m ↦ partialCost (s := s) L σ T (cost r) n + n * ε m +
        B * survival (s := s) L σ T n) atTop (𝓝 (partialCost (s := s) L σ T (cost r) n + n * 0 +
        B * survival (s := s) L σ T n)) :=
      (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hεt
        (.inr (ENNReal.natCast_ne_top n)))).add tendsto_const_nhds
    refine (ge_of_tendsto_of_frequently ht (hfreq.mono fun m hm ↦ ?_)).trans ?_
    · subst hm
      exact (hle m L s).trans (h _ (hε1 m) n)
    · rw [mul_zero, add_zero]
      gcongr
      exact partialCost_le_expectedReward L σ T r n
  have ht := (tendsto_survival (s := s) L σ T)
  rw [hr] at ht
  have ht' : Tendsto (fun n ↦ expectedReward L σ s r T + B * survival (s := s) L σ T n) atTop
      (𝓝 (expectedReward L σ s r T + B * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ht (.inr hB))
  rw [mul_zero, add_zero] at ht'
  exact ge_of_tendsto' ht' h1

private theorem exists_ne_top_of_reach (hr : L.μ σ s {x | ∀ k, x.states k ∉ T} = 0) :
    ∃ σ' : Adversary M, expectedReward L σ' s r T ≠ ∞ := by
  have := L.isProbabilityMeasure σ s
  obtain ⟨B, hB, h⟩ := exists_minValue_le (s := s) L σ T r hr
  obtain ⟨d, hd, hle⟩ := exists_policy_le T r one_ne_zero
  refine ⟨detAdversary d hd, ne_top_of_le_ne_top ?_ ((hle L s).trans (h 1 le_rfl 0))⟩
  have : survival (s := s) L σ T 0 ≠ ∞ := measure_ne_top _ _
  simp only [partialCost, Finset.range_zero, Finset.sum_empty]
  finiteness

/-! ### The maximum -/

open scoped Classical in
/-- **The maximum is attained** by one deterministic memoryless adversary from all states. -/
private theorem exists_max :
    ∃ (d : S → A) (hd : ∀ u, Enabled M u (d u)), ∀ (L : PathLaw M) (s : S) (σ : Adversary M),
      expectedReward L σ s r T ≤ expectedReward L (detAdversary d hd) s r T := by
  obtain ⟨C, hC, hc⟩ := exists_cost_le r
  -- Value iteration for the maximal probability of avoiding `T` up to time `n`, and its limit `h`.
  let h₀ : S → ℝ≥0∞ := fun u ↦ if u ∈ T then 0 else 1
  let hn : ℕ → S → ℝ≥0∞ := fun n ↦ (maxOp M T 0)^[n] h₀
  let h : S → ℝ≥0∞ := fun u ↦ ⨅ n, hn n u
  have hh₀ (u : S) : h₀ u ≤ 1 := by simp only [h₀]; split_ifs <;> simp
  have hanti : Antitone hn := by
    refine (show Monotone (maxOp M T 0) from
      fun _ _ h ↦ maxOp_mono T le_rfl h).antitone_iterate_of_map_le fun u ↦ ?_
    by_cases hu : u ∈ T
    · rw [maxOp_of_mem T _ _ hu]; exact zero_le
    · obtain ⟨a, ha, h⟩ := exists_maxOp_eq (M := M) T 0 h₀ hu
      rw [h, next, Pi.zero_apply, Pi.zero_apply, zero_add, show h₀ u = 1 from ite_eq_right hu,
        ← sum_weight ha]
      exact Finset.sum_le_sum fun t _ ↦ mul_le_of_le_one_right' (hh₀ t)
  have hnT (n : ℕ) (u : S) (hu : u ∈ T) : hn n u = 0 :=
    iterate_zero_of_mem (F := maxOp M T 0) (f₀ := h₀) (ite_eq_left hu)
      (fun v ↦ maxOp_of_mem T 0 v hu) n
  have hht (u : S) : Tendsto (fun n ↦ hn n u) atTop (𝓝 (h u)) :=
    tendsto_atTop_iInf fun _ _ h ↦ hanti h u
  have hfix : maxOp M T 0 h = h :=
    fixed_of_tendsto (tendsto_pi_nhds.2 hht) (tendsto_maxOp T 0 (tendsto_pi_nhds.2 hht))
  have hhT (u : S) (hu : u ∈ T) : h u = 0 := by rw [← hfix, maxOp_of_mem T _ _ hu]
  have hh1 (u : S) : h u ≤ 1 := (iInf_le (fun n ↦ hn n u) 0).trans (hh₀ u)
  have hclosed (u : S) (hu : h u = 0) (huT : u ∉ T) (a : A) (ha : Enabled M u a) (t : S) :
      weight M u a t = 0 ∨ h t = 0 := by
    have h1 := le_maxOp T 0 h huT ha
    rw [hfix, hu, next, Pi.zero_apply, Pi.zero_apply, zero_add, nonpos_iff_eq_zero,
      Finset.sum_eq_zero_iff] at h1
    exact mul_eq_zero.1 (h1 t (Finset.mem_univ t))
  -- Value iteration for the maximal cost of the first `n` steps, and its limit `g`.
  let gn : ℕ → S → ℝ≥0∞ := fun n ↦ (maxOp M T (cost r))^[n] 0
  let g : S → ℝ≥0∞ := fun u ↦ ⨆ n, gn n u
  have hgmono : Monotone gn := (show Monotone (maxOp M T (cost r)) from
    fun _ _ h ↦ maxOp_mono T le_rfl h).monotone_iterate_of_le_map fun _ ↦ zero_le
  have hgT (n : ℕ) (u : S) (hu : u ∈ T) : gn n u = 0 :=
    iterate_zero_of_mem (F := maxOp M T (cost r)) (f₀ := 0) rfl
      (fun v ↦ maxOp_of_mem T (cost r) v hu) n
  have hgt : Tendsto gn atTop (𝓝 g) :=
    tendsto_pi_nhds.2 fun u ↦ tendsto_atTop_iSup fun _ _ h ↦ hgmono h u
  have hgfix : maxOp M T (cost r) g = g := fixed_of_tendsto hgt (tendsto_maxOp T _ hgt)
  have hgtop (n : ℕ) (u : S) : gn n u ≠ ∞ :=
    iterate_ne_top (M := M) (c := cost r) (fun u a ↦ ne_top_of_le_ne_top hC (hc u a))
      (fun v u ↦ by
        by_cases hu : u ∈ T
        · exact .inl (maxOp_of_mem T _ _ hu)
        · obtain ⟨a, -, h⟩ := exists_maxOp_eq T (cost r) v hu
          exact .inr ⟨a, h.le⟩) n u
  -- `g` is bounded at the states from which every adversary reaches `T` almost surely.
  obtain ⟨B, hB, hgB⟩ : ∃ B ≠ ∞, ∀ u, h u = 0 → g u ≤ B := by
    let U : Finset S := {u | h u = 0}
    obtain ⟨N, hN⟩ : ∃ N, ∀ u ∈ U, hn N u ≤ 1 / 2 := by
      have he : ∀ᶠ N in atTop, ∀ u ∈ U, hn N u ≤ 1 / 2 := by
        refine (Finset.eventually_all U).2 fun u hu ↦ ?_
        have := hht u
        rw [(Finset.mem_filter.1 hu).2] at this
        exact this.eventually_le_const (by simp)
      exact he.exists
    let a : ℕ → ℝ≥0∞ := fun k ↦ U.sup (gn k)
    have hstep (k n : ℕ) : ∀ u, h u = 0 → gn (k + n) u ≤ n * C + hn n u * a k := by
      induction n with
      | zero =>
        intro u hu
        by_cases huT : u ∈ T
        · rw [hgT _ u huT]; exact zero_le
        · have : hn 0 u = 1 := ite_eq_right huT
          rw [this, one_mul, Nat.cast_zero, zero_mul, zero_add]
          exact Finset.le_sup (f := gn k) (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩)
      | succ n ih =>
        intro u hu
        by_cases huT : u ∈ T
        · rw [hgT _ u huT]; exact zero_le
        obtain ⟨b, hb, he⟩ := exists_maxOp_eq T (cost r) (gn (k + n)) huT
        have h1 : gn (k + (n + 1)) u = next M (cost r) (gn (k + n)) u b := by
          rw [← he, ← add_assoc]
          exact congrFun (Function.iterate_succ_apply' _ _ _) u
        have h2 : ∑ t, weight M u b t * hn n t ≤ hn (n + 1) u := by
          have := le_maxOp T 0 (hn n) huT hb
          rw [next, Pi.zero_apply, Pi.zero_apply, zero_add] at this
          exact this.trans_eq (congrFun (Function.iterate_succ_apply' _ _ _) u).symm
        calc gn (k + (n + 1)) u ≤ C + ∑ t, weight M u b t * (n * C + hn n t * a k) := by
              rw [h1, next]
              refine add_le_add (hc u b) (Finset.sum_le_sum fun t _ ↦ ?_)
              rcases hclosed u hu huT b hb t with h0 | h0
              · simp [h0]
              · gcongr
                exact ih t h0
          _ = C + ((∑ t, weight M u b t) * (n * C) + (∑ t, weight M u b t * hn n t) * a k) := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              congr 1
              exact Finset.sum_congr rfl fun t _ ↦ by ring
          _ ≤ C + (1 * (n * C) + hn (n + 1) u * a k) := by
              rw [sum_weight hb]
              gcongr
          _ = _ := by push_cast; ring
    have ha := le_two_mul_of_half (a := a) (K := N * C) (N := N)
      (fun i j h ↦ Finset.sup_mono_fun fun u _ ↦ hgmono h u)
      (fun k ↦ ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun u _ ↦ (hgtop k u).lt_top).ne)
      fun k ↦ Finset.sup_le fun u hu ↦ (hstep k N u (Finset.mem_filter.1 hu).2).trans (by
        rw [ENNReal.div_eq_inv_mul]
        gcongr
        simpa using hN u hu)
    exact ⟨2 * (N * C), by finiteness, fun u hu ↦ iSup_le fun k ↦
      (Finset.le_sup (f := gn k) (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩)).trans (ha k)⟩
  -- The action attains the maximum for `h` where `h` is positive, and that for `g` elsewhere.
  have hact (u : S) : ∃ a, Enabled M u a ∧ (h u ≠ 0 → h u = next M 0 h u a) ∧
      (h u = 0 → u ∉ T → g u = next M (cost r) g u a) := by
    by_cases huT : u ∈ T
    · exact (M.no_deadlocks u).imp fun a ha ↦
        ⟨ha, fun h' ↦ absurd (hhT u huT) h', fun _ h' ↦ absurd huT h'⟩
    by_cases hu : h u = 0
    · obtain ⟨a, ha, he⟩ := exists_maxOp_eq T (cost r) g huT
      exact ⟨a, ha, fun h' ↦ absurd hu h', fun _ _ ↦ by rw [← he, hgfix]⟩
    · obtain ⟨a, ha, he⟩ := exists_maxOp_eq (M := M) T 0 h huT
      exact ⟨a, ha, fun _ ↦ by rw [← he, hfix], fun h' ↦ absurd h' hu⟩
  choose d hd hd1 hd2 using hact
  refine ⟨d, hd, fun L s σ ↦ ?_⟩
  by_cases hs : h s = 0
  swap
  · -- From here the chosen adversary avoids `T` forever with positive probability.
    have hsurv (n : ℕ) : h s ≤ survival (s := s) L (detAdversary d hd) T n := by
      have := le_partialCost_add (s := s) L (detAdversary d hd) T 0 n (fun _ ↦ h)
        (fun _ t ht ↦ hhT t ht) fun k _ ρ _ a ha ↦ by
          rw [eq_of_detAdversary ha]
          by_cases h0 : h ρ.last = 0
          · rw [h0]; exact zero_le
          · exact (hd1 _ h0).le
      refine this.trans ?_
      rw [← lintegral_ind]
      simp only [partialCost, Pi.zero_apply, mul_zero, lintegral_zero, Finset.sum_const_zero,
        zero_add]
      exact lintegral_mono fun x ↦ mul_le_of_le_one_right' (hh1 _)
    rw [expectedReward_eq_top L (detAdversary d hd) T r]
    · exact le_top
    · exact (pos_iff_ne_zero.2 hs |>.trans_le
        (ge_of_tendsto' (tendsto_survival L (detAdversary d hd) T) hsurv)).ne'
  -- From here every adversary reaches `T` almost surely.
  have hr (σ : Adversary M) (n : ℕ) : survival (s := s) L σ T n ≤ hn n s := by
    have := iterate_le (s := s) L σ T 0 n (fun k ↦ hn (n - k)) (fun k t ht ↦ hnT _ t ht)
      fun k hk ρ hρ a ha ↦ by
        have : n - k = (n - (k + 1)) + 1 := by omega
        rw [this]
        simp only [hn]
        rw [Function.iterate_succ_apply']
        exact le_maxOp T 0 _ hρ (σ.admissible ρ a (pos_iff_ne_zero.2 ha))
    refine le_trans (le_of_eq ?_) (le_add_self.trans this)
    rw [← lintegral_ind]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : ∀ i ≤ n, x.states i ∉ T
    · have h1 : hn (n - n) (x.states n) = 1 := by
        rw [Nat.sub_self]; exact ite_eq_right (hx n le_rfl)
      rw [h1, mul_one]
    · have h1 : ind T n x = 0 := ite_eq_right hx
      rw [h1, zero_mul]
  have hnever (σ : Adversary M) : L.μ σ s {x | ∀ k, x.states k ∉ T} = 0 := by
    have := le_of_tendsto_of_tendsto' (tendsto_survival (s := s) L σ T) (hht s) (hr σ)
    rwa [hs, nonpos_iff_eq_zero] at this
  calc expectedReward L σ s r T ≤ g s := by
        rw [expectedReward_eq_iSup L σ T r (hnever σ)]
        refine iSup_le fun n ↦ ?_
        have := iterate_le (s := s) L σ T (cost r) n (fun k ↦ gn (n - k))
          (fun k t ht ↦ hgT _ t ht) fun k hk ρ hρ a ha ↦ by
            have : n - k = (n - (k + 1)) + 1 := by omega
            rw [this]
            simp only [gn]
            rw [Function.iterate_succ_apply']
            exact le_maxOp T _ _ hρ (σ.admissible ρ a (pos_iff_ne_zero.2 ha))
        exact le_self_add.trans (this.trans (le_iSup (fun n ↦ gn n s) (n - 0)))
    _ ≤ _ := by
        let v : S → ℝ≥0∞ := fun u ↦ if h u = 0 then g u else 0
        have hvB (u : S) : v u ≤ B := by
          simp only [v]
          split_ifs with h0
          · exact hgB u h0
          · exact zero_le
        have h1 (n : ℕ) : g s ≤ expectedReward L (detAdversary d hd) s r T +
            B * survival (s := s) L (detAdversary d hd) T n := by
          have := le_partialCost_add (s := s) L (detAdversary d hd) T (cost r) n (fun _ ↦ v)
            (fun _ t ht ↦ by simp [v, hhT t ht, g, hgT _ t ht]) fun k _ ρ hρ a ha ↦ by
              rw [eq_of_detAdversary ha]
              by_cases h0 : h ρ.last = 0
              · rw [show v ρ.last = g ρ.last from ite_eq_left h0, hd2 _ h0 hρ, next]
                refine add_le_add_right (Finset.sum_le_sum fun t _ ↦ ?_) _
                rcases hclosed _ h0 hρ _ (hd ρ.last) t with h2 | h2
                · simp [h2]
                · rw [show v t = g t from ite_eq_left h2]
              · rw [show v ρ.last = 0 from ite_eq_right h0]; exact zero_le
          rw [show v s = g s from ite_eq_left hs] at this
          refine this.trans (add_le_add (partialCost_le_expectedReward L _ T r n) ?_)
          rw [← lintegral_ind, ← lintegral_const_mul _ (measurable_ind T n)]
          exact lintegral_mono fun x ↦ by rw [mul_comm]; gcongr; exact hvB _
        have ht := tendsto_survival (s := s) L (detAdversary d hd) T
        rw [hnever] at ht
        have ht' : Tendsto (fun n ↦ expectedReward L (detAdversary d hd) s r T +
            B * survival (s := s) L (detAdversary d hd) T n) atTop
            (𝓝 (expectedReward L (detAdversary d hd) s r T + B * 0)) :=
          tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ht (.inr hB))
        rw [mul_zero, add_zero] at ht'
        exact ge_of_tendsto' ht' h1

/-- **Extremal expected cumulative rewards to reach a target.** Let $M$ be a Markov decision process
with finite sets $S$ of states and $A$ of actions, where every state has an enabled action,
$r = (r_{\mathrm{state}}, r_{\mathrm{action}})$ a reward structure for $M$ with values in the
nonnegative reals, and $T \subseteq S$ a set of target states, possibly empty. For an infinite path
$\pi = s_0 a_0 s_1 a_1 \cdots$ let $F^T_r(\pi) = \infty$ if $s_i \notin T$ for every $i$, and
otherwise
$F^T_r(\pi) = \sum_{i=0}^{k-1} (r_{\mathrm{state}}(s_i) + r_{\mathrm{action}}(s_i, a_i))$ with
$k = \min\{j \mid s_j \in T\}$. An adversary $\sigma$ chooses, after each history, a law on the
actions enabled at its last state; let $\mathrm{Pr}^\sigma_s$ be the probability measure it
induces on the infinite paths from $s$, $E^\sigma_s(F^T_r)$ the expectation of $F^T_r$ under it, and
$$E^{\min}_s(F^T_r) = \inf_\sigma E^\sigma_s(F^T_r), \qquad
  E^{\max}_s(F^T_r) = \sup_\sigma E^\sigma_s(F^T_r),$$
over all adversaries $\sigma$. Then:

1. some deterministic memoryless adversary $\sigma$ has
   $E^\sigma_s(F^T_r) = E^{\min}_s(F^T_r)$ for all states $s$ at once;
2. some deterministic memoryless adversary $\sigma$ has
   $E^\sigma_s(F^T_r) = E^{\max}_s(F^T_r)$ for all states $s$ at once;
3. for every state $s$, $E^{\min}_s(F^T_r) = \infty$ if and only if every adversary reaches $T$ from
   $s$ with probability less than $1$.

The measures $\mathrm{Pr}^\sigma_s$ are given by a path law `L` of $M$. Exactly one exists, by
`AdversaryPathLaw.adversaryPathLaw` and `AdversaryPathLaw.pathLaw_unique`.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for
probabilistic systems* (§5.3)][forejt2011automated] (not read; unverified).
The proof is given here. -/
theorem expectedReward_extremal (L : PathLaw M) (r : RewardStructure M) (T : Set S) :
    (∃ σ : Adversary M, σ.Deterministic ∧ σ.Memoryless ∧
      ∀ s, expectedReward L σ s r T = minExpectedReward L s r T) ∧
    (∃ σ : Adversary M, σ.Deterministic ∧ σ.Memoryless ∧
      ∀ s, expectedReward L σ s r T = maxExpectedReward L s r T) ∧
    ∀ s, minExpectedReward L s r T = ∞ ↔
      ∀ σ : Adversary M, L.μ σ s {π | ∃ k, π.states k ∈ T} < 1 := by
  refine ⟨?_, ?_, fun s ↦ ⟨fun h σ ↦ ?_, fun h ↦ iInf_eq_top.2 fun σ ↦ ?_⟩⟩
  · obtain ⟨d, hd, h⟩ := exists_min T r
    exact ⟨_, detAdversary_deterministic d hd, detAdversary_memoryless d hd, fun s ↦
      le_antisymm (le_iInf (h L s)) (iInf_le _ _)⟩
  · obtain ⟨d, hd, h⟩ := exists_max T r
    exact ⟨_, detAdversary_deterministic d hd, detAdversary_memoryless d hd, fun s ↦
      le_antisymm (le_iSup (fun σ ↦ expectedReward L σ s r T) _) (iSup_le (h L s))⟩
  · rw [prob_reach_lt_one_iff]
    intro h0
    obtain ⟨σ', h'⟩ := exists_ne_top_of_reach L σ T r h0
    exact h' (iInf_eq_top.1 h σ')
  · exact expectedReward_eq_top L σ T r ((prob_reach_lt_one_iff L σ T).1 (h σ))

end Cslib.Probabilistic.CumulativeReward
