/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SimulationLemma

/-!
# Keeping a baseline on rarely seen state–action pairs

Data were collected with a stationary policy $b$, the baseline. Some state–action pairs were seen
often and are called known, the others rarely. A cautious rule copies $b$ on the unknown pairs and,
elsewhere, maximizes the value in a process estimated from the data. Can the new policy be worse
than $b$?

**Setting.** A Markov decision process $P$ with finite sets of states and actions, rewards
$r(s, a) \in [0, 1]$ that are known, and a discount $0 \le \gamma < 1$; an estimated process
$\widehat P$ with the same rewards, a fixed function of the data, and a set $K$ of known pairs. The
class $\Pi$ consists of the stationary policies $\pi$ with $\pi(a \mid s) = b(a \mid s)$ for every
unknown pair $(s, a)$; $V^\pi$ and $\widehat V^\pi$ are the values of $\pi$ in $P$ and in
$\widehat P$. The statements are deterministic: they hold for every estimated process that satisfies
their conditions. Two conditions on $\widehat P$ appear: (i) its row of every known pair is within
$e$ of that of $P$ in $\ell^1$; (ii) for every state, the sum of its rows of the unknown actions
weighted by $b(a \mid s)$ is within $e \sum_{a \text{ unknown}} b(a \mid s)$ of the same sum for $P$
in $\ell^1$.

* `baselineClass`: the class $\Pi$ of the policies that copy $b$ on the unknown pairs.
* `exists_best_in_class`: for every estimated process with transition probabilities and
  $0 \le \gamma < 1$, some $\rho \in \Pi$ has $\widehat V^\rho \ge \widehat V^\pi$ at every state
  for every $\pi \in \Pi$; in every state with a known action it gives all the known probability of
  $b$ to one known action with the largest estimated action value.
* `value_bounds_in_class`: for known rewards in $[0, 1]$, $0 \le \gamma < 1$ and an estimated
  process with conditions (i) and (ii), $|V^\pi - \widehat V^\pi| \le \gamma e / (2 (1 - \gamma)^2)$
  for every $\pi \in \Pi$, and a $\rho \in \Pi$ that maximizes $\widehat V(s)$ over $\Pi$ has
  $V^\rho(s) \ge V^\pi(s) - \gamma e / (1 - \gamma)^2$ for every $\pi \in \Pi$, $b$ included.
* `exists_loss_without_pooled_condition`: for $1/2 < \gamma < 1$, processes with four states and
  known rewards in $[0, 1]$, the estimated one exact on every known pair, in which every maximizer
  of $\widehat V(0)$ over $\Pi$ is exactly $\gamma / (2 (1 - \gamma))$ below $b$ at the state $0$.

**Reading.** For known rewards in $[0, 1]$, $0 \le \gamma < 1$ and an estimated process with
conditions (i) and (ii), copying $b$ on the unknown pairs and maximizing the estimated value
elsewhere loses at most $\gamma e / (1 - \gamma)^2$ against $b$ and against every policy of the
class: with $\gamma = 0.9$ and $e = 0.02$ at most $1.8$, for values in $[0, 10]$. Condition (ii)
concerns the unknown actions of a state together, not one by one, and for $1/2 < \gamma < 1$ it
cannot be dropped. In the example of the last theorem, with $1/2 < \gamma < 1$, the rewards are $0,
1, 1/2, 0$ in the states $0, 1, 2, 3$ for both actions; in the state $0$ the first action leads to
the state $1$ and the second to the state $2$; the states $1, 2, 3$ keep themselves in $P$, and
$\widehat P$ is the same except that the state $1$ leads to the state $3$; $b$ plays the first
action everywhere and the known pairs are those of the states $0, 2, 3$. The estimated process is
exact on every known pair, and every maximizer of $\widehat V(0)$ over $\Pi$ goes to the state $2$
and is $\gamma / (2 (1 - \gamma))$ below $b$ at the state $0$, that is $4.5$ for $\gamma = 0.9$.
When every pair is known, $\Pi$ contains all stationary policies, condition (ii) is empty and the
first bound is half of the bound $\gamma e / (1 - \gamma)^2$ of the simulation lemma of the library.

**Not claimed:** how large the samples must be for conditions (i) and (ii), with which probability
they hold, and unknown rewards.

## References

* R. Laroche, P. Trichelair and R. Tachet des Combes, *Safe Policy Improvement with Baseline
  Bootstrapping*, International Conference on Machine Learning (ICML), 2019 (not read; unverified)
* Agarwal, Jiang, Kakade and Sun, *Reinforcement Learning: Theory and Algorithms*, monograph draft
  (rltheorybook.github.io), Lemmas 2.2 and 2.3, Proposition 2.1 and Theorem 1.7 (not read;
  unverified)
* Puterman, *Markov Decision Processes*, Section 6.3, and Bellman 1957 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.BaselineOnRareActions

open Finset Cslib.Algorithms.Lean.MarkovDecision.Simplex StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- **Policies that copy a baseline on the unknown pairs.** For finite sets $S$ of states and $A$ of
actions, a stationary policy $b$, the baseline, which plays the action $a$ in the state $s$ with
probability $b(a \mid s)$, and a set $K$ of state–action pairs, the known pairs: the set of the
stationary policies $\pi$ with $\pi(a \mid s) = b(a \mid s)$ for every pair $(s, a) \notin K$.

Source: the policies that copy a baseline on the rarely seen pairs are those of R. Laroche, P.
Trichelair and R. Tachet des Combes, *Safe Policy Improvement with Baseline Bootstrapping*,
International Conference on Machine Learning (ICML), 2019 (not read; unverified). -/
def baselineClass (b : StochasticPolicy S A) (K : Finset (S × A)) : Set (StochasticPolicy S A) :=
  {π | ∀ s a, (s, a) ∉ K → π.prob s a = b.prob s a}

-- The total probability that the baseline gives to the known actions of a state.
private noncomputable def knownMass (b : StochasticPolicy S A) (K : Finset (S × A)) (s : S) : ℝ :=
  ∑ c ∈ univ.filter (fun c => (s, c) ∈ K), b.prob s c

omit [Fintype S] in
-- In the class, the known actions of a state get the known mass of the baseline in total.
private theorem sum_known_eq_knownMass {b : StochasticPolicy S A} {K : Finset (S × A)}
    {π : StochasticPolicy S A} (hπ : π ∈ baselineClass b K) (s : S) :
    ∑ a ∈ univ.filter (fun a => (s, a) ∈ K), π.prob s a = knownMass b K s := by
  have h1 := sum_filter_add_sum_filter_not univ (fun a => (s, a) ∈ K) (π.prob s)
  have h2 := sum_filter_add_sum_filter_not univ (fun a => (s, a) ∈ K) (b.prob s)
  have h3 : ∑ a ∈ univ.filter (fun a => (s, a) ∉ K), π.prob s a =
      ∑ a ∈ univ.filter (fun a => (s, a) ∉ K), b.prob s a :=
    sum_congr rfl fun a ha => hπ s a (mem_filter.1 ha).2
  rw [π.sum_prob] at h1
  rw [b.sum_prob] at h2
  unfold knownMass
  linarith

-- The weights of the action `a` in state `s` of the auxiliary process: if `(s, a)` is known, the
-- baseline on the unknown actions and all the known mass on `a`; otherwise the baseline.
private noncomputable def auxWeight (b : StochasticPolicy S A) (K : Finset (S × A)) (s : S)
    (a a' : A) : ℝ :=
  if (s, a) ∈ K then (if (s, a') ∈ K then (if a' = a then knownMass b K s else 0) else b.prob s a')
  else b.prob s a'

omit [Fintype S] in
-- These weights are nonnegative.
private theorem auxWeight_nonneg (b : StochasticPolicy S A) (K : Finset (S × A)) (s : S)
    (a a' : A) : 0 ≤ auxWeight b K s a a' := by
  unfold auxWeight knownMass
  split_ifs
  · exact sum_nonneg fun c _ => b.prob_nonneg s c
  · exact le_rfl
  · exact b.prob_nonneg s a'
  · exact b.prob_nonneg s a'

omit [Fintype S] in
-- These weights sum to one.
private theorem sum_auxWeight (b : StochasticPolicy S A) (K : Finset (S × A)) (s : S) (a : A) :
    ∑ a', auxWeight b K s a a' = 1 := by
  unfold auxWeight
  split_ifs with ha
  · have h1 : ∀ a' ∈ univ.filter (fun a' => (s, a') ∈ K), (if (s, a') ∈ K then
        (if a' = a then knownMass b K s else 0) else b.prob s a') =
          if a' = a then knownMass b K s else 0 := fun a' h => by
      simp only [(mem_filter.1 h).2, ↓reduceIte]
    have h2 : ∀ a' ∈ univ.filter (fun a' => (s, a') ∉ K), (if (s, a') ∈ K then
        (if a' = a then knownMass b K s else 0) else b.prob s a') = b.prob s a' := fun a' h => by
      simp only [(mem_filter.1 h).2, ↓reduceIte]
    rw [← sum_filter_add_sum_filter_not univ (fun a' => (s, a') ∈ K), sum_congr rfl h1,
      sum_congr rfl h2, sum_ite_eq']
    have ha' : a ∈ univ.filter (fun a' => (s, a') ∈ K) := mem_filter.2 ⟨mem_univ a, ha⟩
    simp only [ha', ↓reduceIte]
    rw [knownMass, sum_filter_add_sum_filter_not, b.sum_prob]
  · exact b.sum_prob s

-- The auxiliary process: its action `a` in state `s` plays the weights `auxWeight b K s a` in the
-- process `M`.
private noncomputable def auxMDP (M : MDP S A ℝ) (b : StochasticPolicy S A) (K : Finset (S × A)) :
    MDP S A ℝ where
  reward s a := ∑ a', auxWeight b K s a a' * M.reward s a'
  prob s a s' := ∑ a', auxWeight b K s a a' * M.prob s a' s'

-- The auxiliary process has transition probabilities.
private theorem auxMDP_stochastic {M : MDP S A ℝ} (hM : M.Stochastic) (b : StochasticPolicy S A)
    (K : Finset (S × A)) : (auxMDP M b K).Stochastic := by
  refine ⟨fun s a s' => sum_nonneg fun a' _ => mul_nonneg (auxWeight_nonneg b K s a a')
    (hM.1 s a' s'), fun s a => ?_⟩
  simp only [auxMDP]
  rw [sum_comm]
  simp only [← mul_sum, hM.2, mul_one, sum_auxWeight]

-- The action values of the auxiliary process are the weighted action values of `M`.
private theorem qValue_auxMDP (M : MDP S A ℝ) (b : StochasticPolicy S A) (K : Finset (S × A))
    (γ : ℝ) (V : S → ℝ) (s : S) (a : A) :
    qValue (auxMDP M b K) γ V s a = ∑ a', auxWeight b K s a a' * qValue M γ V s a' := by
  simp only [qValue, auxMDP, mul_add, sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype S] in
-- A sum over the actions splits into the known and the unknown actions of a state, and on the
-- unknown ones a policy of the class plays the baseline.
private theorem sum_mul_eq_of_mem {b : StochasticPolicy S A} {K : Finset (S × A)}
    {π : StochasticPolicy S A} (hπ : π ∈ baselineClass b K) (s : S) (q : A → ℝ) :
    ∑ a, π.prob s a * q a = ∑ a ∈ univ.filter (fun a => (s, a) ∉ K), b.prob s a * q a +
      ∑ a ∈ univ.filter (fun a => (s, a) ∈ K), π.prob s a * q a := by
  rw [← sum_filter_add_sum_filter_not univ (fun a => (s, a) ∈ K), add_comm]
  congr 1
  exact sum_congr rfl fun a ha => by rw [hπ s a (mem_filter.1 ha).2]

/-- **For a finite Markov decision process with transition probabilities and $0 \le \gamma < 1$,
some policy that copies the baseline on the unknown pairs has, at every state, a value at least that
of every such policy, and in every state with a known action it gives all the probability that the
baseline gives to the known actions to one known action whose action value for this policy is the
largest among the known actions.** Let $\widehat P$ be a Markov decision process with finite sets
$S$ of states and $A$ of actions, real rewards $r(s, a)$ and transition probabilities
$\widehat P(s\' \mid s, a)$, let $0 \le \gamma < 1$, let $b$ be a stationary policy, the baseline,
and $K$ a set of state–action pairs, the known pairs. Let $\Pi$ be the set of the stationary
policies $\pi$ with $\pi(a \mid s) = b(a \mid s)$ for every pair $(s, a) \notin K$. For
$\pi \in \Pi$ let $\widehat V^\pi$ be the value of $\pi$ in $\widehat P$ with discount $\gamma$, and
$\widehat Q^\pi(s, a) = r(s, a) + \gamma \sum_{s\'} \widehat P(s\' \mid s, a) \widehat V^\pi(s\')$.
Then there is $\rho \in \Pi$ with

1. $\widehat V^\rho(s) \ge \widehat V^\pi(s)$ for every $\pi \in \Pi$ and every state $s$;
2. in every state $s$ with at least one known action, a known action $a$ with
   $\rho(a \mid s) = \sum_{a\' : (s, a\') \in K} b(a\' \mid s)$, $\rho(a\' \mid s) = 0$ for every
   other known action $a\'$, and $\widehat Q^\rho(s, a\') \le \widehat Q^\rho(s, a)$ for every known
   action $a\'$.

Source: the rule, and that it gives a policy of the class that is best in the estimated process, are
those of R. Laroche, P. Trichelair and R. Tachet des Combes, *Safe Policy Improvement with Baseline
Bootstrapping*, International Conference on Machine Learning (ICML), 2019 (not read; unverified);
the proof is derived here. For $K$ the set of all pairs, item 1 also follows from the theorem of the
library that no stationary policy beats the optimal value, cited as: Agarwal, Jiang, Kakade and Sun,
*Reinforcement Learning: Theory and Algorithms*, monograph draft (rltheorybook.github.io), Theorem
1.7, for stationary policies (not read; unverified), together with the theorem of the library that a
greedy policy for the optimal value attains it, whose module cites Puterman, *Markov Decision
Processes*, Section 6.3, and Bellman 1957 (not read; unverified). -/
theorem exists_best_in_class {M' : MDP S A ℝ} (hM' : M'.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (b : StochasticPolicy S A) (K : Finset (S × A)) :
    ∃ ρ ∈ baselineClass b K,
      (∀ π ∈ baselineClass b K, ∀ s,
        stochValue M' γ hM' hγ0 hγ1 π s ≤ stochValue M' γ hM' hγ0 hγ1 ρ s) ∧
      ∀ s a₀, (s, a₀) ∈ K → ∃ a, (s, a) ∈ K ∧
        ρ.prob s a = ∑ a' ∈ univ.filter (fun a' => (s, a') ∈ K), b.prob s a' ∧
        (∀ a', (s, a') ∈ K → a' ≠ a → ρ.prob s a' = 0) ∧
        ∀ a', (s, a') ∈ K → qValue M' γ (stochValue M' γ hM' hγ0 hγ1 ρ) s a' ≤
          qValue M' γ (stochValue M' γ hM' hγ0 hγ1 ρ) s a := by
  classical
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · exact ⟨b, fun s => isEmptyElim s, fun π _ s => isEmptyElim s, fun s => isEmptyElim s⟩
  have hA : Nonempty A := by
    rcases isEmpty_or_nonempty A with h | h
    · have := b.sum_prob s₀
      simp at this
    · exact h
  set Mt := auxMDP M' b K with hMt
  have hMts : Mt.Stochastic := auxMDP_stochastic hM' b K
  set V := optimalValue Mt γ hMts hγ0 hγ1 with hV
  have hex : ∀ s, (∃ a, (s, a) ∈ K) → ∃ a ∈ univ.filter (fun a => (s, a) ∈ K),
      ∀ a' ∈ univ.filter (fun a => (s, a) ∈ K), qValue M' γ V s a' ≤ qValue M' γ V s a :=
    fun s ⟨a, ha⟩ =>
    exists_max_image _ (qValue M' γ V s) ⟨a, mem_filter.2 ⟨mem_univ a, ha⟩⟩
  -- a known action with the largest estimated action value, where there is one
  let σ : S → A := fun s => if h : ∃ a, (s, a) ∈ K then (hex s h).choose else Classical.arbitrary A
  have hσ : ∀ s, (∃ a, (s, a) ∈ K) →
      (s, σ s) ∈ K ∧ ∀ a', (s, a') ∈ K → qValue M' γ V s a' ≤ qValue M' γ V s (σ s) := fun s h => by
    have hs := (hex s h).choose_spec
    simp only [σ, h, ↓reduceDIte]
    exact ⟨(mem_filter.1 hs.1).2, fun a' ha' => hs.2 a' (mem_filter.2 ⟨mem_univ a', ha'⟩)⟩
  let ρ : StochasticPolicy S A := fun s =>
    { weights := Finsupp.equivFunOnFinite.symm (auxWeight b K s (σ s))
      nonneg := fun a => by simpa using auxWeight_nonneg b K s (σ s) a
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simpa using sum_auxWeight b K s (σ s) }
  have hρ : ∀ s a, ρ.prob s a = auxWeight b K s (σ s) a := fun s a => by
    simp [ρ, StochasticPolicy.prob]
  -- the action values of the auxiliary process
  have hknown : ∀ s a, (s, a) ∈ K → qValue Mt γ V s a =
      ∑ a' ∈ univ.filter (fun a' => (s, a') ∉ K), b.prob s a' * qValue M' γ V s a' +
        knownMass b K s * qValue M' γ V s a :=
    fun s a ha => by
      rw [qValue_auxMDP, ← sum_filter_add_sum_filter_not univ (fun a' => (s, a') ∈ K), add_comm]
      congr 1
      · exact sum_congr rfl fun a' h => by
          simp only [auxWeight, ha, (mem_filter.1 h).2, ↓reduceIte]
      · have h1 : ∀ a' ∈ univ.filter (fun a' => (s, a') ∈ K),
            auxWeight b K s a a' * qValue M' γ V s a' =
              if a' = a then knownMass b K s * qValue M' γ V s a' else 0 := fun a' h => by
          simp only [auxWeight, ha, (mem_filter.1 h).2, ↓reduceIte, ite_mul, zero_mul]
        have ha' : a ∈ univ.filter (fun a' => (s, a') ∈ K) := mem_filter.2 ⟨mem_univ a, ha⟩
        rw [sum_congr rfl h1, sum_ite_eq']
        simp only [ha', ↓reduceIte]
  have hunknown : ∀ s a, (s, a) ∉ K →
      qValue Mt γ V s a = ∑ a', b.prob s a' * qValue M' γ V s a' :=
    fun s a ha => by
      rw [qValue_auxMDP]
      exact sum_congr rfl fun a' _ => by simp only [auxWeight, ha, ↓reduceIte]
  have hbK : b ∈ baselineClass b K := fun _ _ _ => rfl
  -- no policy of the class does better against `Q` than the chosen action
  have hkey : ∀ π ∈ baselineClass b K, ∀ s,
      ∑ a, π.prob s a * qValue M' γ V s a ≤ qValue Mt γ V s (σ s) := by
    intro π hπ s
    rw [sum_mul_eq_of_mem hπ s]
    by_cases h : ∃ a, (s, a) ∈ K
    · obtain ⟨hσK, hσmax⟩ := hσ s h
      rw [hknown s (σ s) hσK, ← sum_known_eq_knownMass hπ s, sum_mul]
      exact add_le_add le_rfl (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
        (hσmax a (mem_filter.1 ha).2) (π.prob_nonneg s a))
    · have hσK : (s, σ s) ∉ K := fun hm => h ⟨σ s, hm⟩
      have hempty : univ.filter (fun a => (s, a) ∈ K) = ∅ :=
        filter_eq_empty_iff.2 fun a _ ha => h ⟨a, ha⟩
      rw [hunknown s (σ s) hσK, sum_mul_eq_of_mem hbK s, hempty, sum_empty, sum_empty]
  have hbest : ∀ s a, qValue Mt γ V s a ≤ qValue Mt γ V s (σ s) := by
    intro s a
    by_cases ha : (s, a) ∈ K
    · obtain ⟨hσK, hσmax⟩ := hσ s ⟨a, ha⟩
      rw [hknown s a ha, hknown s (σ s) hσK]
      have hm : 0 ≤ knownMass b K s := sum_nonneg fun c _ => b.prob_nonneg s c
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hσmax a ha) hm)
    · rw [hunknown s a ha]
      exact hkey b hbK s
  have hVs : ∀ s, V s = qValue Mt γ V s (σ s) := fun s => by
    have hb : bellman Mt γ V s = V s := congrFun (bellman_optimalValue hMts hγ0 hγ1) s
    conv_lhs => rw [← hb]
    exact le_antisymm (sup'_le _ _ fun a _ => hbest s a) (le_sup' _ (mem_univ _))
  have hρV : stochValue M' γ hM' hγ0 hγ1 ρ = V := by
    refine (eq_stochValue hM' hγ0 hγ1 ρ fun s => ?_).symm
    rw [hVs s, qValue_auxMDP]
    exact sum_congr rfl fun a _ => by rw [hρ]
  refine ⟨ρ, fun s a ha => ?_, fun π hπ s => ?_, fun s a₀ ha₀ => ?_⟩
  · rw [hρ]
    unfold auxWeight
    split_ifs <;> rfl
  · rw [hρV]
    refine mrpValue_le (policyKernel_mem hM' π) hγ0 hγ1 (c := policyReward M' π) (V := V)
      (fun s => ?_) s
    rw [← sum_prob_mul_qValue]
    exact (hkey π hπ s).trans (hVs s).ge
  · obtain ⟨hσK, hσmax⟩ := hσ s ⟨a₀, ha₀⟩
    refine ⟨σ s, hσK, ?_, fun a' ha' hne => ?_, fun a' ha' => ?_⟩
    · rw [hρ]
      simp only [auxWeight, hσK, ↓reduceIte, knownMass]
    · rw [hρ]
      simp only [auxWeight, hσK, ha', hne, ↓reduceIte]
    · rw [hρV]
      exact hσmax a' ha'

-- A vector of total zero against values in `[0, H]`: centring the values at `H / 2`.
private theorem abs_sum_mul_le_of_sum_eq_zero {ι : Type*} [Fintype ι] (d V : ι → ℝ)
    (hd : ∑ i, d i = 0) {H : ℝ} (hV : ∀ i, 0 ≤ V i ∧ V i ≤ H) :
    |∑ i, d i * V i| ≤ (∑ i, |d i|) * (H / 2) := by
  have h : ∑ i, d i * V i = ∑ i, d i * (V i - H / 2) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hd, zero_mul, sub_zero]
  rw [h, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [(hV i).1, (hV i).2]

-- In the class, the row of the chain of a policy in one process is within `e` in `ℓ¹` of its row in
-- the other process.
private theorem sum_abs_policyKernel_diff_le {M M' : MDP S A ℝ} {b : StochasticPolicy S A}
    {K : Finset (S × A)} {e : ℝ}
    (hK : ∀ s a, (s, a) ∈ K → ∑ s', |M'.prob s a s' - M.prob s a s'| ≤ e)
    (hU : ∀ s, ∑ s', |∑ a ∈ univ.filter (fun a => (s, a) ∉ K),
        b.prob s a * (M'.prob s a s' - M.prob s a s')| ≤
      e * ∑ a ∈ univ.filter (fun a => (s, a) ∉ K), b.prob s a)
    {π : StochasticPolicy S A} (hπ : π ∈ baselineClass b K) (s : S) :
    ∑ s', |policyKernel M π s s' - policyKernel M' π s s'| ≤ e := by
  set X : S → ℝ := fun s' => ∑ a ∈ univ.filter (fun a => (s, a) ∈ K),
    π.prob s a * (M'.prob s a s' - M.prob s a s') with hX
  set Y : S → ℝ := fun s' => ∑ a ∈ univ.filter (fun a => (s, a) ∉ K),
    b.prob s a * (M'.prob s a s' - M.prob s a s') with hY
  have hsplit : ∀ s', policyKernel M π s s' - policyKernel M' π s s' = -(Y s' + X s') :=
    fun s' => by
      have h := sum_mul_eq_of_mem hπ s (fun a => M'.prob s a s' - M.prob s a s')
      have h2 : policyKernel M π s s' - policyKernel M' π s s' =
          -(∑ a, π.prob s a * (M'.prob s a s' - M.prob s a s')) := by
        simp only [policyKernel, ← sum_sub_distrib, ← sum_neg_distrib]
        exact sum_congr rfl fun a _ => by ring
      rw [h2, h]
  have hXle : ∑ s', |X s'| ≤ e * knownMass b K s := by
    calc ∑ s', |X s'| ≤ ∑ s', ∑ a ∈ univ.filter (fun a => (s, a) ∈ K),
          π.prob s a * |M'.prob s a s' - M.prob s a s'| := sum_le_sum fun s' _ =>
            (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun a _ => by
              rw [abs_mul, abs_of_nonneg (π.prob_nonneg s a)]))
      _ = ∑ a ∈ univ.filter (fun a => (s, a) ∈ K),
          π.prob s a * ∑ s', |M'.prob s a s' - M.prob s a s'| := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ a ∈ univ.filter (fun a => (s, a) ∈ K), π.prob s a * e :=
          sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hK s a (mem_filter.1 ha).2)
            (π.prob_nonneg s a)
      _ = e * knownMass b K s := by rw [← sum_mul, sum_known_eq_knownMass hπ, mul_comm]
  have htot : knownMass b K s + ∑ a ∈ univ.filter (fun a => (s, a) ∉ K), b.prob s a = 1 := by
    rw [knownMass, sum_filter_add_sum_filter_not, b.sum_prob]
  calc ∑ s', |policyKernel M π s s' - policyKernel M' π s s'| = ∑ s', |Y s' + X s'| :=
        sum_congr rfl fun s' _ => by rw [hsplit, abs_neg]
    _ ≤ ∑ s', (|Y s'| + |X s'|) := sum_le_sum fun s' _ => abs_add_le _ _
    _ = ∑ s', |Y s'| + ∑ s', |X s'| := sum_add_distrib
    _ ≤ e * ∑ a ∈ univ.filter (fun a => (s, a) ∉ K), b.prob s a + e * knownMass b K s :=
        add_le_add (hU s) hXle
    _ = e := by rw [← mul_add, add_comm, htot, mul_one]

/-- **In a finite Markov decision process with known rewards in $[0, 1]$ and $0 \le \gamma < 1$, if
an estimated process with the same rewards is within $e$ in $\ell^1$ on every known pair and, for
the unknown actions of each state taken together in the proportions of the baseline, within $e$
times their total probability, then every policy that copies the baseline on the unknown pairs has
true and estimated values within $\gamma e / (2 (1 - \gamma)^2)$, and such a policy that maximizes
the estimated value at a state among them is there at most $\gamma e / (1 - \gamma)^2$ below each of
them, the baseline included.** Let $P$ and $\widehat P$ be Markov decision processes with finite
sets $S$ of states and $A$ of actions, the same rewards $r(s, a) \in [0, 1]$ and transition
probabilities $P(s\' \mid s, a)$ and $\widehat P(s\' \mid s, a)$, let $0 \le \gamma < 1$, let $b$ be
a stationary policy, the baseline, $K$ a set of state–action pairs, the known pairs, and $e$ a real
number. Write $\Delta(s\' \mid s, a) = \widehat P(s\' \mid s, a) - P(s\' \mid s, a)$ and let $U_s$
be the set of the actions $a$ with $(s, a) \notin K$. Assume that
$\sum_{s\'} |\Delta(s\' \mid s, a)| \le e$ for every $(s, a) \in K$, and that
$\sum_{s\'} |\sum_{a \in U_s} b(a \mid s) \Delta(s\' \mid s, a)| \le e \sum_{a \in U_s} b(a \mid s)$
for every state $s$. Let $\Pi$ be the set of the stationary policies $\pi$ with
$\pi(a \mid s) = b(a \mid s)$ for every pair $(s, a) \notin K$. For $\pi \in \Pi$ let $V^\pi$ and
$\widehat V^\pi$ be the values of $\pi$ in $P$ and in $\widehat P$ with discount $\gamma$. Then

1. $|V^\pi(s) - \widehat V^\pi(s)| \le \gamma e / (2 (1 - \gamma)^2)$ for every $\pi \in \Pi$ and
   every state $s$;
2. if $\rho \in \Pi$ and $\widehat V^\rho(s) \ge \widehat V^\pi(s)$ for every $\pi \in \Pi$ at a
   state $s$, then $V^\rho(s) \ge V^\pi(s) - \gamma e / (1 - \gamma)^2$ for every $\pi \in \Pi$, in
   particular for $\pi = b$.

Source: R. Laroche, P. Trichelair and R. Tachet des Combes, *Safe Policy Improvement with Baseline
Bootstrapping*, International Conference on Machine Learning (ICML), 2019 (not read; unverified),
for guarantees of this type: with high probability, a policy that is best in this class for the
estimated process is almost as good as the baseline or better. The proof is derived here. For $K$
the set of all pairs, item 1 with twice the constant is: Agarwal, Jiang, Kakade and Sun,
*Reinforcement Learning: Theory and Algorithms*, monograph draft (rltheorybook.github.io), Lemma 2.2
with Lemma 2.3, as in the proof of Proposition 2.1 (not read; unverified). -/
theorem value_bounds_in_class {M M' : MDP S A ℝ} (hM : M.Stochastic) (hM' : M'.Stochastic)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : M.reward = M'.reward)
    (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) (b : StochasticPolicy S A)
    (K : Finset (S × A)) {e : ℝ}
    (hK : ∀ s a, (s, a) ∈ K → ∑ s', |M'.prob s a s' - M.prob s a s'| ≤ e)
    (hU : ∀ s, ∑ s', |∑ a ∈ univ.filter (fun a => (s, a) ∉ K),
        b.prob s a * (M'.prob s a s' - M.prob s a s')| ≤
      e * ∑ a ∈ univ.filter (fun a => (s, a) ∉ K), b.prob s a) :
    (∀ π ∈ baselineClass b K, ∀ s,
      |stochValue M γ hM hγ0 hγ1 π s - stochValue M' γ hM' hγ0 hγ1 π s| ≤
        γ * e / (2 * (1 - γ) ^ 2)) ∧
    ∀ ρ ∈ baselineClass b K, ∀ s,
      (∀ π ∈ baselineClass b K,
        stochValue M' γ hM' hγ0 hγ1 π s ≤ stochValue M' γ hM' hγ0 hγ1 ρ s) →
      ∀ π ∈ baselineClass b K,
        stochValue M γ hM hγ0 hγ1 π s - γ * e / (1 - γ) ^ 2 ≤ stochValue M γ hM hγ0 hγ1 ρ s := by
  have h1γ : 0 < 1 - γ := by linarith
  have hfirst : ∀ π ∈ baselineClass b K, ∀ s,
      |stochValue M γ hM hγ0 hγ1 π s - stochValue M' γ hM' hγ0 hγ1 π s| ≤
        γ * e / (2 * (1 - γ) ^ 2) := by
    intro π hπ s
    set V := stochValue M γ hM hγ0 hγ1 π with hV
    have hrow : ∀ s, |γ * ∑ s', (policyKernel M π s s' - policyKernel M' π s s') * V s'| ≤
        γ * e / (2 * (1 - γ)) := by
      intro s
      have hd : ∑ s', (policyKernel M π s s' - policyKernel M' π s s') = 0 := by
        rw [sum_sub_distrib, (Matrix.mem_rowStochastic_iff_sum.1 (policyKernel_mem hM π)).2 s,
          (Matrix.mem_rowStochastic_iff_sum.1 (policyKernel_mem hM' π)).2 s, sub_self]
      have hc := abs_sum_mul_le_of_sum_eq_zero _ V hd (H := 1 / (1 - γ))
        (fun s' => stochValue_mem_Icc hM hγ0 hγ1 hr01 π s')
      have hl := sum_abs_policyKernel_diff_le hK hU hπ s
      rw [abs_mul, abs_of_nonneg hγ0]
      calc γ * |∑ s', (policyKernel M π s s' - policyKernel M' π s s') * V s'|
          ≤ γ * ((∑ s', |policyKernel M π s s' - policyKernel M' π s s'|) *
            (1 / (1 - γ) / 2)) := mul_le_mul_of_nonneg_left hc hγ0
        _ ≤ γ * (e * (1 / (1 - γ) / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (by positivity)) hγ0
        _ = γ * e / (2 * (1 - γ)) := by field_simp
    have h := abs_mrpValue_le (policyKernel_mem hM' π) hγ0 hγ1 hrow s
    rw [← stochValue_sub_stochValue_eq hM hM' hγ0 hγ1 hr π, Pi.sub_apply] at h
    calc |V s - stochValue M' γ hM' hγ0 hγ1 π s| ≤ γ * e / (2 * (1 - γ)) / (1 - γ) := h
      _ = γ * e / (2 * (1 - γ) ^ 2) := by field_simp
  refine ⟨hfirst, fun ρ hρ s hmax π hπ => ?_⟩
  have h1 := abs_le.1 (hfirst ρ hρ s)
  have h2 := abs_le.1 (hfirst π hπ s)
  have h3 := hmax π hπ
  have h4 : γ * e / (1 - γ) ^ 2 = 2 * (γ * e / (2 * (1 - γ) ^ 2)) := by field_simp
  linarith

-- The rewards of the example: 1 in state 1, 1/2 in state 2, 0 elsewhere.
private noncomputable def exReward (s : Fin 4) (_ : Bool) : ℝ :=
  if s = 1 then 1 else if s = 2 then 1 / 2 else 0

-- The true process of the example: from state 0 the action `false` leads to state 1 and the action
-- `true` to state 2; every other state keeps itself.
private noncomputable def exTrue : MDP (Fin 4) Bool ℝ where
  reward := exReward
  prob s a s' := if s = 0 then (if a = false then (if s' = 1 then 1 else 0)
    else (if s' = 2 then 1 else 0)) else (if s' = s then 1 else 0)

-- The estimated process of the example: as the true one, except that state 1 leads to state 3.
private noncomputable def exModel : MDP (Fin 4) Bool ℝ where
  reward := exReward
  prob s a s' := if s = 0 then (if a = false then (if s' = 1 then 1 else 0)
    else (if s' = 2 then 1 else 0)) else if s = 1 then (if s' = 3 then 1 else 0)
    else (if s' = s then 1 else 0)

-- The true process has transition probabilities.
private theorem exTrue_stochastic : exTrue.Stochastic := by
  refine ⟨fun s a s' => by simp only [exTrue]; split_ifs <;> norm_num, fun s a => ?_⟩
  simp only [exTrue]
  fin_cases s <;> cases a <;> simp

-- The estimated process has transition probabilities.
private theorem exModel_stochastic : exModel.Stochastic := by
  refine ⟨fun s a s' => by simp only [exModel]; split_ifs <;> norm_num, fun s a => ?_⟩
  simp only [exModel]
  fin_cases s <;> cases a <;> simp

-- The value of a policy from state 0 in the true process.
private theorem exTrue_value {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy (Fin 4) Bool) :
    stochValue exTrue γ exTrue_stochastic hγ0 hγ1 π 0 =
      γ * (π.prob 0 false / (1 - γ) + π.prob 0 true / (2 * (1 - γ))) := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  have hs : ∀ s : Fin 4, π.prob s false = 1 - π.prob s true := fun s => by
    have h := π.sum_prob s
    rw [Fintype.sum_bool] at h
    linarith
  have h := eq_stochValue exTrue_stochastic hγ0 hγ1 π
    (V := ![γ * (π.prob 0 false / (1 - γ) + π.prob 0 true / (2 * (1 - γ))), 1 / (1 - γ),
      1 / (2 * (1 - γ)), 0])
    (fun s => by
      fin_cases s <;> simp [qValue, exTrue, exReward, hs 1, hs 2] <;> field_simp <;> ring1)
  rw [← h]
  rfl

-- The value of a policy from state 0 in the estimated process.
private theorem exModel_value {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy (Fin 4) Bool) :
    stochValue exModel γ exModel_stochastic hγ0 hγ1 π 0 =
      γ * (π.prob 0 false + π.prob 0 true / (2 * (1 - γ))) := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  have hs : ∀ s : Fin 4, π.prob s false = 1 - π.prob s true := fun s => by
    have h := π.sum_prob s
    rw [Fintype.sum_bool] at h
    linarith
  have h := eq_stochValue exModel_stochastic hγ0 hγ1 π
    (V := ![γ * (π.prob 0 false + π.prob 0 true / (2 * (1 - γ))), 1, 1 / (2 * (1 - γ)), 0])
    (fun s => by
      fin_cases s <;> simp [qValue, exModel, exReward, hs 1, hs 2] <;> field_simp <;> ring1)
  rw [← h]
  rfl

/-- **For every $1/2 < \gamma < 1$ there are a finite Markov decision process with known rewards in
$[0, 1]$, an estimated process with the same rewards that is exact on every known pair, and a
baseline, for which every policy that copies the baseline on the unknown pairs and maximizes the
estimated value at the start state among them is exactly $\gamma / (2 (1 - \gamma))$ below the
baseline there.** Let $1/2 < \gamma < 1$. Then $\gamma \ge 0$, and there are Markov decision
processes $P$ and $\widehat P$ with the four states $0, 1, 2, 3$, two actions, the same rewards
$r(s, a) \in [0, 1]$ and transition probabilities $P(s\' \mid s, a)$ and
$\widehat P(s\' \mid s, a)$, a stationary policy $b$, the baseline, and a set $K$ of state–action
pairs, the known pairs, with $\widehat P(\cdot \mid s, a) = P(\cdot \mid s, a)$ for every
$(s, a) \in K$, such that the following holds. Let $\Pi$ be the set of the stationary policies $\pi$
with $\pi(a \mid s) = b(a \mid s)$ for every $(s, a) \notin K$, and $V^\pi$ and $\widehat V^\pi$ the
values of $\pi$ in $P$ and in $\widehat P$ with discount $\gamma$. Every $\rho \in \Pi$ with
$\widehat V^\rho(0) \ge \widehat V^\pi(0)$ for every $\pi \in \Pi$ has
$V^\rho(0) = V^b(0) - \gamma / (2 (1 - \gamma))$.

The process $\widehat P$ is any process with transition probabilities, not an estimate from data
collected by $b$: the transitions are deterministic, and such data from the state $0$ visit the
state that $\widehat P$ changes and would show its transition exactly. The example shows that a
condition on the known pairs alone does not give a loss bound that vanishes with the error on the
known pairs.

Source: the class of policies and the rule are those of R. Laroche, P. Trichelair and R. Tachet des
Combes, *Safe Policy Improvement with Baseline Bootstrapping*, International Conference on Machine
Learning (ICML), 2019 (not read; unverified); the example is derived here. -/
theorem exists_loss_without_pooled_condition {γ : ℝ} (hγ : 1 / 2 < γ) (hγ1 : γ < 1) :
    ∃ hγ0 : 0 ≤ γ, ∃ (M M' : MDP (Fin 4) Bool ℝ) (hM : M.Stochastic) (hM' : M'.Stochastic)
      (b : StochasticPolicy (Fin 4) Bool) (K : Finset (Fin 4 × Bool)),
      M.reward = M'.reward ∧ (∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) ∧
      (∀ s a, (s, a) ∈ K → ∀ s', M'.prob s a s' = M.prob s a s') ∧
      ∀ ρ ∈ baselineClass b K,
        (∀ π ∈ baselineClass b K,
          stochValue M' γ hM' hγ0 hγ1 π 0 ≤ stochValue M' γ hM' hγ0 hγ1 ρ 0) →
        stochValue M γ hM hγ0 hγ1 ρ 0 = stochValue M γ hM hγ0 hγ1 b 0 - γ / (2 * (1 - γ)) := by
  have hγ0 : 0 ≤ γ := by linarith
  have hγpos : 0 < γ := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  refine ⟨hγ0, exTrue, exModel, exTrue_stochastic, exModel_stochastic,
    ofDet fun _ => false, univ.filter (fun p : Fin 4 × Bool => p.1 ≠ 1), rfl,
    fun s a => ?_, fun s a hK s' => ?_, fun ρ hρ hmax => ?_⟩
  · simp only [exTrue, exReward]
    split_ifs <;> norm_num
  · have hs : s ≠ 1 := (mem_filter.1 hK).2
    simp only [exTrue, exModel, hs, ↓reduceIte]
  · -- the policy that goes from state 0 to state 2
    have hτ : ofDet (fun s : Fin 4 => if s = 0 then true else false) ∈
        baselineClass (ofDet fun _ => false) (univ.filter (fun p : Fin 4 × Bool => p.1 ≠ 1)) := by
      intro s a hs
      have hs1 : s = 1 := by simpa using hs
      subst hs1
      simp [ofDet_prob]
    have h := hmax _ hτ
    rw [exModel_value, exModel_value] at h
    rw [exTrue_value, exTrue_value]
    have hpt : ρ.prob 0 true = 1 - ρ.prob 0 false := by
      have h2 := ρ.sum_prob 0
      rw [Fintype.sum_bool] at h2
      linarith
    have hf0 := ρ.prob_nonneg 0 false
    simp only [ofDet_prob, hpt] at h ⊢
    norm_num at h ⊢
    field_simp at h ⊢
    have hp : ρ.prob 0 false ≤ 0 := by
      by_contra hp
      have := mul_pos (lt_of_not_ge hp) (by linarith : (0 : ℝ) < 2 * γ - 1)
      nlinarith
    linarith

end Cslib.Algorithms.Lean.MarkovDecision.BaselineOnRareActions
