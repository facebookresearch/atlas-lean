/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.UCT
public import CSLibExt.MachineLearning.UCB1.PullCountBound

/-!
# UCT at one decision node is UCB1, and its suboptimal recommendations vanish

At a decision node whose children are leaves, UCT selects at each visit an action of largest
priority: $+\infty$ for an untried action, and otherwise $\bar X_a + 2 C_p \sqrt{\ln t / s_a}$,
where $t$ is the number of visits of the node so far, $s_a$ the number of plays of $a$ and
$\bar X_a$ the mean of their rewards, with ties broken toward the least action. Is this UCB1, and
how often does a most-played action, the usual recommendation, have a smaller mean than the best?

* `rootMenu`, `depthOneTable`, `depthOneArm`: UCT at one decision node with $K \ge 1$ actions, on
  reward stacks: the $m$-th play of action $a$ (counted from $0$) yields the reward $x_a(m)$.
* `episode_one`: for every simulator, exploration constant, discount, table and state, one UCT
  episode of horizon $1$ draws an outcome at the selected action and records its reward at that
  action.
* `depthOneArm_eq_ucb1Arm`: for $K \ge 1$ actions and $C_p = 1/\sqrt 2$, the plays of UCT at one
  decision node are those of UCB1 with index $\bar X_a + \sqrt{2 \ln t / s_a}$ that plays the
  actions in order first and then breaks ties toward the least action, on all reward stacks.
* `exists_stacks_of_mem_support_episodes`: for a simulator with one state whose $K \ge 1$ actions
  are all available, every table that UCT of horizon $1$ reaches after $n$ episodes is the table of
  UCT at one decision node on reward stacks of possible rewards, and its next selection is the
  action played there, the action of UCB1 with least-index ties when $C_p = 1/\sqrt 2$.
* `depthOneArm_count_le`: for $K \ge 1$ actions whose rewards are independent, identically
  distributed for each action and supported in $[0, 1]$, with means $\mu_a$, gaps
  $\Delta_a = \max_b \mu_b - \mu_a$ and $C_p = 1/\sqrt 2$, let $T_a(n)$ be the number of plays of
  $a$ among the first $n$ plays. Then $\mathbb{E}[T_a(n)] \le 8 \ln n / \Delta_a^2 + 1 + \pi^2/3$
  for every $n$ when $\Delta_a > 0$; for $n \ge 1$, the probability that some action with
  $\Delta_a > 0$ is among the most played is at most
  $\sum_{a : \Delta_a > 0} K \, \mathbb{E}[T_a(n)] / n$; and the probability tends to $0$ as
  $n \to \infty$.

**Reading.** At one decision node with independent rewards in $[0, 1]$, identically distributed for
each action, UCT with $C_p = 1/\sqrt 2$ is UCB1 with least-index ties, so every action with a
positive gap is played $O(\ln n)$ times in mean, and the probability that a most-played action has a
positive gap tends to $0$. On the episodes of UCT with horizon $1$, every reachable table is that of
the rule on reward stacks of possible rewards. This concerns one decision node, not the convergence
of UCT on deeper trees.

## References

* L. Kocsis and Cs. Szepesvári, *Bandit based Monte-Carlo planning*, Machine Learning: ECML 2006,
  Lecture Notes in Computer Science 4212 (2006).
* P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time analysis of the multiarmed bandit problem*,
  Machine Learning 47 (2002).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.UCT

open Cslib.MachineLearning.UCB1

variable {K : ℕ} [NeZero K]

/-- **The decision node with $K \ge 1$ actions.** One state and the $K$ actions $0, \dots, K - 1$,
all available.

Source: introduced here as notation. -/
def rootMenu (K : ℕ) [NeZero K] : Menu Unit (Fin K) := ⟨fun _ => univ, fun _ => univ_nonempty⟩

/-- **Statistics of UCT at one decision node on reward stacks.** For $K \ge 1$ actions, an
exploration constant $C_p \ge 0$ and reward stacks $x$, where the $m$-th play of action $a$ (counted
from $0$) yields $x_a(m)$, the statistics after $t$ plays are defined recursively: none at the
start, and after each play UCT selects the least action of largest priority, $+\infty$ for an
untried action and $\bar X_a + 2 C_p \sqrt{\ln t / s_a}$ otherwise, and adds one to the count of
that action and its next reward to its total.

Source: the selection rule and the statistics of UCT are those of L. Kocsis and Cs. Szepesvári,
*Bandit based Monte-Carlo planning*, Machine Learning: ECML 2006, Lecture Notes in Computer Science
4212 (2006); written here on reward stacks at one decision node. -/
def depthOneTable (c : ℝ≥0) (x : Fin K → ℕ → ℝ) : ℕ → Table Unit (Fin K)
  | 0 => empty
  | t + 1 =>
      let T := depthOneTable c x t
      let a := select (rootMenu K) c T 0 ()
      record T 0 () a (x a (T 0 () a).count)

/-- **Plays of UCT at one decision node on reward stacks.** For $K \ge 1$ actions, an exploration
constant $C_p \ge 0$ and reward stacks $x$, the action played after $t$ plays is the least action of
largest priority for the statistics after $t$ plays: $+\infty$ for an untried action and
$\bar X_a + 2 C_p \sqrt{\ln t / s_a}$ otherwise, where $s_a$ is the number of plays of $a$ and
$\bar X_a$ the mean of their rewards.

Source: the selection rule of UCT is that of L. Kocsis and Cs. Szepesvári, *Bandit based Monte-Carlo
planning*, Machine Learning: ECML 2006, Lecture Notes in Computer Science 4212 (2006); written here
on reward stacks at one decision node. -/
def depthOneArm (c : ℝ≥0) (x : Fin K → ℕ → ℝ) (t : ℕ) : Fin K :=
  select (rootMenu K) c (depthOneTable c x t) 0 ()

-- The table after `t` plays holds, for each action, its number of plays and the sum of their
-- rewards.
private lemma depthOneTable_root (c : ℝ≥0) (x : Fin K → ℕ → ℝ) (t : ℕ) (a : Fin K) :
    depthOneTable c x t 0 () a =
      ⟨Nat.count (depthOneArm c x · = a) t,
        ∑ m ∈ range (Nat.count (depthOneArm c x · = a) t), x a m⟩ := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    have hdef : depthOneTable c x (t + 1) = record (depthOneTable c x t) 0 () (depthOneArm c x t)
        (x (depthOneArm c x t) (depthOneTable c x t 0 () (depthOneArm c x t)).count) := rfl
    rw [hdef]
    by_cases ha : depthOneArm c x t = a
    · subst ha
      rw [record_same, ih, Nat.count_succ]
      simp [Stats.observe, Finset.sum_range_succ]
    · rw [record_other _ _ (by simp [Ne.symm ha]), ih, Nat.count_succ]
      simp [ha]

omit [NeZero K] in
-- The plays of the actions add up to the number of plays.
private lemma sum_count {f : ℕ → Fin K} (t : ℕ) : ∑ a, Nat.count (f · = a) t = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Nat.count_succ, Finset.sum_add_distrib, ih]
    simp

omit [NeZero K] in
-- The counts of plays before time `t` depend only on the plays before `t`.
private lemma count_congr {f g : ℕ → Fin K} {t : ℕ} (h : ∀ u < t, f u = g u) (a : Fin K) :
    Nat.count (f · = a) t = Nat.count (g · = a) t := by
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  ext u
  simp only [mem_filter, mem_range]
  exact ⟨fun ⟨hu, he⟩ => ⟨hu, (h u hu).symm.trans he⟩, fun ⟨hu, he⟩ => ⟨hu, (h u hu).trans he⟩⟩

omit [NeZero K] in
-- No play before `t` is a count `0`.
private lemma count_eq_zero_iff {f : ℕ → Fin K} {t : ℕ} (a : Fin K) :
    Nat.count (f · = a) t = 0 ↔ ∀ u < t, f u ≠ a := by
  simp only [Nat.count_eq_card_filter_range, card_eq_zero, filter_eq_empty_iff, mem_range]

-- An action of largest priority that precedes every other such action is the selected one.
private lemma select_eq_of_least {S A : Type*} [LinearOrder A] (P : Menu S A) (c : ℝ≥0)
    (T : Table S A) (d : ℕ) (s : S) {a₀ : A} (ha₀ : a₀ ∈ P.actions s)
    (hmax : ∀ b ∈ P.actions s, priority c (visits P T d s) (T d s b) ≤
      priority c (visits P T d s) (T d s a₀))
    (hleast : ∀ b ∈ P.actions s, priority c (visits P T d s) (T d s b) =
      priority c (visits P T d s) (T d s a₀) → a₀ ≤ b) :
    select P c T d s = a₀ := by
  obtain ⟨hmem, hspec⟩ := select_spec P c T d s
  obtain ⟨h1, h2⟩ := hspec a₀ ha₀
  have heq := le_antisymm (hmax _ hmem) h1
  exact le_antisymm (h2 heq.symm) (hleast _ hmem heq)

-- The plays of least-index UCB1, unfolded.
private lemma ucb1Arm_eq (x : Fin K → ℕ → ℝ) (t : ℕ) :
    ucb1Arm x t = if h : t < K then ⟨t, h⟩ else
      ((List.finRange K).argmax
        (ucb1Index x t fun j ↦ Nat.count (ucb1Arm x · = j) t)).getD 0 := by
  have hc : (fun j ↦ ((range t).attach.filter fun u ↦ ucb1Arm x u.1 = j).card) =
      fun j ↦ Nat.count (ucb1Arm x · = j) t := by
    funext j
    rw [Nat.count_eq_card_filter_range, filter_attach (fun u ↦ ucb1Arm x u = j), card_map,
      card_attach]
  rw [ucb1Arm, hc]

/-- **For $K \ge 1$ actions and $C_p = 1/\sqrt 2$, UCT at one decision node plays as UCB1 with
least-index ties, on all reward stacks.** Let $K \ge 1$, let $C_p \ge 0$ with $2 C_p = \sqrt 2$, and
let $x$ be reward stacks, the $m$-th play of action $a$ yielding $x_a(m)$. After $t$ plays, UCT at
one decision node plays the same action as UCB1 that plays action $t$ when $t < K$ and otherwise the
least action maximizing $\bar X_a + \sqrt{2 \ln t / s_a}$, where $s_a$ is the number of plays of $a$
so far and $\bar X_a$ the mean of their rewards.

Source: in substance, that UCT at depth one is UCB1 for $C_p = 1/\sqrt 2$ is in L. Kocsis and
Cs. Szepesvári, *Bandit based Monte-Carlo planning*, Machine Learning: ECML 2006, Lecture Notes in
Computer Science 4212 (2006), which takes UCB1 from P. Auer, N. Cesa-Bianchi and P. Fischer,
*Finite-time analysis of the multiarmed bandit problem*, Machine Learning 47 (2002). Derived here:
the proof, for these rules of initialization and of ties. -/
theorem depthOneArm_eq_ucb1Arm {c : ℝ≥0} (hc : 2 * (c : ℝ) = √2) (x : Fin K → ℕ → ℝ) :
    depthOneArm c x = ucb1Arm x := by
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  have hcnt : ∀ a, Nat.count (depthOneArm c x · = a) t = Nat.count (ucb1Arm x · = a) t :=
    count_congr ih
  have hvis : visits (rootMenu K) (depthOneTable c x t) 0 () = t := by
    simp only [visits, rootMenu, depthOneTable_root]
    exact sum_count t
  have hroot := depthOneTable_root c x t
  rw [depthOneArm, ucb1Arm_eq]
  by_cases ht : t < K
  · rw [dite_eq_left ht]
    -- before every action is tried, the least untried action is selected
    have hzero : ∀ a : Fin K, Nat.count (ucb1Arm x · = a) t = 0 ↔ t ≤ a := by
      intro a
      rw [count_eq_zero_iff]
      constructor
      · intro h
        by_contra hlt
        push Not at hlt
        refine h a hlt ?_
        rw [ucb1Arm_eq, dite_eq_left (lt_trans hlt ht)]
      · intro h u hu
        rw [ucb1Arm_eq, dite_eq_left (lt_trans hu ht)]
        intro he
        have := congrArg Fin.val he
        simp at this
        omega
    have hpri : ∀ a : Fin K, priority c (visits (rootMenu K) (depthOneTable c x t) 0 ())
        (depthOneTable c x t 0 () a) = ⊤ ↔ t ≤ a := by
      intro a
      rw [hroot, priority, hcnt, ← hzero]
      constructor
      · intro h
        by_contra hne
        rw [ite_eq_right hne] at h
        exact WithTop.coe_ne_top h
      · intro h
        rw [ite_eq_left h]
    refine select_eq_of_least _ _ _ _ _ (mem_univ _) (fun b _ => ?_) (fun b _ hb => ?_)
    · rw [(hpri ⟨t, ht⟩).2 le_rfl]
      exact le_top
    · rw [(hpri ⟨t, ht⟩).2 le_rfl, hpri] at hb
      exact hb
  · rw [dite_eq_right ht]
    push Not at ht
    set cnt : Fin K → ℕ := fun j ↦ Nat.count (ucb1Arm x · = j) t with hcntdef
    -- after the first plays every action has been tried
    have hpos : ∀ a : Fin K, 0 < cnt a := by
      intro a
      have hA : ucb1Arm x a = a := by rw [ucb1Arm_eq, dite_eq_left a.isLt]
      exact (Nat.zero_le _).trans_lt (Nat.count_strict_mono hA (lt_of_lt_of_le a.isLt ht))
    have hP : ∀ a : Fin K, priority c (visits (rootMenu K) (depthOneTable c x t) 0 ())
        (depthOneTable c x t 0 () a) = ↑(ucb1Index x t cnt a) := by
      intro a
      rw [hroot, hvis, priority, hcnt, ite_eq_right (hpos a).ne']
      congr 1
      simp only [Stats.mean, ucb1Index, hcntdef]
      congr 1
      rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← hc]
    obtain ⟨m, hm⟩ : ∃ m, (List.finRange K).argmax (ucb1Index x t cnt) = some m :=
      Option.ne_none_iff_exists'.mp (by simp [List.argmax_eq_none, NeZero.ne K])
    obtain ⟨-, h1, h2⟩ := List.argmax_eq_some_iff.mp hm
    rw [hm, Option.getD_some]
    refine select_eq_of_least _ _ _ _ _ (mem_univ _) (fun b _ => ?_) (fun b _ hb => ?_)
    · rw [hP b, hP m]
      exact WithTop.coe_le_coe.mpr (h1 b (List.mem_finRange b))
    · rw [hP b, hP m] at hb
      have := h2 b (List.mem_finRange b) (WithTop.coe_eq_coe.mp hb).ge
      simp only [List.idxOf_finRange] at this
      exact Fin.le_iff_val_le_val.mpr this

/-- **One UCT episode of horizon $1$ draws an outcome at the selected action and records its reward
there.** For a simulator that gives each state a nonempty finite set of available actions and, for
each action, a law of the next state and the reward, an exploration constant $C_p \ge 0$, a discount
$\gamma$, statistics $T$ and a state $s$, the episode with $1$ step left at depth $0$ selects the
action $a$ of UCT for $T$ at $s$, draws an outcome $(s', r)$ from the law at $(s, a)$, and returns
the reward $r$ and the statistics $T$ with $1$ added to the count and $r$ to the total at depth $0$,
state $s$ and action $a$.

Source: the episode of UCT is that of L. Kocsis and Cs. Szepesvári, *Bandit based Monte-Carlo
planning*, Machine Learning: ECML 2006, Lecture Notes in Computer Science 4212 (2006). Derived here:
the statement for horizon $1$, with its proof. -/
theorem episode_one {S A : Type*} [LinearOrder A] (P : Simulator S A) (c : ℝ≥0) (γ : ℝ)
    (T : Table S A) (s : S) :
    episode P c γ T 1 0 s = (P.draw s (select P.toMenu c T 0 s)).map
      fun z => (z.2, record T 0 s (select P.toMenu c T 0 s) z.2) := by
  simp only [episode, PMF.pure_map, mul_zero, add_zero]
  rfl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **For $K \ge 1$ actions with independent rewards in $[0, 1]$, identically distributed for each
action, UCT at one decision node with $C_p = 1/\sqrt 2$ plays each action with a positive gap at
most $8 \ln n / \Delta_a^2 + 1 + \pi^2/3$ times in mean, and a most-played action has a positive gap
with probability at most $\sum_{a : \Delta_a > 0} K \, \mathbb{E}[T_a(n)] / n$ for $n \ge 1$, a
probability that tends to $0$.** Let $K \ge 1$, let $C_p \ge 0$ with $2 C_p = \sqrt 2$, and let the
rewards form reward stacks on a probability space: the $m$-th play of action $a$ yields $X_a(m)$,
the rewards $X_a(m)$ are independent and measurable, and those of action $a$ have a law $\nu_a$
supported in $[0, 1]$, with mean $\mu_a$. Let $\Delta_a = \max_b \mu_b - \mu_a$ and let $T_a(n)$ be
the number of plays of $a$ among the first $n$ plays of UCT at one decision node. Then:

1. for every action $a$ with $\Delta_a > 0$ and every $n$,
   $\mathbb{E}[T_a(n)] \le 8 \ln n / \Delta_a^2 + 1 + \pi^2/3$, with $\ln 0 = 0$;
2. for every $n \ge 1$, the probability that some action $a$ with $\Delta_a > 0$ satisfies
   $T_b(n) \le T_a(n)$ for every $b$ is at most
   $\sum_{a : \Delta_a > 0} K \, \mathbb{E}[T_a(n)] / n$;
3. the probability of item 2 tends to $0$ as $n \to \infty$.

Source: in substance, item 1 is the bound of P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time
analysis of the multiarmed bandit problem*, Machine Learning 47 (2002), applied to UCT at depth one
as in L. Kocsis and Cs. Szepesvári, *Bandit based Monte-Carlo planning*, Machine Learning: ECML
2006, Lecture Notes in Computer Science 4212 (2006). Derived here: items 2 and 3, with their
proofs. -/
theorem depthOneArm_count_le {c : ℝ≥0} (hc : 2 * (c : ℝ) = √2) {X : Fin K → ℕ → Ω → ℝ}
    {ν : Fin K → Measure ℝ} (hmeas : ∀ j m, Measurable (X j m))
    (hindep : iIndepFun (fun p : Fin K × ℕ ↦ X p.1 p.2) P)
    (hlaw : ∀ j m, P.map (X j m) = ν j) (hsupp : ∀ j, ∀ᵐ r ∂ν j, r ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i : Fin K, 0 < (⨆ j, ∫ r, r ∂ν j) - ∫ r, r ∂ν i → ∀ n : ℕ,
      ∫ ω, (Nat.count (depthOneArm c (fun j m ↦ X j m ω) · = i) n : ℝ) ∂P ≤
        8 * log n / ((⨆ j, ∫ r, r ∂ν j) - ∫ r, r ∂ν i) ^ 2 + 1 + π ^ 2 / 3) ∧
    (∀ n : ℕ, 1 ≤ n →
      P.real {ω | ∃ a, 0 < (⨆ j, ∫ r, r ∂ν j) - ∫ r, r ∂ν a ∧
        ∀ b, Nat.count (depthOneArm c (fun j m ↦ X j m ω) · = b) n ≤
          Nat.count (depthOneArm c (fun j m ↦ X j m ω) · = a) n} ≤
      ∑ a ∈ univ.filter (fun a => 0 < (⨆ j, ∫ r, r ∂ν j) - ∫ r, r ∂ν a),
        K * (∫ ω, (Nat.count (depthOneArm c (fun j m ↦ X j m ω) · = a) n : ℝ) ∂P) / n) ∧
    Filter.Tendsto (fun n : ℕ => P.real {ω | ∃ a, 0 < (⨆ j, ∫ r, r ∂ν j) - ∫ r, r ∂ν a ∧
        ∀ b, Nat.count (depthOneArm c (fun j m ↦ X j m ω) · = b) n ≤
          Nat.count (depthOneArm c (fun j m ↦ X j m ω) · = a) n}) Filter.atTop (nhds 0) := by
  set Δ : Fin K → ℝ := fun i => (⨆ j, ∫ r, r ∂ν j) - ∫ r, r ∂ν i with hΔ
  set N : ℕ → Fin K → Ω → ℕ := fun n i ω => Nat.count (depthOneArm c (fun j m ↦ X j m ω) · = i) n
    with hN
  have hXm : Measurable fun ω => (fun j m => X j m ω : Fin K → ℕ → ℝ) :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun m => hmeas j m
  have hA : ∀ ω, IsUCB1Run (fun j m ↦ X j m ω) (depthOneArm c (fun j m ↦ X j m ω)) := fun ω => by
    rw [depthOneArm_eq_ucb1Arm hc]
    exact isUCB1Run_ucb1Arm _
  have hAm : ∀ t, Measurable fun ω ↦ depthOneArm c (fun j m ↦ X j m ω) t := fun t => by
    simp_rw [depthOneArm_eq_ucb1Arm hc]
    exact (measurable_ucb1Arm t).comp hXm
  have hbound : ∀ i, 0 < Δ i → ∀ n : ℕ, ∫ ω, (N n i ω : ℝ) ∂P ≤
      8 * log n / Δ i ^ 2 + 1 + π ^ 2 / 3 :=
    fun i hi n => integral_count_le hmeas hindep hlaw hsupp hA hAm hi n
  have hNm : ∀ n i, Measurable fun ω => (N n i ω : ℝ) := by
    intro n i
    simp only [hN, Nat.count_eq_card_filter_range, card_filter]
    push_cast
    exact Finset.measurable_sum _ fun u _ ↦
      Measurable.ite (measurableSet_eq_fun (hAm u) measurable_const) measurable_const
        measurable_const
  have hNint : ∀ n i, Integrable (fun ω => (N n i ω : ℝ)) P := fun n i =>
    Integrable.of_bound (hNm n i).aestronglyMeasurable (n : ℝ) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.count_le _)
  -- Markov's inequality for a count of at least `n / K`
  have hmarkov : ∀ n : ℕ, 1 ≤ n → ∀ a, P.real {ω | (n : ℝ) ≤ K * N n a ω} ≤
      K * (∫ ω, (N n a ω : ℝ) ∂P) / n := by
    intro n hn a
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => (K : ℝ) * N n a ω)
      (ae_of_all _ fun ω => by positivity) ((hNint n a).const_mul _) n
    rw [integral_const_mul] at h
    rw [le_div_iff₀ hnpos]
    linarith
  -- a most played action has at least `n / K` plays
  have hsub : ∀ n, {ω | ∃ a, 0 < Δ a ∧ ∀ b, N n b ω ≤ N n a ω} ⊆
      ⋃ a ∈ univ.filter (fun a => 0 < Δ a), {ω | (n : ℝ) ≤ K * N n a ω} := by
    intro n ω ⟨a, ha, hmax⟩
    refine Set.mem_biUnion (mem_filter.mpr ⟨mem_univ a, ha⟩) ?_
    have hs : ∑ b, N n b ω = n := sum_count n
    have hle : ∑ b, N n b ω ≤ K * N n a ω := by
      simpa using Finset.sum_le_card_nsmul univ (fun b => N n b ω) (N n a ω)
        (fun b _ => hmax b)
    show (n : ℝ) ≤ K * N n a ω
    exact_mod_cast hs ▸ hle
  have hmain : ∀ n : ℕ, 1 ≤ n → P.real {ω | ∃ a, 0 < Δ a ∧ ∀ b, N n b ω ≤ N n a ω} ≤
      ∑ a ∈ univ.filter (fun a => 0 < Δ a), K * (∫ ω, (N n a ω : ℝ) ∂P) / n := fun n hn =>
    (measureReal_mono (hsub n) (measure_ne_top P _)).trans
      ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun a _ => hmarkov n hn a))
  refine ⟨hbound, hmain, ?_⟩
  -- the bound tends to zero
  set g : ℕ → ℝ := fun n => ∑ a ∈ univ.filter (fun a => 0 < Δ a),
    (K * (8 / Δ a ^ 2) * (log n / n) + K * (1 + π ^ 2 / 3) * (1 / n)) with hg
  have hlog : Filter.Tendsto (fun n : ℕ => log n / n) Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simp only [pow_one, one_mul, add_zero] at h
    exact h
  have hg0 : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have : (0 : ℝ) = ∑ a ∈ univ.filter (fun a => 0 < Δ a),
        (K * (8 / Δ a ^ 2) * 0 + K * (1 + π ^ 2 / 3) * 0) := by simp
    rw [this]
    exact tendsto_finsetSum _ fun a _ =>
      ((hlog.const_mul _).add (tendsto_one_div_atTop_nhds_zero_nat.const_mul _))
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => measureReal_nonneg) ?_ hg0
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  refine (hmain n hn).trans (Finset.sum_le_sum fun a ha => ?_)
  have hΔa : 0 < Δ a := (mem_filter.mp ha).2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := hbound a hΔa n
  rw [div_le_iff₀ hnpos]
  have e : (K * (8 / Δ a ^ 2) * (log n / n) + K * (1 + π ^ 2 / 3) * (1 / n)) * n =
      K * (8 * log n / Δ a ^ 2 + 1 + π ^ 2 / 3) := by
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

omit [NeZero K] in
-- A simulator whose actions are all available has the menu of the decision node.
private lemma toMenu_eq (P : Simulator Unit (Fin K)) (hP : ∀ s, P.actions s = univ) [NeZero K] :
    P.toMenu = rootMenu K := by
  obtain ⟨⟨act, ne⟩, draw⟩ := P
  simp only [rootMenu]
  congr
  funext s
  exact hP s

-- Stacks that agree on the rewards used before `n` give the same statistics up to `n`.
private lemma depthOneTable_congr {c : ℝ≥0} {x x' : Fin K → ℕ → ℝ} {n : ℕ}
    (h : ∀ a m, m < Nat.count (depthOneArm c x · = a) n → x a m = x' a m) :
    ∀ t ≤ n, depthOneTable c x t = depthOneTable c x' t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hT := ih (by omega)
    have hA : depthOneArm c x t = depthOneArm c x' t := by simp only [depthOneArm, hT]
    have hdef : ∀ y : Fin K → ℕ → ℝ, depthOneTable c y (t + 1) =
        record (depthOneTable c y t) 0 () (depthOneArm c y t)
          (y (depthOneArm c y t) (depthOneTable c y t 0 () (depthOneArm c y t)).count) :=
      fun _ => rfl
    rw [hdef x, hdef x', ← hT, ← hA]
    congr 1
    apply h
    rw [depthOneTable_root]
    exact ((Nat.count_lt_count_succ_iff (p := fun u => depthOneArm c x u = depthOneArm c x t)).mpr
      rfl).trans_le (Nat.count_monotone _ ht)

/-- **For a simulator with one state whose $K \ge 1$ actions are all available, every table that UCT
of horizon $1$ reaches after $n$ episodes is the table of UCT at one decision node on reward stacks
of possible rewards, and its next selection is the action played there, which is the action of UCB1
with least-index ties when $2 C_p = \sqrt 2$.** Let $K \ge 1$, let a simulator have one state and
the actions $0, \dots, K - 1$, all available, with a law of the next state and the reward for each
action, let $C_p \ge 0$, let $\gamma$ be real and let $n \ge 0$. For every table of statistics to
which the law of UCT after $n$ episodes of horizon $1$ gives positive probability, there are reward
stacks $x$, each entry $x_a(m)$ a reward to which the law of action $a$ gives positive probability,
such that:

1. the table is the table of UCT at one decision node on $x$ after $n$ plays;
2. the action that UCT selects for the table is the action played on $x$ after $n$ plays;
3. if $2 C_p = \sqrt 2$, this action is the one that UCB1 plays on $x$ after $n$ plays when it plays
   the actions in order first and then the least maximizer of $\bar X_a + \sqrt{2 \ln t / s_a}$.

Source: the episodes of UCT are those of L. Kocsis and Cs. Szepesvári, *Bandit based Monte-Carlo
planning*, Machine Learning: ECML 2006, Lecture Notes in Computer Science 4212 (2006); derived here:
the statement, with its proof. -/
theorem exists_stacks_of_mem_support_episodes (P : Simulator Unit (Fin K))
    (hP : ∀ s, P.actions s = univ) (c : ℝ≥0) (γ : ℝ) {n : ℕ} {T : Table Unit (Fin K)}
    (hT : T ∈ (episodes P c γ 1 () n).support) :
    ∃ x : Fin K → ℕ → ℝ, (∀ a m, ∃ s, (s, x a m) ∈ (P.draw () a).support) ∧
      T = depthOneTable c x n ∧ select P.toMenu c T 0 () = depthOneArm c x n ∧
      (2 * (c : ℝ) = √2 → select P.toMenu c T 0 () = ucb1Arm x n) := by
  classical
  have hmenu := toMenu_eq P hP
  suffices H : ∃ x : Fin K → ℕ → ℝ, (∀ a m, ∃ s, (s, x a m) ∈ (P.draw () a).support) ∧
      T = depthOneTable c x n by
    obtain ⟨x, hx, rfl⟩ := H
    have hsel : select P.toMenu c (depthOneTable c x n) 0 () = depthOneArm c x n := by
      rw [hmenu]; rfl
    exact ⟨x, hx, rfl, hsel, fun hc => hsel.trans (congrFun (depthOneArm_eq_ucb1Arm hc x) n)⟩
  induction n generalizing T with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hT
    have hne : ∀ a, ∃ z, z ∈ (P.draw () a).support := fun a => (P.draw () a).support_nonempty
    choose z hz using hne
    exact ⟨fun a _ => (z a).2, fun a _ => ⟨(z a).1, hz a⟩, rfl⟩
  | succ n ih =>
    obtain ⟨U, hU, hm⟩ := (PMF.mem_support_bind_iff ..).mp hT
    obtain ⟨x, hx, rfl⟩ := ih hU
    rw [PMF.map, episode_one, PMF.bind_pure_comp, PMF.map_comp] at hm
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
    set a := select P.toMenu c (depthOneTable c x n) 0 () with ha
    have ha' : a = depthOneArm c x n := by rw [ha, hmenu]; rfl
    set N := Nat.count (depthOneArm c x · = a) n with hN
    let x' : Fin K → ℕ → ℝ := Function.update x a (Function.update (x a) N z.2)
    have hagree : ∀ b m, m < Nat.count (depthOneArm c x · = b) n → x b m = x' b m := by
      intro b m hm
      by_cases hb : b = a
      · subst hb
        simp only [x', Function.update_self]
        rw [Function.update_of_ne (by omega)]
      · simp only [x', Function.update_of_ne hb]
    have htabs := depthOneTable_congr hagree
    have htab := htabs n le_rfl
    have harm : depthOneArm c x' n = a := by rw [ha', depthOneArm, depthOneArm, htab]
    refine ⟨x', fun b m => ?_, ?_⟩
    · by_cases hb : b = a
      · subst hb
        by_cases hm : m = N
        · subst hm
          exact ⟨z.1, by simp only [x', Function.update_self]; exact hz⟩
        · simp only [x', Function.update_self, Function.update_of_ne hm]
          exact hx _ m
      · simp only [x', Function.update_of_ne hb]
        exact hx b m
    · have hcount : (depthOneTable c x' n 0 () a).count = N := by
        rw [depthOneTable_root]
        exact count_congr (fun u hu => by simp only [depthOneArm, htabs u hu.le]) a
      show record (depthOneTable c x n) 0 () a z.2 = record (depthOneTable c x' n) 0 ()
        (depthOneArm c x' n)
          (x' (depthOneArm c x' n) (depthOneTable c x' n 0 () (depthOneArm c x' n)).count)
      rw [harm, hcount, ← htab]
      simp only [x', Function.update_self]

end Cslib.Algorithms.Lean.MarkovDecision.UCT
