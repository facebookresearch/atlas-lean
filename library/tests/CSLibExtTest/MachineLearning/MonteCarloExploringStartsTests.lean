/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.MonteCarloExploringStarts
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.UniformOn
import Mathlib.Tactic.IntervalCases

/-!
# Tests for Monte Carlo control with exploring starts

Two states and two actions, both `false` and `true`: the reward is `1` when the action equals the
state and `0` otherwise, and every action leads to each state with probability `1/2`. The horizon
is `2` and the discount is `1`. The starts run through the eight triples with one or two steps to
go in a fixed cyclic order. The coins are fair and independent, on `ℕ → Bool` with the product
measure, and the filtration is that of the first coins.

The episode `n` gets the reward of its first action and, with two steps to go, moves to the state
given by the coin `n + 1` and gets the reward of the action that is greedy for the current
estimates. The returns are defined by recursion on the episodes. Every hypothesis of the theorem is
proved, and the conclusion follows: the estimates converge to the action values of the backward
recursion, and the greedy policies are optimal from some episode on.
-/

@[expose] public section

namespace Cslib.MachineLearning.MonteCarloExploringStartsTests

open Finset Filter MeasureTheory ProbabilityTheory Topology
open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon
open Cslib.MachineLearning.MonteCarloExploringStarts

-- The reward is `1` when the action equals the state; every action leads to each state with
-- probability `1/2`.
private noncomputable def M : MDP Bool Bool ℝ where
  reward s a := if s = a then 1 else 0
  prob _ _ _ := 1 / 2

private lemma reward_nonneg (s a : Bool) : 0 ≤ M.reward s a := by
  simp only [M]; split_ifs <;> norm_num

private lemma reward_le_one (s a : Bool) : M.reward s a ≤ 1 := by
  simp only [M]; split_ifs <;> norm_num

-- The starts: the eight triples with one or two steps to go, in a fixed cyclic order.
private def start (n : ℕ) : ℕ × Bool × Bool :=
  (n % 8 / 4 + 1, decide (n % 4 / 2 = 1), decide (n % 2 = 1))

private lemma start_add (N n : ℕ) : start (8 * N + n) = start n := by
  have h1 : (8 * N + n) % 8 = n % 8 := by omega
  have h2 : (8 * N + n) % 4 = n % 4 := by omega
  have h3 : (8 * N + n) % 2 = n % 2 := by omega
  simp only [start, h1, h2, h3]

private lemma frequently_start (h : ℕ) (s a : Bool) (h1 : 1 ≤ h) (h2 : h ≤ 2) :
    ∃ᶠ n in atTop, start n = (h, s, a) := by
  obtain ⟨i, hi⟩ : ∃ i, start i = (h, s, a) := by
    interval_cases h <;> cases s <;> cases a
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
  exact frequently_atTop.2 fun N => ⟨8 * N + i, by omega, by rw [start_add, hi]⟩

private lemma start_fst (n : ℕ) : (start n).1 = 1 ∨ (start n).1 = 2 := by
  simp only [start]
  omega

-- An action that maximizes `q`.
private noncomputable def best (q : Bool → ℝ) : Bool := if q true ≤ q false then false else true

private lemma le_best (q : Bool → ℝ) (a : Bool) : q a ≤ q (best q) := by
  unfold best
  split_ifs with h <;> cases a <;> first | exact le_rfl | exact h | exact (not_le.1 h).le

-- The return of the episode `n` on the coins `ω`.
private noncomputable def ret (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  M.reward (start n).2.1 (start n).2.2 +
    if (start n).1 = 2 then
      M.reward (ω (n + 1)) (best fun a =>
        estimate start (fun m => if _hm : m < n then ret ω m else 0) n 1 (ω (n + 1)) a)
    else 0
termination_by n

-- The greedy policy of the episode `n`.
private noncomputable def policy (n : ℕ) (ω : ℕ → Bool) (k : ℕ) (s : Bool) : Bool :=
  best fun a => estimate start (ret ω) n k s a

private lemma estimate_trunc (ω : ℕ → Bool) (n : ℕ) :
    estimate start (fun m => if _hm : m < n then ret ω m else 0) n = estimate start (ret ω) n := by
  funext k s a
  unfold estimate
  congr 1
  exact sum_congr rfl fun m hm => by simp [mem_range.1 hm]

private lemma ret_eq (ω : ℕ → Bool) (n : ℕ) :
    ret ω n = M.reward (start n).2.1 (start n).2.2 +
      if (start n).1 = 2 then M.reward (ω (n + 1)) (policy n ω 1 (ω (n + 1))) else 0 := by
  rw [ret, estimate_trunc]
  rfl

private lemma abs_ret_le (ω : ℕ → Bool) (n : ℕ) : |ret ω n| ≤ 2 := by
  rw [ret_eq]
  have h1 := reward_nonneg (start n).2.1 (start n).2.2
  have h2 := reward_le_one (start n).2.1 (start n).2.2
  split_ifs
  · have h3 := reward_nonneg (ω (n + 1)) (policy n ω 1 (ω (n + 1)))
    have h4 := reward_le_one (ω (n + 1)) (policy n ω 1 (ω (n + 1)))
    rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

-- The return of the episode `n` depends only on the coins up to `n + 1`.
private lemma ret_congr (n : ℕ) :
    ∀ ω ω' : ℕ → Bool, (∀ i ≤ n + 1, ω i = ω' i) → ret ω n = ret ω' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ω ω' h
    have hest : estimate start (ret ω) n = estimate start (ret ω') n := by
      funext k s a
      unfold estimate
      congr 1
      refine sum_congr rfl fun m hm => ?_
      have hm' := mem_range.1 hm
      rw [ih m hm' ω ω' fun i hi => h i (by omega)]
    rw [ret_eq, ret_eq, h (n + 1) le_rfl]
    simp only [policy, hest]

-- The greedy policy of the episode `n` depends only on the coins up to `n`.
private lemma policy_congr (n : ℕ) (ω ω' : ℕ → Bool) (h : ∀ i ≤ n, ω i = ω' i) :
    policy n ω = policy n ω' := by
  have hest : estimate start (ret ω) n = estimate start (ret ω') n := by
    funext k s a
    unfold estimate
    congr 1
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_range.1 hm
    rw [ret_congr m ω ω' fun i hi => h i (by omega)]
  funext k s
  simp only [policy, hest]

-- A function of the coins that depends only on the coins up to `n` is measurable for the
-- filtration of the first coins.
private lemma measurable_of_congr {n : ℕ} {f : (ℕ → Bool) → ℝ}
    (hf : ∀ ω ω', (∀ i ≤ n, ω i = ω' i) → f ω = f ω') :
    Measurable[Filtration.piLE n] f := by
  set g : ((i : Finset.Iic n) → Bool) → ℝ := fun v =>
    f fun i => if hi : i ≤ n then v ⟨i, Finset.mem_Iic.2 hi⟩ else false
  have e : f = g ∘ Preorder.frestrictLe n := by
    funext ω
    refine hf _ _ fun i hi => ?_
    change ω i = if hi' : i ≤ n then Preorder.frestrictLe n ω ⟨i, Finset.mem_Iic.2 hi'⟩ else false
    rw [dite_eq_left hi]
    rfl
  rw [e, Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_of_countable g).comp (comap_measurable _)

-- Fair independent coins.
private noncomputable def P : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => uniformOn (Set.univ : Set Bool)

private instance : IsProbabilityMeasure P := by
  unfold P
  infer_instance

private lemma measureReal_coin (n : ℕ) (b : Bool) : P.real {ω | ω (n + 1) = b} = 1 / 2 := by
  have hpre : {ω : ℕ → Bool | ω (n + 1) = b} = (fun ω : ℕ → Bool => ω (n + 1)) ⁻¹' {b} := rfl
  have hmap : P.map (fun ω : ℕ → Bool => ω (n + 1)) = uniformOn Set.univ :=
    Measure.infinitePi_map_eval _ (n + 1)
  have hP : P ((fun ω : ℕ → Bool => ω (n + 1)) ⁻¹' {b}) = uniformOn Set.univ {b} := by
    rw [← hmap, Measure.map_apply (measurable_pi_apply (n + 1)) (measurableSet_singleton b)]
  rw [hpre, measureReal_def, hP, uniformOn_univ, Measure.count_singleton]
  simp

-- Given the first `n + 1` coins, the coin `n + 1` is fair.
private lemma condExp_coin (n : ℕ) (b : Bool) :
    P[{ω | ω (n + 1) = b}.indicator 1 | Filtration.piLE n] =ᵐ[P] fun _ => (1 / 2 : ℝ) := by
  have hind : iIndepFun (fun i (ω : ℕ → Bool) => ω i) P :=
    iIndepFun_infinitePi (P := fun _ => uniformOn (Set.univ : Set Bool)) fun _ => measurable_id
  have h2 := hind.indepFun_finset (Finset.Iic n) {n + 1} (by simp) fun i => measurable_pi_apply i
  set m₁ := MeasurableSpace.comap (fun (ω : ℕ → Bool) (i : ({n + 1} : Finset ℕ)) => ω i)
    MeasurableSpace.pi
  have hle₁ : m₁ ≤ MeasurableSpace.pi := Measurable.comap_le (by fun_prop)
  have hindep : Indep m₁ (Filtration.piLE n) P := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact h2.symm
  have hset : MeasurableSet[m₁] {ω : ℕ → Bool | ω (n + 1) = b} :=
    ⟨{v | v ⟨n + 1, mem_singleton_self _⟩ = b}, measurableSet_eq_fun (measurable_pi_apply _)
      measurable_const, rfl⟩
  have hmeas : StronglyMeasurable[m₁] ({ω : ℕ → Bool | ω (n + 1) = b}.indicator
      (1 : (ℕ → Bool) → ℝ)) := stronglyMeasurable_const.indicator hset
  refine (condExp_indep_eq hle₁ ((Filtration.piLE).le n) hmeas hindep).trans
    (EventuallyEq.of_eq ?_)
  funext ω
  rw [integral_indicator_one (hle₁ _ hset)]
  exact measureReal_coin n b

-- The conditional mean of a return is the action value of the greedy policy.
private lemma condExp_ret (n : ℕ) :
    P[fun ω => ret ω n | Filtration.piLE n] =ᵐ[P] fun ω => qValue M 1
      (finiteHorizonPolicyValue M 1 (policy n ω) ((start n).1 - 1)) (start n).2.1
        (start n).2.2 := by
  rcases start_fst n with h1 | h2
  · have hret : (fun ω => ret ω n) = fun _ => M.reward (start n).2.1 (start n).2.2 := by
      funext ω
      simp only [ret_eq, show ¬(start n).1 = 2 by omega, ↓reduceIte, add_zero]
    rw [hret, condExp_const ((Filtration.piLE).le n)]
    refine EventuallyEq.of_eq (funext fun ω => ?_)
    rw [h1]
    simp [qValue, finiteHorizonPolicyValue]
  · set f : Bool → (ℕ → Bool) → ℝ := fun b ω => M.reward b (policy n ω 1 b)
    have hf : ∀ b, StronglyMeasurable[Filtration.piLE n] (f b) := fun b =>
      (measurable_of_congr fun ω ω' h => by simp only [f, policy_congr n ω ω' h]).stronglyMeasurable
    have hfb : ∀ b, ∀ᵐ ω ∂P, ‖f b ω‖ ≤ 1 := fun b => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [reward_nonneg b (policy n ω 1 b), reward_le_one b (policy n ω 1 b)]
    set ind : Bool → (ℕ → Bool) → ℝ := fun b => {ω | ω (n + 1) = b}.indicator 1
    have hindm : ∀ b, MeasurableSet {ω : ℕ → Bool | ω (n + 1) = b} := fun b =>
      measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    have hindint : ∀ b, Integrable (ind b) P := fun b =>
      (integrable_const (1 : ℝ)).indicator (hindm b)
    have hfint : ∀ b, Integrable (f b * ind b) P := fun b =>
      Integrable.of_bound (((hf b).mono ((Filtration.piLE).le n)).aestronglyMeasurable.mul
        (hindint b).aestronglyMeasurable) 1 (Eventually.of_forall fun ω => by
          simp only [Pi.mul_apply, ind, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
          split_ifs
          · rw [mul_one, Real.norm_eq_abs, abs_le]
            constructor <;> linarith [reward_nonneg b (policy n ω 1 b),
              reward_le_one b (policy n ω 1 b)]
          · simp)
    have hret : (fun ω => ret ω n) = (fun _ => M.reward (start n).2.1 (start n).2.2) +
        (f true * ind true + f false * ind false) := by
      funext ω
      simp only [ret_eq, h2, ↓reduceIte]
      simp only [Pi.add_apply, Pi.mul_apply, f, ind, Set.indicator_apply, Set.mem_ofPred_eq,
        Pi.one_apply]
      cases ω (n + 1) <;> simp
    have hpull : ∀ b, P[f b * ind b | Filtration.piLE n] =ᵐ[P] fun ω => f b ω * (1 / 2) :=
      fun b => by
        filter_upwards [condExp_stronglyMeasurable_mul_of_bound ((Filtration.piLE).le n) (hf b)
          (hindint b) 1 (hfb b), condExp_coin n b] with ω h h'
        rw [h, Pi.mul_apply, h']
    rw [hret]
    filter_upwards [condExp_add (integrable_const _) ((hfint true).add (hfint false))
      (Filtration.piLE n), condExp_add (hfint true) (hfint false) (Filtration.piLE n),
      hpull true, hpull false] with ω e1 e2 e3 e4
    rw [e1, Pi.add_apply, condExp_const ((Filtration.piLE).le n), e2, Pi.add_apply, e3, e4, h2]
    simp [qValue, finiteHorizonPolicyValue, f, M]

-- Every hypothesis holds, and the theorem gives the convergence of the estimates and the
-- optimality of the greedy policies from some episode on.
example : ∀ᵐ ω ∂P,
    (∀ h s a, 1 ≤ h → h ≤ 2 → Tendsto (fun n => estimate start (ret ω) n h s a) atTop
      (𝓝 (qValue M 1 (finiteHorizonValue M 1 (h - 1)) s a))) ∧
    ∀ᶠ n in atTop, ∀ (π' : ℕ → Bool → Bool), ∀ k ≤ 2, ∀ s,
      finiteHorizonPolicyValue M 1 π' k s ≤ finiteHorizonPolicyValue M 1 (policy n ω) k s := by
  have hM : M.Stochastic := ⟨fun _ _ _ => by simp [M], fun _ _ => by simp [M]⟩
  have h := monte_carlo_exploring_starts M 1 2 Filtration.piLE (fun n _ => start n) policy
    (fun n ω => ret ω n) (B := 2)
    (fun n x => by
      by_cases h : start n = x
      · simp [h]
      · simp [h])
    (Eventually.of_forall fun ω n k _ _ s a => le_best _ a)
    (fun n => (measurable_of_congr fun ω ω' h => ret_congr n ω ω' h).stronglyMeasurable)
    (fun n => Eventually.of_forall fun ω => abs_ret_le ω n)
    condExp_ret
    (Eventually.of_forall fun ω h s a h1 h2 => frequently_start h s a h1 h2)
  filter_upwards [h] with ω h
  exact ⟨h.1, h.2.2 hM zero_le_one⟩

end Cslib.MachineLearning.MonteCarloExploringStartsTests
