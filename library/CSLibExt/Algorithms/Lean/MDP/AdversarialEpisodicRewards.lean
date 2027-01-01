/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeTuning

/-!
# Exponential weights in episodic decision processes with adversarial rewards

An episode has `H` steps on finitely many states and actions, with transition probabilities
`P h x a y` that may depend on the step and are known to the learner. The rewards `r k h x a` of
episode `k` lie in `[0, 1]` and may change arbitrarily from one episode to the next; all of them
are revealed after the episode. The learner runs exponential weights at every step and state on
the action values of its own policies in the earlier episodes. Its regret against every fixed
stochastic policy is at most $\sum_{h < H} (\log |A| / \eta_h + \eta_h K (H - h)^2 / 8)$ after `K`
episodes, and $(H (H + 1) / 2) \sqrt{K \log |A| / 2}$ with tuned rates (`regret_learner_le`).

* `stageValue P r σ h n x`: the value from stage `h` with `n` steps to go of a stochastic policy
  `σ`, which gives the probability `σ h x a` of the action `a` in the state `x` at stage `h`.
* `stageQ P r σ H h x a`: its action value at stage `h` in an episode of `H` steps.
* `learner P r η H k`: the learner's policy in episode `k`, built from `cumQ` and `expWeights`.
* `stateFlow P π h d t`: the law of the state `t` steps after stage `h` under `π`.

The values are expected values, so the regret is the expected regret of the policies played.
Bandit feedback, in which only the rewards along the trajectory are seen, unknown transition
probabilities, and start states or transition probabilities that change between episodes are not
covered.

## References

* [G. Neu, A. György and Cs. Szepesvári, *The Online Loop-free Stochastic Shortest-Path
  Problem*][neu2010online]
* [E. Even-Dar, S. M. Kakade and Y. Mansour, *Experts in a Markov Decision
  Process*][evendar2004experts]
* [A. Zimin and G. Neu, *Online learning in episodic Markovian decision processes by relative
  entropy policy search*][zimin2013online]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.AdversarialEpisodic

open Finset

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ### Values of stochastic nonstationary policies -/

-- The value from stage `h` with `n` steps to go of the stochastic policy `π` (`π h x a` is the
-- probability of the action `a` in the state `x` at stage `h`), for the rewards `r h x a` and the
-- transition probabilities `P h x a y` of each stage.
@[nolint docBlame]
noncomputable def stageValue (P : ℕ → S → A → S → ℝ) (r : ℕ → S → A → ℝ) (π : ℕ → S → A → ℝ) :
    ℕ → ℕ → S → ℝ
  | _, 0 => fun _ => 0
  | h, n + 1 => fun x => ∑ a, π h x a * (r h x a + ∑ y, P h x a y * stageValue P r π (h + 1) n y)

-- The action value at stage `h` of an episode of `H` steps.
@[nolint docBlame]
noncomputable def stageQ (P : ℕ → S → A → S → ℝ) (r : ℕ → S → A → ℝ) (π : ℕ → S → A → ℝ)
    (H h : ℕ) (x : S) (a : A) : ℝ :=
  r h x a + ∑ y, P h x a y * stageValue P r π (h + 1) (H - (h + 1)) y

-- The law of the state `t` steps after stage `h` under the policy `π`, started from the weights
-- `d` on the states.
@[nolint docBlame]
noncomputable def stateFlow (P : ℕ → S → A → S → ℝ) (π : ℕ → S → A → ℝ) :
    ℕ → (S → ℝ) → ℕ → S → ℝ
  | _, d, 0 => d
  | h, d, t + 1 => stateFlow P π (h + 1) (fun y => ∑ x, d x * ∑ a, π h x a * P h x a y) t

/-! ### The learner -/

-- Exponential weights at every stage `h` and state `x`, with rate `η h`, on the cumulative gains
-- `G h x a`.
@[nolint docBlame]
noncomputable def expWeights (η : ℕ → ℝ) (G : ℕ → S → A → ℝ) (h : ℕ) (x : S) (a : A) : ℝ :=
  Real.exp (η h * G h x a) / ∑ b, Real.exp (η h * G h x b)

-- The sum of the action values of the learner's policies in the first `k` episodes, for the
-- rewards `r k h x a` of each episode.
@[nolint docBlame]
noncomputable def cumQ (P : ℕ → S → A → S → ℝ) (r : ℕ → ℕ → S → A → ℝ) (η : ℕ → ℝ) (H : ℕ) :
    ℕ → ℕ → S → A → ℝ
  | 0 => fun _ _ _ => 0
  | k + 1 => fun h x a =>
      cumQ P r η H k h x a + stageQ P (r k) (expWeights η (cumQ P r η H k)) H h x a

-- The learner's policy in episode `k`: exponential weights on the action values of its own
-- policies in the earlier episodes.
@[nolint docBlame]
noncomputable def learner (P : ℕ → S → A → S → ℝ) (r : ℕ → ℕ → S → A → ℝ) (η : ℕ → ℝ) (H k : ℕ) :
    ℕ → S → A → ℝ :=
  expWeights η (cumQ P r η H k)

/-! ### Performance difference -/

variable {P : ℕ → S → A → S → ℝ}

-- Finite-horizon performance difference for stochastic policies, with any weights `d`.
private theorem sum_stageValue_sub (r : ℕ → S → A → ℝ) (π σ : ℕ → S → A → ℝ) :
    ∀ (n h : ℕ) (d : S → ℝ),
      ∑ x, d x * (stageValue P r π h n x - stageValue P r σ h n x) =
        ∑ t ∈ range n, ∑ x, stateFlow P π h d t x * ∑ a, (π (h + t) x a - σ (h + t) x a) *
          (r (h + t) x a + ∑ y, P (h + t) x a y * stageValue P r σ (h + t + 1) (n - t - 1) y)
  | 0, h, d => by simp [stageValue]
  | n + 1, h, d => by
    set d1 : S → ℝ := fun y => ∑ x, d x * ∑ a, π h x a * P h x a y with hd1
    have ih := sum_stageValue_sub r π σ n (h + 1) d1
    have hx : ∀ x, stageValue P r π h (n + 1) x - stageValue P r σ h (n + 1) x =
        ∑ a, (π h x a - σ h x a) * (r h x a + ∑ y, P h x a y * stageValue P r σ (h + 1) n y) +
        ∑ a, π h x a * ∑ y, P h x a y *
          (stageValue P r π (h + 1) n y - stageValue P r σ (h + 1) n y) := fun x => by
      simp only [stageValue]
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [mul_sub, sum_sub_distrib]
      ring
    have hflow : ∑ x, d x * ∑ a, π h x a * ∑ y, P h x a y *
        (stageValue P r π (h + 1) n y - stageValue P r σ (h + 1) n y) =
        ∑ y, d1 y * (stageValue P r π (h + 1) n y - stageValue P r σ (h + 1) n y) := by
      set D : S → ℝ := fun y => stageValue P r π (h + 1) n y - stageValue P r σ (h + 1) n y
      calc ∑ x, d x * ∑ a, π h x a * ∑ y, P h x a y * D y
          = ∑ x, ∑ a, ∑ y, d x * (π h x a * (P h x a y * D y)) := by simp only [mul_sum]
        _ = ∑ x, ∑ y, ∑ a, d x * (π h x a * (P h x a y * D y)) :=
            sum_congr rfl fun x _ => sum_comm
        _ = ∑ y, ∑ x, ∑ a, d x * (π h x a * (P h x a y * D y)) := sum_comm
        _ = ∑ y, d1 y * D y := by
            refine sum_congr rfl fun y _ => ?_
            simp only [hd1, sum_mul, mul_sum]
            exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by ring
    have hleft : ∑ x, d x * (stageValue P r π h (n + 1) x - stageValue P r σ h (n + 1) x) =
        ∑ x, d x * ∑ a, (π h x a - σ h x a) *
          (r h x a + ∑ y, P h x a y * stageValue P r σ (h + 1) n y) +
        ∑ y, d1 y * (stageValue P r π (h + 1) n y - stageValue P r σ (h + 1) n y) := by
      rw [← hflow, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by rw [hx x, mul_add]
    rw [hleft, ih, sum_range_succ', add_comm]
    congr 1
    · refine sum_congr rfl fun t _ => ?_
      have e1 : h + (t + 1) = h + 1 + t := by omega
      have e2 : n + 1 - (t + 1) - 1 = n - t - 1 := by omega
      rw [e1, e2]
      rfl

/-! ### Exponential weights on one state -/

-- Hedge run on the gains `g k ∈ [0, B]` through the losses `(B - g) / B`, from the weights
-- `c e^θ`, collects the gains of exponential weights with rate `η' / B` started at `θ`.
private theorem algCost_range_map {n : ℕ} {η' B : ℝ} (hB : 0 < B) :
    ∀ (K : ℕ) (g : ℕ → Fin n → ℝ) (θ : Fin n → ℝ) (c : ℝ), 0 < c →
      Cslib.MachineLearning.Hedge.algCost η' (-B) (-0)
          (((List.range K).map g).map fun g j => -g j) (fun i => c * Real.exp (θ i)) =
        -∑ k ∈ range K, (∑ i, Real.exp (θ i + η' / B * ∑ j ∈ range k, g j i) * g k i) /
          ∑ i, Real.exp (θ i + η' / B * ∑ j ∈ range k, g j i)
  | 0, g, θ, c, _ => by simp [Cslib.MachineLearning.Hedge.algCost]
  | K + 1, g, θ, c, hc => by
    have hupd : Cslib.MachineLearning.Hedge.update η' (fun i => c * Real.exp (θ i))
        (Cslib.MachineLearning.Hedge.normalizeLoss (-B) (-0) fun j => -g 0 j) =
        fun i => c * Real.exp (-η') * Real.exp (θ i + η' / B * g 0 i) := by
      funext i
      simp only [Cslib.MachineLearning.Hedge.update, Cslib.MachineLearning.Hedge.normalizeLoss]
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      have hB0 : B ≠ 0 := hB.ne'
      rw [neg_zero, sub_neg_eq_add, zero_sub, neg_neg]
      field_simp
      ring
    have ih := algCost_range_map (η' := η') hB K (fun k => g (k + 1))
      (fun i => θ i + η' / B * g 0 i) (c * Real.exp (-η')) (mul_pos hc (Real.exp_pos _))
    have hround : Cslib.MachineLearning.Hedge.roundLoss (fun i => c * Real.exp (θ i))
        (fun j => -g 0 j) = -((∑ i, Real.exp (θ i) * g 0 i) / ∑ i, Real.exp (θ i)) := by
      simp only [Cslib.MachineLearning.Hedge.roundLoss, Cslib.MachineLearning.Hedge.total]
      have h1 : ∑ i, c * Real.exp (θ i) * -g 0 i = c * -(∑ i, Real.exp (θ i) * g 0 i) := by
        rw [mul_neg, mul_sum, ← sum_neg_distrib]
        exact sum_congr rfl fun i _ => by ring
      have h2 : ∑ i, c * Real.exp (θ i) = c * ∑ i, Real.exp (θ i) := by rw [mul_sum]
      rw [h1, h2, mul_div_mul_left _ _ hc.ne', neg_div]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons,
      Cslib.MachineLearning.Hedge.algCost, hupd, hround]
    have hfun : (fun i => c * Real.exp (-η') * Real.exp (θ i + η' / B * g 0 i)) =
        fun i => c * Real.exp (-η') * Real.exp ((fun i => θ i + η' / B * g 0 i) i) := rfl
    have he : ∀ (k : ℕ) (i : Fin n), θ i + η' / B * (∑ j ∈ range k, g (j + 1) i + g 0 i) =
        θ i + η' / B * g 0 i + η' / B * ∑ j ∈ range k, g (j + 1) i := fun k i => by ring
    rw [hfun, show (g ∘ Nat.succ) = fun k => g (k + 1) from rfl, ih, sum_range_succ']
    simp only [sum_range_succ', sum_range_zero, mul_zero, add_zero, he]
    ring

-- The total of an expert over the rounds of a list built from a sequence.
private theorem expertLoss_range_map {n : ℕ} (g : ℕ → Fin n → ℝ) (i : Fin n) :
    ∀ K : ℕ, Cslib.MachineLearning.Hedge.expertLoss i ((List.range K).map g) =
      ∑ k ∈ range K, g k i
  | 0 => by simp [Cslib.MachineLearning.Hedge.expertLoss]
  | K + 1 => by
    have ih := expertLoss_range_map g i K
    simp only [Cslib.MachineLearning.Hedge.expertLoss, List.range_succ, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
      sum_range_succ] at ih ⊢
    rw [← ih, List.map_map]

-- Regret of exponential weights with rate `η` on gains in `[0, B]`, against any mixture `p` of
-- the actions, from Hedge's bound.
private theorem expWeights_regret_le [Nonempty A] (g : ℕ → A → ℝ) {B η : ℝ} (hB : 0 < B)
    (hη : 0 < η) (hg : ∀ k a, 0 ≤ g k a ∧ g k a ≤ B) (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (K : ℕ) :
    ∑ k ∈ range K, (∑ a, p a * g k a - ∑ a, Real.exp (η * ∑ j ∈ range k, g j a) /
        (∑ b, Real.exp (η * ∑ j ∈ range k, g j b)) * g k a) ≤
      Real.log (Fintype.card A) / η + η * K * B ^ 2 / 8 := by
  set e := Fintype.equivFin A
  set n := Fintype.card A
  have hn : 0 < n := Fintype.card_pos
  set G : ℕ → Fin n → ℝ := fun k i => g k (e.symm i)
  set gs := (List.range K).map G
  have hgs : ∀ v ∈ gs, ∀ i, 0 ≤ v i ∧ v i ≤ B := by
    intro v hv i
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv
    exact hg k (e.symm i)
  -- the learner's gain is the gain collected by Hedge
  have halg : Cslib.MachineLearning.Hedge.algGain (η * B) 0 B gs (fun _ => 1) =
      ∑ k ∈ range K, ∑ a, Real.exp (η * ∑ j ∈ range k, g j a) /
        (∑ b, Real.exp (η * ∑ j ∈ range k, g j b)) * g k a := by
    unfold Cslib.MachineLearning.Hedge.algGain
    have h1 : (fun _ : Fin n => (1 : ℝ)) = fun i => 1 * Real.exp ((fun _ => (0 : ℝ)) i) := by
      funext i; simp
    rw [h1, algCost_range_map hB K G _ 1 one_pos, neg_neg]
    refine sum_congr rfl fun k _ => ?_
    have hκ : η * B / B = η := by field_simp
    simp only [hκ, zero_add]
    rw [div_eq_mul_inv, sum_mul]
    have hden : ∑ i, Real.exp (η * ∑ j ∈ range k, G j i) =
        ∑ b, Real.exp (η * ∑ j ∈ range k, g j b) :=
      e.symm.sum_comp (fun b => Real.exp (η * ∑ j ∈ range k, g j b))
    rw [hden]
    exact (e.symm.sum_comp fun a => Real.exp (η * ∑ j ∈ range k, g j a) * g k a *
      (∑ b, Real.exp (η * ∑ j ∈ range k, g j b))⁻¹).trans
      (sum_congr rfl fun a _ => by rw [div_eq_mul_inv]; ring)
  have hexpert : ∀ a, ∑ k ∈ range K, g k a - ∑ k ∈ range K, ∑ a, Real.exp
      (η * ∑ j ∈ range k, g j a) / (∑ b, Real.exp (η * ∑ j ∈ range k, g j b)) * g k a ≤
      Real.log n / η + η * K * B ^ 2 / 8 := fun a => by
    have h := Cslib.MachineLearning.Hedge.gainRegret_le (mul_pos hη hB) hB gs hgs (e a)
    have hlen : gs.length = K := by simp [gs]
    rw [halg, expertLoss_range_map G (e a) K, hlen] at h
    simp only [G, Equiv.symm_apply_apply] at h
    have hb : (B - 0) * (Real.log n / (η * B) + η * B * K / 8) =
        Real.log n / η + η * K * B ^ 2 / 8 := by
      field_simp
      ring
    linarith
  rw [sum_sub_distrib]
  have hmix : ∑ k ∈ range K, ∑ a, p a * g k a = ∑ a, p a * ∑ k ∈ range K, g k a := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
  rw [hmix]
  calc ∑ a, p a * ∑ k ∈ range K, g k a - ∑ k ∈ range K, ∑ a, Real.exp
        (η * ∑ j ∈ range k, g j a) / (∑ b, Real.exp (η * ∑ j ∈ range k, g j b)) * g k a
      = ∑ a, p a * (∑ k ∈ range K, g k a - ∑ k ∈ range K, ∑ a, Real.exp
          (η * ∑ j ∈ range k, g j a) / (∑ b, Real.exp (η * ∑ j ∈ range k, g j b)) * g k a) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
    _ ≤ ∑ a, p a * (Real.log n / η + η * K * B ^ 2 / 8) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hexpert a) (hp0 a)
    _ = Real.log n / η + η * K * B ^ 2 / 8 := by rw [← sum_mul, hp1, one_mul]

/-! ### Bounds -/

-- With rewards in `[0, 1]`, the values of a stochastic policy with `n` steps to go lie in
-- `[0, n]`.
private theorem stageValue_mem (hP0 : ∀ h x a y, 0 ≤ P h x a y)
    (hP1 : ∀ h x a, ∑ y, P h x a y = 1) {r : ℕ → S → A → ℝ}
    (hr : ∀ h x a, 0 ≤ r h x a ∧ r h x a ≤ 1) {σ : ℕ → S → A → ℝ} (hσ0 : ∀ h x a, 0 ≤ σ h x a)
    (hσ1 : ∀ h x, ∑ a, σ h x a = 1) :
    ∀ (n h : ℕ) (x : S), 0 ≤ stageValue P r σ h n x ∧ stageValue P r σ h n x ≤ n
  | 0, h, x => by simp [stageValue]
  | n + 1, h, x => by
    have ih := stageValue_mem hP0 hP1 hr hσ0 hσ1 n (h + 1)
    have hq : ∀ a, 0 ≤ r h x a + ∑ y, P h x a y * stageValue P r σ (h + 1) n y ∧
        r h x a + ∑ y, P h x a y * stageValue P r σ (h + 1) n y ≤ n + 1 := fun a => by
      have h1 : 0 ≤ ∑ y, P h x a y * stageValue P r σ (h + 1) n y :=
        sum_nonneg fun y _ => mul_nonneg (hP0 h x a y) (ih y).1
      have h2 : ∑ y, P h x a y * stageValue P r σ (h + 1) n y ≤ n := by
        calc ∑ y, P h x a y * stageValue P r σ (h + 1) n y ≤ ∑ y, P h x a y * n :=
              sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y).2 (hP0 h x a y)
          _ = n := by rw [← sum_mul, hP1, one_mul]
      exact ⟨by linarith [(hr h x a).1], by linarith [(hr h x a).2]⟩
    simp only [stageValue]
    refine ⟨sum_nonneg fun a _ => mul_nonneg (hσ0 h x a) (hq a).1, ?_⟩
    calc ∑ a, σ h x a * (r h x a + ∑ y, P h x a y * stageValue P r σ (h + 1) n y)
        ≤ ∑ a, σ h x a * (n + 1) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hq a).2 (hσ0 h x a)
      _ = (n + 1 : ℕ) := by rw [← sum_mul, hσ1, one_mul]; push_cast; ring

-- The law of the state under a stochastic policy is a probability vector.
private theorem stateFlow_mem (hP0 : ∀ h x a y, 0 ≤ P h x a y)
    (hP1 : ∀ h x a, ∑ y, P h x a y = 1) {π : ℕ → S → A → ℝ} (hπ0 : ∀ h x a, 0 ≤ π h x a)
    (hπ1 : ∀ h x, ∑ a, π h x a = 1) :
    ∀ (t h : ℕ) (d : S → ℝ), (∀ x, 0 ≤ d x) → ∑ x, d x = 1 →
      (∀ x, 0 ≤ stateFlow P π h d t x) ∧ ∑ x, stateFlow P π h d t x = 1
  | 0, h, d, hd0, hd1 => ⟨hd0, hd1⟩
  | t + 1, h, d, hd0, hd1 => by
    refine stateFlow_mem hP0 hP1 hπ0 hπ1 t (h + 1) _ (fun y => sum_nonneg fun x _ =>
      mul_nonneg (hd0 x) (sum_nonneg fun a _ => mul_nonneg (hπ0 h x a) (hP0 h x a y))) ?_
    rw [sum_comm]
    calc ∑ x, ∑ y, d x * ∑ a, π h x a * P h x a y = ∑ x, d x := by
          refine sum_congr rfl fun x _ => ?_
          rw [← mul_sum, sum_comm]
          simp only [← mul_sum, hP1, mul_one, hπ1]
      _ = 1 := hd1

omit [Fintype S] in
-- Exponential weights are a probability vector.
private theorem expWeights_mem [Nonempty A] (η : ℕ → ℝ) (G : ℕ → S → A → ℝ) (h : ℕ) (x : S) :
    (∀ a, 0 ≤ expWeights η G h x a) ∧ ∑ a, expWeights η G h x a = 1 := by
  have hpos : 0 < ∑ b, Real.exp (η h * G h x b) :=
    sum_pos (fun b _ => Real.exp_pos _) univ_nonempty
  refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  simp only [expWeights, div_eq_mul_inv]
  rw [← sum_mul, mul_inv_cancel₀ hpos.ne']

-- The cumulative action values of the learner.
private theorem cumQ_eq (r : ℕ → ℕ → S → A → ℝ) (η : ℕ → ℝ) (H : ℕ) :
    ∀ k h x a, cumQ P r η H k h x a =
      ∑ j ∈ range k, stageQ P (r j) (learner P r η H j) H h x a
  | 0, _, _, _ => by simp [cumQ]
  | k + 1, h, x, a => by
    rw [sum_range_succ, ← cumQ_eq r η H k h x a]
    rfl

-- The sum `∑_{h < H} (H - h)`.
private theorem sum_range_sub_cast (H : ℕ) :
    ∑ h ∈ range H, ((H : ℝ) - h) = H * (H + 1) / 2 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ]
    push_cast
    have hc : ∀ h ∈ range H, (H : ℝ) + 1 - h = ((H : ℝ) - h) + 1 := fun _ _ => by ring
    rw [sum_congr rfl hc, sum_add_distrib, ih]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    ring

/-! ### Regret -/

-- The regret bound for any rates that are positive at the stages of the episode.
private theorem regret_le_of_rates [Nonempty A] (hP0 : ∀ h x a y, 0 ≤ P h x a y)
    (hP1 : ∀ h x a, ∑ y, P h x a y = 1) (r : ℕ → ℕ → S → A → ℝ)
    (hr : ∀ k h x a, 0 ≤ r k h x a ∧ r k h x a ≤ 1) (H K : ℕ) (π : ℕ → S → A → ℝ)
    (hπ0 : ∀ h x a, 0 ≤ π h x a) (hπ1 : ∀ h x, ∑ a, π h x a = 1) (s : S) (η : ℕ → ℝ)
    (hη : ∀ h < H, 0 < η h) :
    ∑ k ∈ range K, (stageValue P (r k) π 0 H s - stageValue P (r k) (learner P r η H k) 0 H s) ≤
      ∑ h ∈ range H, (Real.log (Fintype.card A) / η h + η h * K * ((H : ℝ) - h) ^ 2 / 8) := by
  classical
  set L := learner P r η H
  set δ : S → ℝ := fun x => if x = s then 1 else 0
  set d := stateFlow P π 0 δ
  set Q : ℕ → ℕ → S → A → ℝ := fun k h x a => stageQ P (r k) (L k) H h x a
  have hL : ∀ k h x, (∀ a, 0 ≤ L k h x a) ∧ ∑ a, L k h x a = 1 := fun k h x =>
    expWeights_mem η _ h x
  -- the performance difference in each episode
  have hpd : ∀ k, stageValue P (r k) π 0 H s - stageValue P (r k) (L k) 0 H s =
      ∑ h ∈ range H, ∑ x, d h x * ∑ a, (π h x a - L k h x a) * Q k h x a := fun k => by
    have h := sum_stageValue_sub (P := P) (r k) π (L k) H 0 δ
    simp only [δ, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, zero_add] at h
    rw [h]
    refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
    congr 1
  -- the probability vectors `d h`
  have hd : ∀ h, (∀ x, 0 ≤ d h x) ∧ ∑ x, d h x = 1 := fun h =>
    stateFlow_mem hP0 hP1 hπ0 hπ1 h 0 δ (fun x => by simp only [δ]; split_ifs <;> norm_num)
      (by simp [δ])
  -- the gains of the stage `h` lie in `[0, H - h]`
  have hQ : ∀ k h, h < H → ∀ x a, 0 ≤ Q k h x a ∧ Q k h x a ≤ (H : ℝ) - h := by
    intro k h hh x a
    have hv := stageValue_mem hP0 hP1 (hr k) (fun h x a => (hL k h x).1 a) (fun h x => (hL k h x).2)
      (H - (h + 1)) (h + 1)
    have h1 : 0 ≤ ∑ y, P h x a y * stageValue P (r k) (L k) (h + 1) (H - (h + 1)) y :=
      sum_nonneg fun y _ => mul_nonneg (hP0 h x a y) (hv y).1
    have h2 : ∑ y, P h x a y * stageValue P (r k) (L k) (h + 1) (H - (h + 1)) y ≤
        ((H - (h + 1) : ℕ) : ℝ) := by
      calc ∑ y, P h x a y * stageValue P (r k) (L k) (h + 1) (H - (h + 1)) y
          ≤ ∑ y, P h x a y * ((H - (h + 1) : ℕ) : ℝ) :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hv y).2 (hP0 h x a y)
        _ = _ := by rw [← sum_mul, hP1, one_mul]
    have hcast : ((H - (h + 1) : ℕ) : ℝ) = (H : ℝ) - h - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    simp only [Q, stageQ]
    constructor <;> linarith [(hr k h x a).1, (hr k h x a).2]
  -- exchange the sums and use the regret of exponential weights at every stage and state
  calc ∑ k ∈ range K, (stageValue P (r k) π 0 H s - stageValue P (r k) (L k) 0 H s)
      = ∑ h ∈ range H, ∑ x, d h x * ∑ k ∈ range K,
          (∑ a, π h x a * Q k h x a - ∑ a, L k h x a * Q k h x a) := by
        simp only [hpd]
        rw [sum_comm]
        refine sum_congr rfl fun h _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [sub_mul, sum_sub_distrib]
    _ ≤ ∑ h ∈ range H, ∑ x, d h x *
          (Real.log (Fintype.card A) / η h + η h * K * ((H : ℝ) - h) ^ 2 / 8) := by
        refine sum_le_sum fun h hh => sum_le_sum fun x _ => ?_
        have hhH : h < H := mem_range.1 hh
        refine mul_le_mul_of_nonneg_left ?_ ((hd h).1 x)
        have hB : 0 < (H : ℝ) - h := by
          have : (h : ℝ) < H := by exact_mod_cast hhH
          linarith
        have hreg := expWeights_regret_le (fun k a => Q k h x a) hB (hη h hhH)
          (fun k a => hQ k h hhH x a) (π h x) (hπ0 h x) (hπ1 h x) K
        have hLk : ∀ k a, L k h x a = Real.exp (η h * ∑ j ∈ range k, Q j h x a) /
            ∑ b, Real.exp (η h * ∑ j ∈ range k, Q j h x b) := fun k a => by
          simp only [Q, L, learner, expWeights, cumQ_eq]
        simp only [hLk]
        exact hreg
    _ = ∑ h ∈ range H, (Real.log (Fintype.card A) / η h + η h * K * ((H : ℝ) - h) ^ 2 / 8) := by
        refine sum_congr rfl fun h _ => ?_
        rw [← sum_mul, (hd h).2, one_mul]

/-- **Exponential weights in episodic decision processes with adversarial rewards.** Let $S$ and
$A$ be finite sets of states and actions, $A$ nonempty with $|A|$ elements, $H$ a number of steps,
and $P_h(y \mid x, a) \ge 0$ transition probabilities with $\sum_y P_h(y \mid x, a) = 1$ for every
step $h$, state $x$ and action $a$. For every episode $k = 0, 1, \dots$ let
$r_{k,h}(x, a) \in [0, 1]$ be rewards, in any sequence. A stochastic policy $\sigma$ gives the
probability $\sigma_h(a \mid x)$ of the action $a$ in the state $x$ at the step $h$, with
$\sigma_h(a \mid x) \ge 0$ and $\sum_a \sigma_h(a \mid x) = 1$. Its values for the rewards of
episode $k$ are $V^\sigma_{k,H} = 0$ and, for $h < H$,
$$V^\sigma_{k,h}(x) = \sum_a \sigma_h(a \mid x)\, Q^\sigma_{k,h}(x, a), \qquad
Q^\sigma_{k,h}(x, a) = r_{k,h}(x, a) + \sum_y P_h(y \mid x, a)\, V^\sigma_{k,h+1}(y).$$
For rates $\eta_h$, the learner's policy in episode $k$ is
$$\pi_{k,h}(a \mid x) = \frac{\exp\bigl(\eta_h \sum_{j < k} Q^{\pi_j}_{j,h}(x, a)\bigr)}
{\sum_b \exp\bigl(\eta_h \sum_{j < k} Q^{\pi_j}_{j,h}(x, b)\bigr)},$$
so that $\pi_0$ is uniform and $\pi_k$ uses the transition probabilities and the rewards of the
episodes before $k$ only. Let $\pi$ be a stochastic policy, $s$ a state and $K$ a number of
episodes.
1. If $\eta_h > 0$ for every $h < H$, then
   $$\sum_{k < K} \bigl(V^\pi_{k,0}(s) - V^{\pi_k}_{k,0}(s)\bigr) \le
   \sum_{h < H} \Bigl(\frac{\log |A|}{\eta_h} + \frac{\eta_h K (H - h)^2}{8}\Bigr).$$
2. If $\eta_h = \sqrt{8 \log |A| / K} / (H - h)$ for every $h < H$ (any rates if $K = 0$), then
   $$\sum_{k < K} \bigl(V^\pi_{k,0}(s) - V^{\pi_k}_{k,0}(s)\bigr) \le
   \frac{H (H + 1)}{2} \sqrt{\frac{K \log |A|}{2}}.$$

The transition probabilities are known to the learner, and all the rewards of an episode are
revealed after it; bandit feedback and unknown transition probabilities are not covered.

Source: [G. Neu, A. György and Cs. Szepesvári, *The Online Loop-free Stochastic Shortest-Path
Problem* (Section 4, Algorithm 1 and Proposition 3 with the remark after it; Section 2, Lemma
1)][neu2010online] (read: Sections 1 to 4). Item 2 is the remark after Proposition 3, for their
loop-free problem, in which the states form layers that play the role of the steps here. Item 1
follows from the proof of Proposition 3, the regret bound (4) of the expert algorithm at every state
together with a form of the performance difference of Lemma 1; the proposition itself has one regret
bound for all the layers. The algorithm and the same reduction to an expert algorithm in every state
are in [E. Even-Dar, S. M. Kakade and Y. Mansour, *Experts in a Markov Decision Process* (Section
3.2, and Section 3.3, Lemma 7 and Theorem 6)][evendar2004experts] (read: Sections 1 to 3), there for
average rewards under a mixing assumption. Derived here: the statement with steps in place of
layers, rates that may differ between the steps, and the proof. Background: [A. Zimin and G. Neu,
*Online learning in episodic Markovian decision processes by relative entropy policy search*
(Theorem 2)][zimin2013online] (read: the abstract and Section 4), whose relative entropy policy
search has expected regret at most $2 L \sqrt{T \log(|X| |A| / L)}$ with full information, for $L$
layers, $T$ episodes and $|X|$ states in all. -/
theorem regret_learner_le [Nonempty A] (hP0 : ∀ h x a y, 0 ≤ P h x a y)
    (hP1 : ∀ h x a, ∑ y, P h x a y = 1) (r : ℕ → ℕ → S → A → ℝ)
    (hr : ∀ k h x a, 0 ≤ r k h x a ∧ r k h x a ≤ 1) (H K : ℕ) (π : ℕ → S → A → ℝ)
    (hπ0 : ∀ h x a, 0 ≤ π h x a) (hπ1 : ∀ h x, ∑ a, π h x a = 1) (s : S) :
    (∀ η : ℕ → ℝ, (∀ h < H, 0 < η h) →
      ∑ k ∈ range K,
          (stageValue P (r k) π 0 H s - stageValue P (r k) (learner P r η H k) 0 H s) ≤
        ∑ h ∈ range H, (Real.log (Fintype.card A) / η h + η h * K * ((H : ℝ) - h) ^ 2 / 8)) ∧
    ∑ k ∈ range K, (stageValue P (r k) π 0 H s - stageValue P (r k)
        (learner P r (fun h => √(8 * Real.log (Fintype.card A) / K) / ((H : ℝ) - h)) H k)
          0 H s) ≤
      H * (H + 1) / 2 * √(K * Real.log (Fintype.card A) / 2) := by
  refine ⟨regret_le_of_rates hP0 hP1 r hr H K π hπ0 hπ1 s, ?_⟩
  have hR : 0 ≤ (H : ℝ) * (H + 1) / 2 * √(K * Real.log (Fintype.card A) / 2) := by positivity
  -- no episode: both sides are `0`
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp
  -- one action: every policy is the learner's, and the regret is `0`
  rcases Nat.lt_or_ge 1 (Fintype.card A) with hA | hA
  swap
  · have hA1 : Fintype.card A = 1 := le_antisymm hA Fintype.card_pos
    have hall : ∀ a b : A, a = b := by
      obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.1 hA1
      intro a b
      rw [hc a, hc b]
    have hsum : ∀ (f : A → ℝ) (a : A), ∑ b, f b = f a := fun f a =>
      sum_eq_single a (fun b _ hb => absurd (hall b a) hb) (fun h => absurd (mem_univ a) h)
    have heq : ∀ (η : ℕ → ℝ) k, learner P r η H k = π := fun η k => by
      funext h x a
      have h1 := (expWeights_mem η (cumQ P r η H k) h x).2
      have h2 := hπ1 h x
      rw [hsum _ a] at h1 h2
      simp only [learner]
      rw [h1, h2]
    simp only [heq, sub_self, sum_const_zero]
    exact hR
  -- the tuned rates
  set L := Real.log (Fintype.card A)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hA)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hc : 0 < √(8 * L / K) := Real.sqrt_pos.2 (by positivity)
  have hpos : ∀ h < H, (0 : ℝ) < H - h := fun h hh => by
    have : (h : ℝ) < H := by exact_mod_cast hh
    linarith
  refine (regret_le_of_rates hP0 hP1 r hr H K π hπ0 hπ1 s _
    fun h hh => div_pos hc (hpos h hh)).trans (le_of_eq ?_)
  rw [← sum_range_sub_cast H, sum_mul]
  refine sum_congr rfl fun h hh => ?_
  have hB := hpos h (mem_range.1 hh)
  have htuned := Cslib.MachineLearning.Hedge.hoeffdingBound_tuned hKr hL
  unfold Cslib.MachineLearning.Hedge.hoeffdingBound at htuned
  rw [← htuned]
  field_simp
  ring

end Cslib.Algorithms.Lean.MarkovDecision.AdversarialEpisodic
