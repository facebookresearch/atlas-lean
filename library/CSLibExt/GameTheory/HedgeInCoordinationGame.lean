/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.HedgeEquilibriumLimits
public import MathlibExt.GameTheory.CoordinationEquilibriumCount
import MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Two Hedge learners in a coordination game converge to the side of the line where they start

Two players play the game on two actions that pays both players $1$ when they choose the same action
and $0$ otherwise (`IdentityCoordination.payoff`), and both run Hedge with the same rate $\eta$ on
their expected payoffs (`IsHedgeTrajectory`): in every round each player multiplies the weight of
each action by the exponential of $\eta$ times its expected payoff against the current weights of
the other player, and renormalizes. Let $x_t$ and $y_t$ be the weights of the first action of the
two players in the round $t$. With $\eta > 0$ and starts that give both actions positive weight,
$x_t$ and $y_t$ both tend to $1$ when $x_0 + y_0 > 1$, and both tend to $0$ when $x_0 + y_0 < 1$:
the weights converge to the action with the larger total starting weight. On the line
$x_0 + y_0 = 1$, for every real $\eta$, $x_t + y_t = 1$ in every round, so that under independent
draws of the two players they choose different actions with probability
$x_t^2 + (1 - x_t)^2 \ge 1/2$ in every round.

* `tendsto_weight_one`, `tendsto_weight_zero`: for $\eta > 0$ and starts with positive weights,
  $x_t, y_t \to 1$ when $x_0 + y_0 > 1$ and $x_t, y_t \to 0$ when $x_0 + y_0 < 1$.
* `weight_add_eq_one`: for every real $\eta$, if $x_0 + y_0 = 1$ then $x_t + y_t = 1$, and under
  independent draws of the two players the probability $x_t (1 - y_t) + (1 - x_t) y_t$ of choosing
  different actions is $x_t^2 + (1 - x_t)^2 \ge 1/2$ in every round.

**Reading.** With the rate $1$, from $x_0 = 0.9$ and $y_0 = 0.11$ both weights tend to $1$, although
the second player starts with weight $0.11$ on the first action; with the rate $1$, from
$x_0 = 0.3$ and $y_0 = 0.6$ both tend to $0$. With the rate $6$, from $x_0 = 0.8$ and $y_0 = 0.2$
the sum stays $1$, and under independent draws of the two players they choose different actions
with probability $0.68$ in the first round and at least $1/2$ in every round.
-/

@[expose] public section

namespace Cslib.GameTheory.HedgeInCoordinationGame

open Convexity Filter Topology Real
open Cslib.GameTheory.MultiplicativeWeightsZeroSum (IsHedgeTrajectory)
open MathlibExt.GameTheory

variable {η : ℝ} {x y : ℕ → StdSimplex ℝ (Fin 2)}

-- The recursion of the two logits.
private def IsLogitRun (η : ℝ) (a b : ℕ → ℝ) : Prop :=
  ∀ t, a (t + 1) = a t + η * (2 * sigmoid (b t) - 1) ∧ b (t + 1) = b t + η * (2 * sigmoid (a t) - 1)

-- The recursion is symmetric in the two logits.
private lemma IsLogitRun.swap {η : ℝ} {a b : ℕ → ℝ} (h : IsLogitRun η a b) : IsLogitRun η b a :=
  fun t => ⟨(h t).2, (h t).1⟩

-- The recursion commutes with the change of sign of both logits.
private lemma IsLogitRun.neg {η : ℝ} {a b : ℕ → ℝ} (h : IsLogitRun η a b) :
    IsLogitRun η (fun t => -a t) (fun t => -b t) := by
  intro t
  simp only [sigmoid_neg, (h t).1, (h t).2]
  constructor <;> ring

-- One step of the sum of the logits.
private lemma sum_succ {η : ℝ} {a b : ℕ → ℝ} (h : IsLogitRun η a b) (t : ℕ) :
    a (t + 1) + b (t + 1) = a t + b t + 2 * η * (sigmoid (a t) + sigmoid (b t) - 1) := by
  rw [(h t).1, (h t).2]
  ring

-- The sum of two sigmoids exceeds `1` when the sum of their arguments is positive.
private lemma sigmoid_add_sub_one_pos {u v : ℝ} (h : 0 < u + v) :
    0 < sigmoid u + sigmoid v - 1 := by
  have : sigmoid (-u) < sigmoid v := sigmoid_lt (by linarith)
  rw [sigmoid_neg] at this
  linarith

-- From a positive start, the sum of the logits is monotone and stays above its start.
private lemma sum_mono {η : ℝ} (hη : 0 < η) {a b : ℕ → ℝ} (h : IsLogitRun η a b)
    (h0 : 0 < a 0 + b 0) : Monotone (fun t => a t + b t) ∧ ∀ t, a 0 + b 0 ≤ a t + b t := by
  have key : ∀ t, a 0 + b 0 ≤ a t + b t ∧ a t + b t ≤ a (t + 1) + b (t + 1) := by
    intro t
    induction t with
    | zero =>
      refine ⟨le_rfl, ?_⟩
      rw [sum_succ h]
      nlinarith [sigmoid_add_sub_one_pos h0]
    | succ n ih =>
      have h1 : a 0 + b 0 ≤ a (n + 1) + b (n + 1) := ih.1.trans ih.2
      refine ⟨h1, ?_⟩
      rw [sum_succ h (n + 1)]
      nlinarith [sigmoid_add_sub_one_pos (show 0 < a (n + 1) + b (n + 1) by linarith)]
  exact ⟨monotone_nat_of_le_succ fun t => (key t).2, fun t => (key t).1⟩

-- The gap of the sigmoid over a shift `s₀`.
private lemma sigmoid_sub_sigmoid (a s : ℝ) :
    sigmoid a - sigmoid (a - s) = sigmoid a * (1 - sigmoid (a - s)) * (1 - exp (-s)) := by
  simp only [sigmoid_def]
  have h1 : exp (-(a - s)) = exp (-a) * exp s := by rw [← exp_add]; ring_nf
  have h2 : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
  rw [h1]
  have ha : 0 < exp (-a) := exp_pos _
  have hs : 0 < exp s := exp_pos _
  field_simp
  nlinarith [h2]

-- The value of the sigmoid at `log 3`.
private lemma sigmoid_log_three : sigmoid (log 3) = 3 / 4 := by
  have := sigmoid_log_sub_log (a := 3) (b := 1) (by norm_num) one_pos
  rw [log_one, sub_zero] at this
  rw [this]
  norm_num

-- The value of the sigmoid at `-log 3`.
private lemma sigmoid_neg_log_three : sigmoid (-log 3) = 1 / 4 := by
  rw [sigmoid_neg, sigmoid_log_three]
  norm_num

-- At a visit to `[-K, K]`, the sum of the logits rises by a fixed amount.
private lemma visit_gain {η s₀ K : ℝ} (hη : 0 < η) (hs₀ : 0 < s₀) {u v : ℝ} (huv : s₀ ≤ u + v)
    (hu : |u| ≤ K) :
    2 * η * (sigmoid (-K) * (1 - sigmoid K) * (1 - exp (-s₀))) ≤
      2 * η * (sigmoid u + sigmoid v - 1) := by
  have hK1 : -K ≤ u := (abs_le.1 hu).1
  have hK2 : u ≤ K := (abs_le.1 hu).2
  have h1 : sigmoid (s₀ - u) ≤ sigmoid v := sigmoid_le (by linarith)
  have h2 : sigmoid (s₀ - u) = 1 - sigmoid (u - s₀) := by
    rw [← sigmoid_neg]
    ring_nf
  have h3 := sigmoid_sub_sigmoid u s₀
  have h4 : sigmoid (-K) ≤ sigmoid u := sigmoid_le hK1
  have h5 : sigmoid (u - s₀) ≤ sigmoid K := sigmoid_le (by linarith)
  have h6 : 0 < 1 - exp (-s₀) := by
    have : exp (-s₀) < 1 := exp_lt_one_iff.2 (by linarith)
    linarith
  have h7 : sigmoid (-K) * (1 - sigmoid K) ≤ sigmoid u * (1 - sigmoid (u - s₀)) :=
    mul_le_mul h4 (by linarith) (by linarith [sigmoid_lt_one K]) (sigmoid_nonneg u)
  have h8 : sigmoid (-K) * (1 - sigmoid K) * (1 - exp (-s₀)) ≤
      sigmoid u + sigmoid v - 1 := by
    have := mul_le_mul_of_nonneg_right h7 h6.le
    linarith
  exact mul_le_mul_of_nonneg_left h8 (by linarith)

-- Far from `0`, the first logit moves back by at least `η / 2` while the sum stays in
-- `[s₀, L]`.
private lemma abs_succ_le {η s₀ L K : ℝ} (hη : 0 < η) (hs₀ : 0 < s₀) {a b : ℕ → ℝ}
    (h : IsLogitRun η a b) (hlow : ∀ t, s₀ ≤ a t + b t) (hup : ∀ t, a t + b t ≤ L)
    (hKη : η ≤ K) (hKL : L + log 3 ≤ K) (t : ℕ) (ht : K < |a t|) :
    |a (t + 1)| ≤ |a t| - η / 2 := by
  have hL : s₀ ≤ L := (hlow 0).trans (hup 0)
  have hlog : 0 < log 3 := log_pos (by norm_num)
  have hσ0 := sigmoid_pos (b t)
  have hσ1 := sigmoid_lt_one (b t)
  rw [(h t).1]
  rcases le_or_gt 0 (a t) with ha | ha
  · rw [abs_of_nonneg ha] at ht ⊢
    have hb : b t < -log 3 := by linarith [hup t]
    have hσ : sigmoid (b t) < 1 / 4 := sigmoid_neg_log_three ▸ sigmoid_lt hb
    have hstep : η * (2 * sigmoid (b t) - 1) ≤ -(η / 2) := by nlinarith
    have hpos : 0 ≤ a t + η * (2 * sigmoid (b t) - 1) := by nlinarith
    rw [abs_of_nonneg hpos]
    linarith
  · rw [abs_of_neg ha] at ht ⊢
    have hb : log 3 < b t := by linarith [hlow t]
    have hσ : 3 / 4 < sigmoid (b t) := sigmoid_log_three ▸ sigmoid_lt hb
    have hstep : η / 2 ≤ η * (2 * sigmoid (b t) - 1) := by nlinarith
    have hneg : a t + η * (2 * sigmoid (b t) - 1) ≤ 0 := by nlinarith
    rw [abs_of_nonpos hneg]
    linarith

-- Under the same bounds, the first logit returns to `[-K, K]` after every round.
private lemma exists_abs_le {η s₀ L K : ℝ} (hη : 0 < η) (hs₀ : 0 < s₀) {a b : ℕ → ℝ}
    (h : IsLogitRun η a b) (hlow : ∀ t, s₀ ≤ a t + b t) (hup : ∀ t, a t + b t ≤ L)
    (hKη : η ≤ K) (hKL : L + log 3 ≤ K) (t : ℕ) : ∃ u, t ≤ u ∧ |a u| ≤ K := by
  have key : ∀ n : ℕ, ∀ t, |a t| ≤ K + n * (η / 2) → ∃ u, t ≤ u ∧ |a u| ≤ K := by
    intro n
    induction n with
    | zero => intro t ht; exact ⟨t, le_rfl, by simpa using ht⟩
    | succ n ih =>
      intro t ht
      by_cases hK : |a t| ≤ K
      · exact ⟨t, le_rfl, hK⟩
      · push Not at hK
        have := abs_succ_le hη hs₀ h hlow hup hKη hKL t hK
        obtain ⟨u, hu, hu'⟩ := ih (t + 1) (by push_cast at ht; linarith)
        exact ⟨u, by omega, hu'⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (|a t| / (η / 2))
  refine key n t ?_
  have : |a t| ≤ n * (η / 2) := by
    rwa [div_le_iff₀ (by linarith)] at hn
  linarith

-- The sum of the logits is unbounded.
private lemma sum_unbounded {η : ℝ} (hη : 0 < η) {a b : ℕ → ℝ} (h : IsLogitRun η a b)
    (h0 : 0 < a 0 + b 0) (L : ℝ) : ∃ t, L < a t + b t := by
  by_contra hc
  push Not at hc
  obtain ⟨hmono, hlow⟩ := sum_mono hη h h0
  set s₀ := a 0 + b 0 with hs₀
  set K := max η (L + log 3) with hK
  set c := 2 * η * (sigmoid (-K) * (1 - sigmoid K) * (1 - exp (-s₀))) with hc'
  have hcpos : 0 < c := by
    have h6 : 0 < 1 - exp (-s₀) := by
      have : exp (-s₀) < 1 := exp_lt_one_iff.2 (by linarith)
      linarith
    have := sigmoid_pos (-K)
    have := sigmoid_lt_one K
    positivity
  have key : ∀ n : ℕ, ∃ t, s₀ + n * c ≤ a t + b t := by
    intro n
    induction n with
    | zero => exact ⟨0, by simpa using hs₀.le⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨u, htu, hu⟩ := exists_abs_le hη h0 h hlow hc (le_max_left _ _)
        (le_max_right _ _) t
      have hgain := visit_gain hη h0 (hlow u) hu
      have hsu := sum_succ h u
      have hmu : a t + b t ≤ a u + b u := hmono htu
      refine ⟨u + 1, ?_⟩
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((L - s₀) / c)
  obtain ⟨t, ht⟩ := key n
  have : L - s₀ < n * c := by rwa [div_lt_iff₀ hcpos] at hn
  linarith [hc t]

-- Once the sum exceeds `η`, a nonpositive second logit becomes positive while the first stays
-- positive.
private lemma exists_both_pos {η : ℝ} (hη : 0 < η) {a b : ℕ → ℝ} (h : IsLogitRun η a b)
    (hmono : Monotone (fun t => a t + b t)) {T : ℕ} (hT : η < a T + b T) (hbT : b T ≤ 0) :
    ∃ u, 0 < a u ∧ 0 < b u := by
  set δ := η * (2 * sigmoid η - 1) with hδ
  have hδpos : 0 < δ := by
    have : sigmoid 0 < sigmoid η := sigmoid_lt hη
    rw [sigmoid_zero] at this
    have : 0 < 2 * sigmoid η - 1 := by linarith
    positivity
  have step : ∀ t, T ≤ t → b t ≤ 0 → 0 < a (t + 1) ∧ b t + δ ≤ b (t + 1) := by
    intro t ht hb
    have hs : η < a t + b t := lt_of_lt_of_le hT (hmono ht)
    have ha : η ≤ a t := by linarith
    have hσa : sigmoid η ≤ sigmoid (a t) := sigmoid_le ha
    have hσb := sigmoid_pos (b t)
    refine ⟨?_, ?_⟩
    · rw [(h t).1]
      nlinarith
    · rw [(h t).2, hδ]
      nlinarith
  have key : ∀ n : ℕ, ∀ t, T ≤ t → b t ≤ 0 → -b t ≤ n * δ → ∃ u, 0 < a u ∧ 0 < b u := by
    intro n
    induction n with
    | zero =>
      intro t ht hb hn
      obtain ⟨h1, h2⟩ := step t ht hb
      exact ⟨t + 1, h1, by simp at hn; linarith⟩
    | succ n ih =>
      intro t ht hb hn
      obtain ⟨h1, h2⟩ := step t ht hb
      by_cases hb' : 0 < b (t + 1)
      · exact ⟨t + 1, h1, hb'⟩
      · push Not at hb'
        exact ih (t + 1) (by omega) hb' (by push_cast at hn; linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (-b T / δ)
  exact key n T le_rfl hbT (by rwa [div_le_iff₀ hδpos] at hn)

-- From two positive logits, both grow at least linearly.
private lemma tendsto_of_pos {η : ℝ} (hη : 0 < η) {a b : ℕ → ℝ} (h : IsLogitRun η a b) {U : ℕ}
    (ha : 0 < a U) (hb : 0 < b U) : Tendsto a atTop atTop ∧ Tendsto b atTop atTop := by
  set c₁ := η * (2 * sigmoid (b U) - 1) with hc₁
  set c₂ := η * (2 * sigmoid (a U) - 1) with hc₂
  have hpos : ∀ v : ℝ, 0 < v → 0 < η * (2 * sigmoid v - 1) := by
    intro v hv
    have : sigmoid 0 < sigmoid v := sigmoid_lt hv
    rw [sigmoid_zero] at this
    have : 0 < 2 * sigmoid v - 1 := by linarith
    positivity
  have h1 : 0 < c₁ := hpos _ hb
  have h2 : 0 < c₂ := hpos _ ha
  have key : ∀ k : ℕ, a U + k * c₁ ≤ a (k + U) ∧ b U + k * c₂ ≤ b (k + U) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hbk : b U ≤ b (k + U) := by nlinarith [ih.2]
      have hak : a U ≤ a (k + U) := by nlinarith [ih.1]
      have e : k + 1 + U = (k + U) + 1 := by omega
      rw [e, (h (k + U)).1, (h (k + U)).2]
      have hσb : η * (2 * sigmoid (b U) - 1) ≤ η * (2 * sigmoid (b (k + U)) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith [sigmoid_le hbk]) hη.le
      have hσa : η * (2 * sigmoid (a U) - 1) ≤ η * (2 * sigmoid (a (k + U)) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith [sigmoid_le hak]) hη.le
      push_cast
      constructor <;> linarith [ih.1, ih.2]
  have lin : ∀ (z c : ℝ), 0 < c → Tendsto (fun k : ℕ => z + k * c) atTop atTop := fun z c hc =>
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  refine ⟨?_, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat U]
    exact tendsto_atTop_mono (fun k => (key k).1) (lin _ _ h1)
  · rw [← tendsto_add_atTop_iff_nat U]
    exact tendsto_atTop_mono (fun k => (key k).2) (lin _ _ h2)

-- Both logits tend to infinity when their initial sum is positive.
private lemma tendsto_atTop_of_pos {η : ℝ} (hη : 0 < η) {a b : ℕ → ℝ} (h : IsLogitRun η a b)
    (h0 : 0 < a 0 + b 0) : Tendsto a atTop atTop ∧ Tendsto b atTop atTop := by
  obtain ⟨hmono, -⟩ := sum_mono hη h h0
  obtain ⟨T, hT⟩ := sum_unbounded hη h h0 η
  by_cases hb : b T ≤ 0
  · obtain ⟨U, hU1, hU2⟩ := exists_both_pos hη h hmono hT hb
    exact tendsto_of_pos hη h hU1 hU2
  by_cases ha : a T ≤ 0
  · have hmono' : Monotone (fun t => b t + a t) := by
      intro s t hst
      have := hmono hst
      simp only at this ⊢
      linarith
    obtain ⟨U, hU1, hU2⟩ := exists_both_pos hη h.swap hmono' (by linarith) ha
    exact tendsto_of_pos hη h hU2 hU1
  push Not at ha hb
  exact tendsto_of_pos hη h ha hb

-- The weight of the second action is one minus that of the first.
private lemma weight_one (s : StdSimplex ℝ (Fin 2)) : s.weights 1 = 1 - s.weights 0 := by
  linarith [s.total_fin_two]

-- One Hedge step of the row player in the coordination game.
private lemma step_x
    (run : IsHedgeTrajectory IdentityCoordination.payoff IdentityCoordination.payoff η x y)
    (t : ℕ) :
    (x (t + 1)).weights 0 = (x t).weights 0 * exp (η * (y t).weights 0) /
      ((x t).weights 0 * exp (η * (y t).weights 0) +
        (1 - (x t).weights 0) * exp (η * (1 - (y t).weights 0))) := by
  rw [congrFun (run t).1 0]
  simp [OptimisticHedge.expWeight, Fin.sum_univ_two, IdentityCoordination.payoff,
    weight_one (x t), weight_one (y t)]

-- One Hedge step of the column player in the coordination game.
private lemma step_y
    (run : IsHedgeTrajectory IdentityCoordination.payoff IdentityCoordination.payoff η x y)
    (t : ℕ) :
    (y (t + 1)).weights 0 = (y t).weights 0 * exp (η * (x t).weights 0) /
      ((y t).weights 0 * exp (η * (x t).weights 0) +
        (1 - (y t).weights 0) * exp (η * (1 - (x t).weights 0))) := by
  rw [congrFun (run t).2 0]
  simp [OptimisticHedge.expWeight, Fin.sum_univ_two, IdentityCoordination.payoff,
    weight_one (x t), weight_one (y t)]

-- In logits, a Hedge step adds `η (2q - 1)`.
private lemma step_sigmoid (η a q : ℝ) :
    sigmoid a * exp (η * q) / (sigmoid a * exp (η * q) + (1 - sigmoid a) * exp (η * (1 - q))) =
      sigmoid (a + η * (2 * q - 1)) := by
  rw [← sigmoid_neg, ← sigmoid_mul_rexp_neg a, sigmoid_def (a + _)]
  have hσ := sigmoid_pos a
  have e1 : exp (-(a + η * (2 * q - 1))) = exp (-a) * exp (η * (1 - q)) / exp (η * q) := by
    rw [← exp_add, ← exp_sub]
    ring_nf
  rw [e1]
  have h1 := exp_pos (η * q)
  have h2 := exp_pos (-a)
  have h3 := exp_pos (η * (1 - q))
  field_simp

-- The logits of a run, from their starts.
private noncomputable def logits (η a₀ b₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a₀, b₀)
  | t + 1 => ((logits η a₀ b₀ t).1 + η * (2 * sigmoid (logits η a₀ b₀ t).2 - 1),
      (logits η a₀ b₀ t).2 + η * (2 * sigmoid (logits η a₀ b₀ t).1 - 1))

-- The logits satisfy the recursion.
private lemma isLogitRun_logits (η a₀ b₀ : ℝ) :
    IsLogitRun η (fun t => (logits η a₀ b₀ t).1) (fun t => (logits η a₀ b₀ t).2) :=
  fun _ => ⟨rfl, rfl⟩

-- The weights of the first action are the sigmoids of the logits.
private lemma weight_eq_sigmoid
    (run : IsHedgeTrajectory IdentityCoordination.payoff IdentityCoordination.payoff η x y)
    {a₀ b₀ : ℝ} (ha : sigmoid a₀ = (x 0).weights 0) (hb : sigmoid b₀ = (y 0).weights 0)
    (t : ℕ) :
    (x t).weights 0 = sigmoid (logits η a₀ b₀ t).1 ∧
      (y t).weights 0 = sigmoid (logits η a₀ b₀ t).2 := by
  induction t with
  | zero => exact ⟨ha.symm, hb.symm⟩
  | succ t ih =>
    rw [step_x run, step_y run, ih.1, ih.2, step_sigmoid, step_sigmoid]
    exact ⟨rfl, rfl⟩

-- Logits of the starting weights, and the sign of their sum.
private lemma exists_logits (hx : ∀ i, 0 < (x 0).weights i) (hy : ∀ j, 0 < (y 0).weights j) :
    ∃ a₀ b₀, sigmoid a₀ = (x 0).weights 0 ∧ sigmoid b₀ = (y 0).weights 0 ∧
      (1 < (x 0).weights 0 + (y 0).weights 0 → 0 < a₀ + b₀) ∧
      ((x 0).weights 0 + (y 0).weights 0 < 1 → a₀ + b₀ < 0) := by
  have mem : ∀ s : StdSimplex ℝ (Fin 2), (∀ i, 0 < s.weights i) →
      s.weights 0 ∈ Set.range sigmoid := by
    intro s hs
    rw [range_sigmoid]
    exact ⟨hs 0, by linarith [hs 1, weight_one s]⟩
  obtain ⟨a₀, ha⟩ := mem (x 0) hx
  obtain ⟨b₀, hb⟩ := mem (y 0) hy
  refine ⟨a₀, b₀, ha, hb, fun h => ?_, fun h => ?_⟩
  · have : sigmoid (-a₀) < sigmoid b₀ := by rw [sigmoid_neg]; linarith
    linarith [sigmoid_lt_iff.1 this]
  · have : sigmoid b₀ < sigmoid (-a₀) := by rw [sigmoid_neg]; linarith
    linarith [sigmoid_lt_iff.1 this]

/-- **Two Hedge learners with the same rate $\eta > 0$ in the game on two actions that pays both
players $1$ when they choose the same action and $0$ otherwise, from starts that give both actions
positive weight and weights of the first action of sum above $1$: both weights of the first action
tend to $1$.** In the game on two actions that pays both players $1$ when they choose the same
action and $0$ otherwise, let both players run Hedge with the same rate $\eta > 0$ on their expected
payoffs: in every round each player multiplies the weight of each action by the exponential of
$\eta$ times its expected payoff against the current weights of the other player, and renormalizes.
If both players start with positive weight on both actions and the starting weights $x_0$ and $y_0$
of the first action satisfy $x_0 + y_0 > 1$, then the weights $x_t$ and $y_t$ of the first action
both tend to $1$.

Source: derived here. In substance, multiplicative weights in potential games are
studied by R. Kleinberg, G. Piliouras and É. Tardos, *Multiplicative updates outperform generic
no-regret learning in congestion games*, STOC 2009. -/
theorem tendsto_weight_one (hη : 0 < η)
    (run : IsHedgeTrajectory IdentityCoordination.payoff IdentityCoordination.payoff η x y)
    (hx : ∀ i, 0 < (x 0).weights i) (hy : ∀ j, 0 < (y 0).weights j)
    (h : 1 < (x 0).weights 0 + (y 0).weights 0) :
    Tendsto (fun t => (x t).weights 0) atTop (𝓝 1) ∧
      Tendsto (fun t => (y t).weights 0) atTop (𝓝 1) := by
  obtain ⟨a₀, b₀, ha, hb, hpos, -⟩ := exists_logits hx hy
  have hrun := isLogitRun_logits η a₀ b₀
  obtain ⟨h1, h2⟩ := tendsto_atTop_of_pos hη hrun (hpos h)
  have hw := weight_eq_sigmoid run ha hb
  refine ⟨?_, ?_⟩
  · simp only [fun t => (hw t).1]
    exact tendsto_sigmoid_atTop.comp h1
  · simp only [fun t => (hw t).2]
    exact tendsto_sigmoid_atTop.comp h2

/-- **Two Hedge learners with the same rate $\eta > 0$ in the game on two actions that pays both
players $1$ when they choose the same action and $0$ otherwise, from starts that give both actions
positive weight and weights of the first action of sum below $1$: both weights of the first action
tend to $0$.** In the game on two actions that pays both players $1$ when they choose the same
action and $0$ otherwise, let both players run Hedge with the same rate $\eta > 0$ on their expected
payoffs: in every round each player multiplies the weight of each action by the exponential of
$\eta$ times its expected payoff against the current weights of the other player, and renormalizes.
If both players start with positive weight on both actions and the starting weights $x_0$ and $y_0$
of the first action satisfy $x_0 + y_0 < 1$, then the weights $x_t$ and $y_t$ of the first action
both tend to $0$.

Source: derived here. In substance, multiplicative weights in potential games are
studied by R. Kleinberg, G. Piliouras and É. Tardos, *Multiplicative updates outperform generic
no-regret learning in congestion games*, STOC 2009. -/
theorem tendsto_weight_zero (hη : 0 < η)
    (run : IsHedgeTrajectory IdentityCoordination.payoff IdentityCoordination.payoff η x y)
    (hx : ∀ i, 0 < (x 0).weights i) (hy : ∀ j, 0 < (y 0).weights j)
    (h : (x 0).weights 0 + (y 0).weights 0 < 1) :
    Tendsto (fun t => (x t).weights 0) atTop (𝓝 0) ∧
      Tendsto (fun t => (y t).weights 0) atTop (𝓝 0) := by
  obtain ⟨a₀, b₀, ha, hb, -, hneg⟩ := exists_logits hx hy
  have hrun := (isLogitRun_logits η a₀ b₀).neg
  obtain ⟨h1, h2⟩ := tendsto_atTop_of_pos hη hrun (by simp only [logits]; linarith [hneg h])
  have hw := weight_eq_sigmoid run ha hb
  refine ⟨?_, ?_⟩
  · simp only [fun t => (hw t).1]
    exact tendsto_sigmoid_atBot.comp (tendsto_neg_atTop_iff.1 h1)
  · simp only [fun t => (hw t).2]
    exact tendsto_sigmoid_atBot.comp (tendsto_neg_atTop_iff.1 h2)

/-- **Two Hedge learners with the same real rate $\eta$ in the game on two actions that pays both
players $1$ when they choose the same action and $0$ otherwise, whose weights of the first action
start with sum $1$, keep the sum $1$, and under independent draws of the two players they choose
different actions with probability at least $1/2$ in every round.** In the game on two actions that
pays both players $1$ when they choose the same action and $0$ otherwise, let both players run Hedge
with the same rate $\eta \in \mathbb{R}$ on their expected payoffs, from mixed strategies whose
weights $x_0$ and $y_0$ of the first action satisfy $x_0 + y_0 = 1$. Then in every round $t$ the
weights of the first action satisfy $x_t + y_t = 1$, and the probability
$x_t (1 - y_t) + (1 - x_t) y_t$ that independent draws of the two players give different actions
equals $x_t^2 + (1 - x_t)^2$, which is at least $1/2$.

Source: derived here. -/
theorem weight_add_eq_one
    (run : IsHedgeTrajectory IdentityCoordination.payoff IdentityCoordination.payoff η x y)
    (h : (x 0).weights 0 + (y 0).weights 0 = 1) (t : ℕ) :
    (x t).weights 0 + (y t).weights 0 = 1 ∧
      (x t).weights 0 * (y t).weights 1 + (x t).weights 1 * (y t).weights 0 =
        (x t).weights 0 ^ 2 + (x t).weights 1 ^ 2 ∧
      1 / 2 ≤ (x t).weights 0 * (y t).weights 1 + (x t).weights 1 * (y t).weights 0 := by
  have hsum : ∀ t, (x t).weights 0 + (y t).weights 0 = 1 := by
    intro t
    induction t with
    | zero => exact h
    | succ t ih =>
      rw [step_x run, step_y run]
      have hy0 : (y t).weights 0 = 1 - (x t).weights 0 := by linarith
      have hp0 : 0 ≤ (x t).weights 0 := (x t).nonneg 0
      have hq0 : 0 ≤ (x t).weights 1 := (x t).nonneg 1
      have hp1 : (x t).weights 0 ≤ 1 := by linarith [weight_one (x t)]
      rw [hy0]
      set p := (x t).weights 0
      have e1 := exp_pos (η * (1 - p))
      have e2 := exp_pos (η * p)
      have hD : 0 < p * exp (η * (1 - p)) + (1 - p) * exp (η * p) := by
        rcases eq_or_lt_of_le hp0 with hp | hp
        · rw [← hp]
          simp
        · nlinarith [mul_pos hp e1, mul_nonneg (sub_nonneg.2 hp1) e2.le]
      have e3 : 1 - (1 - p) = p := by ring
      have e4 : (1 - p) * exp (η * p) + p * exp (η * (1 - p)) =
          p * exp (η * (1 - p)) + (1 - p) * exp (η * p) := by ring
      rw [e3, e4, ← add_div, div_eq_one_iff_eq hD.ne']
  refine ⟨hsum t, ?_⟩
  have hy0 : (y t).weights 0 = 1 - (x t).weights 0 := by linarith [hsum t]
  rw [weight_one (x t), weight_one (y t), hy0]
  constructor
  · ring
  · nlinarith [sq_nonneg (2 * (x t).weights 0 - 1)]

end Cslib.GameTheory.HedgeInCoordinationGame
