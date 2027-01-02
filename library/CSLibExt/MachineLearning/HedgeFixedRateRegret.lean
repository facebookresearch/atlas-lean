/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Hedge
public import Mathlib.Analysis.Complex.Trigonometric
import CSLibExt.MachineLearning.HedgeTuning
import Mathlib.Tactic

/-!
# Two loss sequences that attain the regret bound of Hedge at a fixed rate

Hedge starts from weight $1$ on each expert, multiplies the weight of each expert by
$e^{-\eta \ell}$ after a round in which the expert loses $\ell$, and pays in each round the average
of the losses weighted by the normalized weights (`algLoss`); its regret against an expert is this
total minus the expert's total loss (`expertLoss`). For losses in $[0, 1]$ over $T \ge 1$ rounds and
$n \ge 2$ experts, its regret at the tuned rate $\sqrt{8 \log n / T}$ is at most
$\sqrt{T \log n / 2}$ (`regret_le_sqrt_half`). Two sequences of losses with values $0$ or $1$ have
exact regrets for every real rate, and along the horizons $T = 2j^4$ their concatenation shows that
the factor $1$ in the bound $\sqrt{T \log 2 / 2}$ for two experts cannot be lowered for Hedge at its
tuned rate.

* `regret_alternating`: $k$ pairs of rounds $(1, 0), (0, 1)$ give the regret $(k/2)\tanh(\eta/2)$.
* `regret_perfect`, `regret_perfect_bounds`: one perfect expert among $n + 1$ gives the regret
  $\sum_{t<T} n/(e^{\eta t} + n)$, with its two bounds for $\eta > 0$.
* `regret_alternating_append`: following the alternating rounds by rounds $(0, 1)$ adds the regrets.
* `tendsto_regret_div`: along $T = 2j^4$, the tuned regret over $\sqrt{T \log 2 / 2}$ tends to $1$.

**Reading.** At the rate $2 \log 3$, three alternating pairs give the regret $6/5$, one perfect
expert among three over two rounds gives $28/33$, and one alternating pair followed by two rounds
$(0, 1)$ gives $1$.
-/

@[expose] public section

namespace Cslib.MachineLearning.HedgeFixedRateRegret

open Finset Filter Topology Cslib.MachineLearning.Hedge

/-! ### Exact regrets -/

-- One pair of alternating rounds divides equal weights by `e^η`.
private theorem update_pair (η c : ℝ) :
    update η (update η (fun _ => c) ![1, 0]) ![0, 1] = fun _ => c * Real.exp (-η) := by
  funext i
  fin_cases i <;> simp [update]

-- From equal positive weights, the alternating rounds cost `1/2 + 1/(1 + e^{-η})` per pair and
-- leave equal weights.
private theorem alternating (η : ℝ) (k : ℕ) : ∀ c : ℝ, 0 < c →
    algLoss η (List.replicate k [![1, 0], ![0, 1]]).flatten (fun _ => c) =
      k * (1 / 2 + 1 / (1 + Real.exp (-η))) ∧
    weights η (List.replicate k [![1, 0], ![0, 1]]).flatten (fun _ => c) =
      fun _ => c * Real.exp (-η) ^ k := by
  induction k with
  | zero => intro c _; simp [algLoss, weights]
  | succ k ih =>
    intro c hc
    have he := Real.exp_pos (-η)
    obtain ⟨h1, h2⟩ := ih _ (mul_pos hc he)
    rw [List.replicate_succ, List.flatten_cons, List.cons_append, List.cons_append,
      List.nil_append]
    simp only [algLoss, weights, update_pair, h1, h2]
    refine ⟨?_, funext fun _ => by ring⟩
    simp only [roundLoss, update, total, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp only [mul_zero, mul_one, Real.exp_zero, add_zero, zero_add]
    push_cast
    field_simp
    ring

-- Each expert loses once per pair of alternating rounds.
private theorem expertLoss_alternating (k : ℕ) (i : Fin 2) :
    expertLoss i (List.replicate k [![1, 0], ![0, 1]]).flatten = k := by
  induction k with
  | zero => simp [expertLoss]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    simp only [expertLoss, List.map_append, List.sum_append] at ih ⊢
    rw [ih]
    fin_cases i <;> simp <;> ring

-- One pair of alternating rounds has regret `tanh(η/2)/2`.
private theorem pair_regret (η : ℝ) :
    1 / 2 + 1 / (1 + Real.exp (-η)) - 1 = Real.tanh (η / 2) / 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (-η) = Real.exp (-(η / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (η / 2) * Real.exp (-(η / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have ha := Real.exp_pos (η / 2)
  have hb := Real.exp_pos (-(η / 2))
  rw [h1]
  field_simp
  nlinarith [h2]

/-- **For two experts, every real rate $\eta$ and the rounds $(1, 0), (0, 1)$ repeated $k$ times,
the regret of Hedge from equal weights against either expert is $(k/2)\tanh(\eta/2)$.** Hedge from
weight $1$ on each expert multiplies each weight by $e^{-\eta \ell}$ after a round of loss $\ell$
and pays the weighted average of the losses. On $2k$ rounds in which the losses of the two experts
are $(1, 0)$ and $(0, 1)$ alternately, starting with $(1, 0)$, its total loss minus the total loss
$k$ of either expert is $(k/2)\tanh(\eta/2)$.

Source: derived here. -/
theorem regret_alternating (η : ℝ) (k : ℕ) (i : Fin 2) :
    algLoss η (List.replicate k [![1, 0], ![0, 1]]).flatten (fun _ => 1) -
      expertLoss i (List.replicate k [![1, 0], ![0, 1]]).flatten = k / 2 * Real.tanh (η / 2) := by
  rw [(alternating η k 1 one_pos).1, expertLoss_alternating]
  linear_combination (k : ℝ) * pair_regret η

-- The losses of a round in which expert `0` loses nothing and the others lose `1`.
private noncomputable def perfect (n : ℕ) : Fin (n + 1) → ℝ := fun i => if i = 0 then 0 else 1

-- The weights after `t` such rounds from weight `c` on every expert.
private noncomputable def perfectWeights (η c : ℝ) (n t : ℕ) : Fin (n + 1) → ℝ :=
  fun i => if i = 0 then c else c * Real.exp (-(η * t))

-- One more round of `perfect` multiplies the weights of the other experts by `e^{-η}`.
private theorem update_perfectWeights (η c : ℝ) (n t : ℕ) :
    update η (perfectWeights η c n t) (perfect n) = perfectWeights η c n (t + 1) := by
  funext i
  by_cases hi : i = 0
  · simp [update, perfectWeights, perfect, hi]
  · simp only [update, perfectWeights, perfect, hi, ↓reduceIte, mul_one, mul_assoc,
      ← Real.exp_add]
    push_cast
    ring_nf

-- From the weights `perfectWeights`, a round of `perfect` costs `n/(e^{ηt} + n)`.
private theorem roundLoss_perfectWeights (η c : ℝ) (hc : 0 < c) (n t : ℕ) :
    roundLoss (perfectWeights η c n t) (perfect n) = n / (Real.exp (η * t) + n) := by
  simp only [roundLoss, total, perfectWeights, perfect, Fin.sum_univ_succ, ↓reduceIte,
    Fin.succ_ne_zero, mul_zero, mul_one, zero_add, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h1 : Real.exp (-(η * t)) * Real.exp (η * t) = 1 := by rw [← Real.exp_add]; simp
  have h2 := Real.exp_pos (η * t)
  have h3 := Real.exp_pos (-(η * t))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  field_simp
  nlinarith [h1]

-- The rounds of `perfect` cost `∑ n/(e^{η(t+u)} + n)` from the weights `perfectWeights`.
private theorem algLoss_perfectWeights (η c : ℝ) (hc : 0 < c) (n T : ℕ) :
    ∀ t : ℕ, algLoss η (List.replicate T (perfect n)) (perfectWeights η c n t) =
      ∑ u ∈ range T, n / (Real.exp (η * (t + u : ℕ)) + n) := by
  induction T with
  | zero => intro t; simp [algLoss]
  | succ T ih =>
    intro t
    rw [List.replicate_succ, algLoss, roundLoss_perfectWeights η c hc, update_perfectWeights,
      ih, sum_range_succ']
    rw [Nat.add_zero, add_comm]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [show t + 1 + u = t + (u + 1) by omega]

-- The weights `perfectWeights` at `t = 0` are the constant weights.
private theorem perfectWeights_zero (η c : ℝ) (n : ℕ) :
    perfectWeights η c n 0 = fun _ => c := by
  funext i
  simp [perfectWeights]

-- Expert `0` loses nothing on the rounds of `perfect`.
private theorem expertLoss_perfect (n T : ℕ) : expertLoss 0 (List.replicate T (perfect n)) = 0 := by
  simp [expertLoss, perfect]

/-- **For one perfect expert among $n + 1$, every real rate $\eta$ and $T$ rounds, the regret of
Hedge from equal weights against the perfect expert is $\sum_{t<T} n/(e^{\eta t} + n)$.** Hedge from
weight $1$ on each expert multiplies each weight by $e^{-\eta \ell}$ after a round of loss $\ell$
and pays the weighted average of the losses. On $T$ rounds in which the first of $n + 1$ experts
loses $0$ and each other expert loses $1$, its total loss minus the total loss $0$ of the first
expert is $\sum_{t<T} n/(e^{\eta t} + n)$, rounds counted from $0$.

Source: derived here. -/
theorem regret_perfect (η : ℝ) (n T : ℕ) :
    algLoss η (List.replicate T fun i : Fin (n + 1) => if i = 0 then (0 : ℝ) else 1) (fun _ => 1) -
      expertLoss 0 (List.replicate T fun i : Fin (n + 1) => if i = 0 then (0 : ℝ) else 1) =
        ∑ t ∈ range T, n / (Real.exp (η * t) + n) := by
  have h := algLoss_perfectWeights η 1 one_pos n T 0
  rw [perfectWeights_zero] at h
  change algLoss η (List.replicate T (perfect n)) (fun _ => 1) -
    expertLoss 0 (List.replicate T (perfect n)) = _
  rw [h, expertLoss_perfect, sub_zero]
  simp

-- One round of `perfect` multiplies the total weight `1 + n e^{-ηs}` by `1 - ℓ (1 - e^{-η})`, where
-- `ℓ = n/(e^{ηs} + n)` is the round's loss.
private theorem total_succ (η s : ℝ) (n : ℕ) :
    1 + n * Real.exp (-(η * (s + 1))) =
      (1 + n * Real.exp (-(η * s))) * (1 - n / (Real.exp (η * s) + n) * (1 - Real.exp (-η))) := by
  have e1 : Real.exp (-(η * (s + 1))) = (Real.exp (η * s))⁻¹ * (Real.exp η)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]; ring_nf
  have h1 := Real.exp_pos (η * s)
  have h2 := Real.exp_pos η
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [e1, Real.exp_neg (η * s), Real.exp_neg η]
  field_simp
  ring

-- One round of `perfect` divides the total weight by `1 + ℓ' (e^η - 1)`, where `ℓ'` is the loss of
-- the round that follows.
private theorem total_pred (η s : ℝ) (n : ℕ) :
    1 + n * Real.exp (-(η * s)) = (1 + n * Real.exp (-(η * (s + 1)))) *
      (1 + n / (Real.exp (η * (s + 1)) + n) * (Real.exp η - 1)) := by
  have e1 : Real.exp (η * (s + 1)) = Real.exp (η * s) * Real.exp η := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(η * (s + 1))) = (Real.exp (η * s))⁻¹ * (Real.exp η)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]; ring_nf
  have h1 := Real.exp_pos (η * s)
  have h2 := Real.exp_pos η
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [e1, e2, Real.exp_neg (η * s)]
  field_simp
  ring

-- The loss `n/(e^{ηs} + n)` of a round lies in `[0, 1]`.
private theorem loss_mem (η s : ℝ) (n : ℕ) :
    0 ≤ n / (Real.exp (η * s) + n) ∧ n / (Real.exp (η * s) + n) ≤ 1 := by
  have h1 := Real.exp_pos (η * s)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

-- The total weight `1 + n e^{-ηs}` is at least `1`.
private theorem one_le_total (η s : ℝ) (n : ℕ) : 1 ≤ 1 + n * Real.exp (-(η * s)) := by
  have := Real.exp_pos (-(η * s))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

-- The log of the total weight falls by at most `η` times the round's loss.
private theorem log_total_sub_le (η s : ℝ) (n : ℕ) :
    Real.log (1 + n * Real.exp (-(η * s))) - Real.log (1 + n * Real.exp (-(η * (s + 1)))) ≤
      η * (n / (Real.exp (η * s) + n)) := by
  obtain ⟨h0, h1⟩ := loss_mem η s n
  have hc := exp_neg_mul_le (η := η) h0 h1
  have hW := one_le_total η s n
  have hpos : 0 < 1 - (1 - Real.exp (-η)) * (n / (Real.exp (η * s) + n)) :=
    lt_of_lt_of_le (Real.exp_pos _) hc
  rw [total_succ, Real.log_mul (by linarith) (by rw [mul_comm]; exact hpos.ne')]
  have := Real.log_le_log (Real.exp_pos _) hc
  rw [Real.log_exp] at this
  rw [mul_comm (n / (Real.exp (η * s) + n)) (1 - Real.exp (-η))]
  linarith

-- The log of the total weight falls by at least `η` times the loss of the next round.
private theorem le_log_total_sub (η s : ℝ) (n : ℕ) :
    η * (n / (Real.exp (η * (s + 1)) + n)) ≤
      Real.log (1 + n * Real.exp (-(η * s))) - Real.log (1 + n * Real.exp (-(η * (s + 1)))) := by
  obtain ⟨h0, h1⟩ := loss_mem η (s + 1) n
  have hc := exp_neg_mul_le (η := -η) h0 h1
  simp only [neg_neg] at hc
  have hW := one_le_total η (s + 1) n
  have hpos : 0 < 1 + n / (Real.exp (η * (s + 1)) + n) * (Real.exp η - 1) := by
    have := Real.exp_pos (η * (n / (Real.exp (η * (s + 1)) + n)))
    linarith
  rw [total_pred η s n, Real.log_mul (by linarith) hpos.ne']
  have := Real.log_le_log (Real.exp_pos _) (show Real.exp (η * (n / (Real.exp (η * (s + 1)) + n)))
    ≤ 1 + n / (Real.exp (η * (s + 1)) + n) * (Real.exp η - 1) by linarith)
  rw [Real.log_exp] at this
  linarith

/-- **For one perfect expert among $n + 1$ and a rate $\eta > 0$, the regret
$\sum_{t<T} n/(e^{\eta t} + n)$ of Hedge from equal weights over $T$ rounds lies between
$\log((n + 1)/(1 + n e^{-\eta T}))/\eta$ and $\log(n + 1)/\eta + n/(n + 1)$.** For every natural
number $n$, every number $T$ of rounds and every $\eta > 0$, the sum
$\sum_{t<T} n/(e^{\eta t} + n)$, which is the regret against the perfect expert, is at least
$\log((n + 1)/(1 + n e^{-\eta T}))/\eta$ and at most $\log(n + 1)/\eta + n/(n + 1)$.

Source: derived here. -/
theorem regret_perfect_bounds {η : ℝ} (hη : 0 < η) (n T : ℕ) :
    Real.log ((n + 1) / (1 + n * Real.exp (-(η * T)))) / η ≤
        ∑ t ∈ range T, n / (Real.exp (η * t) + n) ∧
      ∑ t ∈ range T, n / (Real.exp (η * t) + n) ≤ Real.log (n + 1) / η + n / (n + 1) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h0 : 1 + (n : ℝ) * Real.exp (-(η * (0 : ℕ))) = n + 1 := by simp; ring
  have hlow : ∀ T : ℕ, Real.log (n + 1) - Real.log (1 + n * Real.exp (-(η * T))) ≤
      η * ∑ t ∈ range T, n / (Real.exp (η * t) + n) := by
    intro T
    induction T with
    | zero => rw [← h0]; simp
    | succ T ih =>
      rw [sum_range_succ, mul_add]
      have := log_total_sub_le η T n
      push_cast at this ⊢
      linarith
  have hup : ∀ T : ℕ, η * ∑ t ∈ range T, n / (Real.exp (η * (t + 1 : ℕ)) + n) ≤
      Real.log (n + 1) - Real.log (1 + n * Real.exp (-(η * T))) := by
    intro T
    induction T with
    | zero => rw [← h0]; simp
    | succ T ih =>
      rw [sum_range_succ, mul_add]
      have := le_log_total_sub η T n
      push_cast at this ih ⊢
      linarith
  refine ⟨?_, ?_⟩
  · rw [Real.log_div (by positivity) (by linarith [one_le_total η T n]), div_le_iff₀ hη]
    linarith [hlow T]
  · have h1 := hup T
    have h2 := Real.log_nonneg (one_le_total η T n)
    have h4 : ∑ t ∈ range T, (n : ℝ) / (Real.exp (η * (t + 1 : ℕ)) + n) ≤
        Real.log (n + 1) / η := by
      rw [le_div_iff₀ hη]; linarith
    have h5 : ∑ t ∈ range T, (n : ℝ) / (Real.exp (η * t) + n) ≤
        ∑ t ∈ range (T + 1), (n : ℝ) / (Real.exp (η * t) + n) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ T))
        fun t _ _ => (loss_mem η t n).1
    rw [sum_range_succ'] at h5
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero] at h5
    rw [show (n : ℝ) / (1 + n) = n / (n + 1) by ring] at h5
    push_cast at h4 h5 ⊢
    linarith

-- The rounds `(0, 1)` are the rounds of `perfect` for two experts.
private theorem perfect_one : (![0, 1] : Fin 2 → ℝ) = perfect 1 := by
  funext i
  fin_cases i <;> simp [perfect]

-- From equal positive weights, `m` rounds `(0, 1)` cost `∑_{t<m} 1/(e^{ηt} + 1)`.
private theorem algLoss_zero_one (η c : ℝ) (hc : 0 < c) (m : ℕ) :
    algLoss η (List.replicate m ![0, 1]) (fun _ => c) =
      ∑ t ∈ range m, 1 / (Real.exp (η * t) + 1) := by
  have h := algLoss_perfectWeights η c hc 1 m 0
  rw [perfectWeights_zero] at h
  rw [perfect_one]
  refine h.trans (sum_congr rfl fun t _ => ?_)
  simp

-- The losses of the experts on the alternating rounds followed by the rounds `(0, 1)`.
private theorem expertLoss_append_zero_one (k m : ℕ) :
    expertLoss 0 ((List.replicate k [![1, 0], ![0, 1]]).flatten ++ List.replicate m ![0, 1]) = k ∧
      expertLoss 1 ((List.replicate k [![1, 0], ![0, 1]]).flatten ++ List.replicate m ![0, 1]) =
        k + m := by
  have h0 := expertLoss_alternating k 0
  have h1 := expertLoss_alternating k 1
  simp only [expertLoss, List.map_append, List.sum_append, List.map_replicate,
    List.sum_replicate, nsmul_eq_mul] at h0 h1 ⊢
  rw [h0, h1]
  simp

/-- **For two experts and every real rate $\eta$, the rounds $(1, 0), (0, 1)$ repeated $k$ times
followed by $m$ rounds $(0, 1)$ give Hedge from equal weights the regret
$(k/2)\tanh(\eta/2) + \sum_{t<m} 1/(e^{\eta t} + 1)$ against the first expert, whose total loss is
at most that of the second.** Hedge from weight $1$ on each expert multiplies each weight by
$e^{-\eta \ell}$ after a round of loss $\ell$ and pays the weighted average of the losses. On these
$2k + m$ rounds its total loss minus the total loss of the first expert is
$(k/2)\tanh(\eta/2) + \sum_{t<m} 1/(e^{\eta t} + 1)$, rounds counted from $0$, and the first expert
loses no more than the second.

Source: derived here. -/
theorem regret_alternating_append (η : ℝ) (k m : ℕ) :
    algLoss η ((List.replicate k [![1, 0], ![0, 1]]).flatten ++ List.replicate m ![0, 1])
        (fun _ => 1) -
      expertLoss 0 ((List.replicate k [![1, 0], ![0, 1]]).flatten ++ List.replicate m ![0, 1]) =
        k / 2 * Real.tanh (η / 2) + ∑ t ∈ range m, 1 / (Real.exp (η * t) + 1) ∧
    expertLoss 0 ((List.replicate k [![1, 0], ![0, 1]]).flatten ++ List.replicate m ![0, 1]) ≤
      expertLoss 1 ((List.replicate k [![1, 0], ![0, 1]]).flatten ++ List.replicate m ![0, 1]) := by
  obtain ⟨h0, h1⟩ := expertLoss_append_zero_one k m
  refine ⟨?_, by rw [h0, h1]; simp⟩
  rw [algLoss_append, (alternating η k 1 one_pos).1, (alternating η k 1 one_pos).2,
    algLoss_zero_one η _ (by positivity) m, h0]
  linear_combination (k : ℝ) * pair_regret η

/-! ### The tuned bound is attained in the limit -/

-- A pair of alternating rounds has regret at least `η/4 - η²/8` for `η ≥ 0`.
private theorem le_pair_regret {η : ℝ} (hη : 0 ≤ η) :
    η / 4 - η ^ 2 / 8 ≤ 1 / 2 + 1 / (1 + Real.exp (-η)) - 1 := by
  have hq := Real.quadratic_le_exp_of_nonneg hη
  have he := Real.exp_pos η
  have h : 1 / 2 + 1 / (1 + Real.exp (-η)) - 1 = (Real.exp η - 1) / (2 * (Real.exp η + 1)) := by
    rw [Real.exp_neg]
    field_simp
    ring
  rw [h, le_div_iff₀ (by positivity)]
  have h1c : 0 ≤ 1 - η * (2 - η) / 4 := by nlinarith [sq_nonneg (η - 1)]
  have h2 := mul_le_mul_of_nonneg_left hq h1c
  nlinarith [sq_nonneg η, sq_nonneg (η ^ 2)]

-- The rounds of the limit are losses in `[0, 1]`.
private theorem bounded_rounds (k m : ℕ) :
    Bounded ((List.replicate k [![1, 0], ![0, 1]]).flatten ++ List.replicate m ![0, 1]) := by
  intro ℓ hℓ i
  simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at hℓ
  rcases hℓ with ⟨l, ⟨-, hl⟩, hℓl⟩ | ⟨-, hℓ⟩
  · subst hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓl
    rcases hℓl with h | h <;> subst h <;> fin_cases i <;> norm_num
  · subst hℓ
    fin_cases i <;> norm_num

/-- **For two experts, along the horizons $T = 2j^4$ and at the tuned rate $\sqrt{8 \log 2 / T}$,
the rounds $(1, 0), (0, 1)$ repeated $j^4 - j^3$ times followed by $2j^3$ rounds $(0, 1)$ give Hedge
from equal weights a regret against the first expert whose ratio to $\sqrt{T \log 2 / 2}$ tends to
$1$ as $j \to \infty$.** Hedge from weight $1$ on each expert multiplies each weight by
$e^{-\eta \ell}$ after a round of loss $\ell$ and pays the weighted average of the losses. At the
tuned rate its regret on $T$ rounds of losses in $[0, 1]$ is at most $\sqrt{T \log 2 / 2}$; on these
$T = 2j^4$ rounds, the regret divided by $\sqrt{T \log 2 / 2}$ tends to $1$. So the factor $1$ in
the bound $\sqrt{T \log 2 / 2}$ for two experts cannot be lowered for Hedge at its tuned rate.

Source: derived here. -/
theorem tendsto_regret_div :
    Tendsto (fun j : ℕ =>
      let ls : List (Fin 2 → ℝ) := (List.replicate (j ^ 4 - j ^ 3) [![1, 0], ![0, 1]]).flatten ++
        List.replicate (2 * j ^ 3) ![0, 1]
      (algLoss (√(8 * Real.log 2 / ls.length)) ls (fun _ => 1) - expertLoss 0 ls) /
        √(ls.length * Real.log 2 / 2)) atTop (𝓝 1) := by
  set L := Real.log 2 with hL
  have hL0 : 0 < L := Real.log_pos one_lt_two
  set r := √L with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hL0
  have hrr : r ^ 2 = L := Real.sq_sqrt hL0.le
  have hg : Tendsto (fun j : ℕ => 1 - 1 / 2 / (j : ℝ) - r / 2 / (j : ℝ) ^ 2 -
      Real.exp (-(4 * r * j)) / (2 * L)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun j : ℕ => r / 2 / (j : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
        tendsto_natCast_atTop_atTop)
    have h3 : Tendsto (fun j : ℕ => Real.exp (-(4 * r * j)) / (2 * L)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < 4 * r by positivity))).div_const
          (2 * L)
      simpa [Function.comp] using this
    have h1 : Tendsto (fun j : ℕ => 1 / 2 / (j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    simpa using ((tendsto_const_nhds.sub h1).sub h2).sub h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with j hj
    dsimp only
    set ls : List (Fin 2 → ℝ) := (List.replicate (j ^ 4 - j ^ 3) [![1, 0], ![0, 1]]).flatten ++
      List.replicate (2 * j ^ 3) ![0, 1] with hls
    have hpow : j ^ 3 ≤ j ^ 4 := Nat.pow_le_pow_right hj (by norm_num)
    have hlen : (ls.length : ℝ) = 2 * (j : ℝ) ^ 4 := by
      have : ls.length = 2 * j ^ 4 := by
        simp only [hls, Nat.reduceAdd, List.length_append, List.length_flatten, List.map_replicate,
          List.length_cons, List.length_nil, List.sum_replicate, smul_eq_mul, List.length_replicate]
        zify [hpow]; ring
      rw [this]; push_cast; ring
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hη : √(8 * L / ls.length) = 2 * r / (j : ℝ) ^ 2 := by
      rw [hlen, show 8 * L / (2 * (j : ℝ) ^ 4) = (2 * r / (j : ℝ) ^ 2) ^ 2 by
        rw [div_pow, mul_pow, hrr]; field_simp; ring]
      exact Real.sqrt_sq (by positivity)
    have hS : √(ls.length * L / 2) = (j : ℝ) ^ 2 * r := by
      rw [hlen, show 2 * (j : ℝ) ^ 4 * L / 2 = ((j : ℝ) ^ 2 * r) ^ 2 by
        rw [mul_pow, hrr]; ring]
      exact Real.sqrt_sq (by positivity)
    set η := 2 * r / (j : ℝ) ^ 2 with hηdef
    have hηpos : 0 < η := by positivity
    rw [hη, hS, le_div_iff₀ (by positivity)]
    rw [(regret_alternating_append η (j ^ 4 - j ^ 3) (2 * j ^ 3)).1]
    have hk : ((j ^ 4 - j ^ 3 : ℕ) : ℝ) = (j : ℝ) ^ 4 - (j : ℝ) ^ 3 := by
      push_cast [hpow]
      ring
    have hk0 : (0 : ℝ) ≤ (j : ℝ) ^ 4 - (j : ℝ) ^ 3 := by rw [← hk]; positivity
    rw [hk, show Real.tanh (η / 2) = 2 * (1 / 2 + 1 / (1 + Real.exp (-η)) - 1)
      by linarith [pair_regret η]]
    have hpair := mul_le_mul_of_nonneg_left (le_pair_regret hηpos.le) hk0
    have hperf := (regret_perfect_bounds hηpos 1 (2 * j ^ 3)).1
    simp only [Nat.cast_one, one_mul] at hperf
    have hx := Real.exp_pos (-(η * ((2 * j ^ 3 : ℕ) : ℝ)))
    have hlog : L - Real.exp (-(η * ((2 * j ^ 3 : ℕ) : ℝ))) ≤
        Real.log ((1 + 1) / (1 + Real.exp (-(η * ((2 * j ^ 3 : ℕ) : ℝ))))) := by
      rw [Real.log_div (by norm_num) (by positivity), show (1 : ℝ) + 1 = 2 by norm_num]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-(η * ((2 * j ^ 3 :
        ℕ) : ℝ))))]
    have hexp : Real.exp (-(η * ((2 * j ^ 3 : ℕ) : ℝ))) = Real.exp (-(4 * r * j)) := by
      congr 1
      rw [hηdef]
      push_cast
      field_simp
      ring
    rw [hexp] at hlog hperf
    have hdiv : (L - Real.exp (-(4 * r * j))) / η ≤
        ∑ t ∈ range (2 * j ^ 3), 1 / (Real.exp (η * t) + 1) :=
      le_trans (div_le_div_of_nonneg_right hlog hηpos.le) hperf
    have key : (1 - 1 / 2 / (j : ℝ) - r / 2 / (j : ℝ) ^ 2 - Real.exp (-(4 * r * j)) / (2 * L)) *
        ((j : ℝ) ^ 2 * r) + L / 2 / j =
        ((j : ℝ) ^ 4 - (j : ℝ) ^ 3) * (η / 4 - η ^ 2 / 8) + (L - Real.exp (-(4 * r * j))) / η := by
      rw [hηdef, ← hrr]
      field_simp
      ring
    linarith [show 0 ≤ L / 2 / j by positivity]
  · filter_upwards [eventually_ge_atTop 1] with j hj
    dsimp only
    set ls : List (Fin 2 → ℝ) := (List.replicate (j ^ 4 - j ^ 3) [![1, 0], ![0, 1]]).flatten ++
      List.replicate (2 * j ^ 3) ![0, 1] with hls
    have hT : 0 < ls.length := by
      have := Nat.one_le_pow 3 j hj
      simp only [hls, List.length_append, List.length_replicate]; omega
    have h := regret_le_sqrt_half ls (bounded_rounds _ _) hT (n := 2) one_lt_two 0
    simp only [Nat.cast_ofNat] at h
    exact div_le_one_of_le₀ h (Real.sqrt_nonneg _)

end Cslib.MachineLearning.HedgeFixedRateRegret
