/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Hedge
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Prediction with expert advice under the absolute loss: better than the weighted mean

In each round $t$, each of $n \ge 1$ experts $i$ predicts a number $x_t(i) \in [0, 1]$, a forecaster
predicts $p_t \in [0, 1]$, an outcome $y_t \in \{0, 1\}$ is revealed, and the forecaster pays the
absolute loss $|p_t - y_t|$. Let $0 < \beta < 1$, let $L_t(i)$ be the absolute loss of expert $i$ in
the rounds before $t$, and let $r_t$ be the mean of the experts' predictions weighted by
$\beta^{L_t(i)}$: these are the Hedge weights `weights` with $\eta = \log(1/\beta)$, so that
$\beta = e^{-\eta}$. Predicting $r_t$ itself costs at most $(\log n + \eta L_T(i))/(1 - \beta)$ over
$T$ rounds, for every expert $i$: this is the Hedge bound `algLoss_le`, by `algLoss_absLosses`. With
$c = 2 \log(2/(1 + \beta))$, a forecaster that predicts a point $p \in [0, 1]$ of the interval

$$1 + \frac{\log(\beta + (1 - \beta) r)}{c} \le p \le -\frac{\log(1 - (1 - \beta) r)}{c}$$

at $r = r_t$ costs at most $(\log n + \eta L_T(i))/c$, which is smaller because $c > 1 - \beta$. The
interval is nonempty for every $r \in [0, 1]$, it is the single point $1/2$ at $r = 1/2$, and with
any constant larger than $c$ it is empty at $r = 1/2$. As $\beta \to 0$ the constant $c$ tends to
$2 \log 2$, so that with an expert of loss $0$ the bound approaches $\log_2 n / 2$.

* `absConst`, `absLosses`, `mean`: the constant $c$, the absolute losses of the experts as Hedge
  loss vectors, and the weighted mean $r_t$.
* `lower_le_upper`, `lower_le_one_and_upper_nonneg`, `not_lower_le_upper`: the interval is
  nonempty, it is a single point only at $r = 1/2$, it contains a prediction in $[0, 1]$, and no
  larger constant keeps it nonempty.
* `one_sub_lt_absConst`: $1 - \beta < c$.
* `algLoss_absLosses`: the absolute loss of the weighted mean is the loss `algLoss` of Hedge.
* `absConst_mul_sum_le`: the loss of a forecaster that predicts in $[0, 1]$ and in the interval is
  at most $(\log n + \eta L_T(i))/c$.
* `eventually_log_div_absConst_le`: for $\beta$ close to $0$, $\log n / c$ is at most
  $(1 + \varepsilon) \log_2 n / 2$.

**Reading.** For $\beta = 1/2$, $c = 2 \log(4/3)$, and the bound is about
$1.738 \log n + 1.205 L_T(i)$, against $2 \log n + 1.386 L_T(i)$ for the weighted mean. With
$n = 1024$ experts, one of which is never wrong, the bound tends to $5$ as $\beta \to 0$.
-/

@[expose] public section

namespace Cslib.MachineLearning.AbsoluteLossExperts

open Finset Real Filter Topology
open Cslib.MachineLearning.Hedge

variable {n : ℕ}

/-- **The constant $2 \log(2/(1 + \beta))$ of the absolute loss with outcomes $0$ or $1$.** For a
real $\beta$, the number $c = 2 \log(2/(1 + \beta))$. For $-1 < \beta < 1$ it is positive, since
then $2/(1 + \beta) > 1$.

Source: in substance, the constant in the bound for the absolute loss of N. Cesa-Bianchi, Y. Freund,
D. Haussler, D. P. Helmbold, R. E. Schapire and M. K. Warmuth, *How to use expert advice*, Journal
of the ACM 44 (1997), and of V. Vovk, *Aggregating strategies*, Proceedings of COLT 1990. -/
noncomputable def absConst (β : ℝ) : ℝ := 2 * log (2 / (1 + β))

/-- **Absolute losses of the experts as Hedge loss vectors.** For predictions $x_t(i)$ of the
experts $i \in \{0, \dots, n - 1\}$, outcomes $y_t$ and $T \in \mathbb{N}$, the list of the vectors
$(|x_t(i) - y_t|)_i$ for $t = 0, \dots, T - 1$, in this order.

Source: introduced here as notation. -/
def absLosses (x : ℕ → Fin n → ℝ) (y : ℕ → ℝ) (T : ℕ) : List (Fin n → ℝ) :=
  (List.range T).map fun t i => |x t i - y t|

/-- **The weighted mean of the experts' predictions.** For a real $\eta$, predictions $x_t(i)$,
outcomes $y_t$ and $t \in \mathbb{N}$, the number $r_t = \sum_i w_t(i)\, x_t(i) / \sum_i w_t(i)$,
where $w_t(i) = e^{-\eta L_t(i)}$ and $L_t(i) = \sum_{s < t} |x_s(i) - y_s|$ is the loss of expert
$i$ before round $t$. These are the weights of Hedge from unit weights after the first $t$ vectors
of absolute losses, and $r_t$ is the loss of one round of Hedge with these weights when the losses
are $x_t$; with $\beta = e^{-\eta}$, $w_t(i) = \beta^{L_t(i)}$. For $n = 0$ the number is $0$, by
the convention $x/0 = 0$.

Source: in substance, the weighted mean of the predictions of N. Littlestone and M. K. Warmuth, *The
weighted majority algorithm*, Information and Computation 108 (1994); written here with the Hedge
weights. -/
noncomputable def mean (η : ℝ) (x : ℕ → Fin n → ℝ) (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  roundLoss (weights η (absLosses x y t) fun _ => 1) (x t)

-- The constant is positive for `0 ≤ β < 1`.
private theorem absConst_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : 0 < absConst β := by
  unfold absConst
  have : 1 < 2 / (1 + β) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have := log_pos this
  linarith

-- The constant is `-2 log ((1 + β) / 2)`.
private theorem absConst_eq {β : ℝ} (hβ0 : 0 ≤ β) :
    absConst β = -(2 * log ((1 + β) / 2)) := by
  unfold absConst
  rw [show 2 / (1 + β) = ((1 + β) / 2)⁻¹ by field_simp, log_inv]
  ring

-- The product of the two arguments of the logarithms is at most `((1 + β) / 2)²`.
private theorem prod_eq (β r : ℝ) :
    ((1 + β) / 2) ^ 2 - (β + (1 - β) * r) * (1 - (1 - β) * r) = (1 - β) ^ 2 * (r - 1 / 2) ^ 2 := by
  ring

/-- **For outcomes $0$ or $1$, $0 < \beta < 1$ and $r \in [0, 1]$, the interval of predictions of
the absolute loss is nonempty, and a single point only at $r = 1/2$.** Let $0 < \beta < 1$,
$c = 2 \log(2/(1 + \beta))$ and $r \in [0, 1]$. Then

$$1 + \frac{\log(\beta + (1 - \beta) r)}{c} \le -\frac{\log(1 - (1 - \beta) r)}{c},$$

with equality exactly when $r = 1/2$.

Source: derived here; in substance, the interval of predictions of N. Cesa-Bianchi,
Y. Freund, D. Haussler, D. P. Helmbold, R. E. Schapire and M. K. Warmuth, *How to use expert
advice*, Journal of the ACM 44 (1997). -/
theorem lower_le_upper {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 + log (β + (1 - β) * r) / absConst β ≤ -log (1 - (1 - β) * r) / absConst β ∧
      (1 + log (β + (1 - β) * r) / absConst β = -log (1 - (1 - β) * r) / absConst β ↔
        r = 1 / 2) := by
  have hc := absConst_pos hβ0.le hβ1
  have ha0 : 0 < β + (1 - β) * r := by nlinarith
  have ha1 : β + (1 - β) * r ≤ 1 := by nlinarith
  have hb0 : 0 < 1 - (1 - β) * r := by nlinarith
  have hb1 : 1 - (1 - β) * r ≤ 1 := by nlinarith
  have hq : 0 < (1 + β) / 2 := by linarith
  have hL : log (((1 + β) / 2) ^ 2) = -absConst β := by
    rw [log_pow, absConst_eq hβ0.le]
    push_cast
    ring
  have key : 1 + log (β + (1 - β) * r) / absConst β - -log (1 - (1 - β) * r) / absConst β =
      (log ((β + (1 - β) * r) * (1 - (1 - β) * r)) - log (((1 + β) / 2) ^ 2)) / absConst β := by
    rw [log_mul ha0.ne' hb0.ne', hL]
    field_simp
    ring
  have hprod := prod_eq β r
  have hle : (β + (1 - β) * r) * (1 - (1 - β) * r) ≤ ((1 + β) / 2) ^ 2 := by nlinarith
  have hpos : 0 < (β + (1 - β) * r) * (1 - (1 - β) * r) := mul_pos ha0 hb0
  refine ⟨?_, ?_⟩
  · have : log ((β + (1 - β) * r) * (1 - (1 - β) * r)) ≤ log (((1 + β) / 2) ^ 2) :=
      log_le_log hpos hle
    have : (log ((β + (1 - β) * r) * (1 - (1 - β) * r)) - log (((1 + β) / 2) ^ 2)) /
        absConst β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    linarith
  · constructor
    · intro h
      have h0 : (log ((β + (1 - β) * r) * (1 - (1 - β) * r)) - log (((1 + β) / 2) ^ 2)) /
          absConst β = 0 := by rw [← key, h, sub_self]
      rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · have heq := log_injOn_pos (Set.mem_Ioi.2 hpos) (Set.mem_Ioi.2 (by positivity))
          (sub_eq_zero.1 h0)
        have h2 : (1 - β) ^ 2 * (r - 1 / 2) ^ 2 = 0 := by rw [← hprod, heq, sub_self]
        have h3 : (1 - β) ^ 2 ≠ 0 := by
          have : 1 - β ≠ 0 := by linarith
          positivity
        have h4 : (r - 1 / 2) ^ 2 = 0 := (mul_eq_zero.1 h2).resolve_left h3
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h4
        linarith
      · exact absurd h0 hc.ne'
    · intro hr
      have heq : (β + (1 - β) * r) * (1 - (1 - β) * r) = ((1 + β) / 2) ^ 2 := by
        have : (1 - β) ^ 2 * (r - 1 / 2) ^ 2 = 0 := by rw [hr]; ring
        linarith
      have : 1 + log (β + (1 - β) * r) / absConst β - -log (1 - (1 - β) * r) / absConst β = 0 := by
        rw [key, heq, sub_self, zero_div]
      linarith

/-- **For outcomes $0$ or $1$, the interval of predictions of the absolute loss contains a
prediction in $[0, 1]$.** Let $0 < \beta < 1$, $c = 2 \log(2/(1 + \beta))$ and $r \in [0, 1]$. The
left end $1 + \log(\beta + (1 - \beta) r)/c$ of the interval is at most $1$ and the right end
$-\log(1 - (1 - \beta) r)/c$ is at least $0$. Since the left end is at most the right end, the
interval therefore contains a point of $[0, 1]$, for instance the larger of $0$ and the left end.

Source: derived here. -/
theorem lower_le_one_and_upper_nonneg {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    1 + log (β + (1 - β) * r) / absConst β ≤ 1 ∧ 0 ≤ -log (1 - (1 - β) * r) / absConst β := by
  have hc := absConst_pos hβ0.le hβ1
  have ha0 : 0 < β + (1 - β) * r := by nlinarith
  have ha1 : β + (1 - β) * r ≤ 1 := by nlinarith
  have hb0 : 0 < 1 - (1 - β) * r := by nlinarith
  have hb1 : 1 - (1 - β) * r ≤ 1 := by nlinarith
  refine ⟨?_, ?_⟩
  · have : log (β + (1 - β) * r) ≤ 0 := log_nonpos ha0.le ha1
    have : log (β + (1 - β) * r) / absConst β ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hc.le
    linarith
  · have : log (1 - (1 - β) * r) ≤ 0 := log_nonpos hb0.le hb1
    exact div_nonneg (by linarith) hc.le

/-- **For outcomes $0$ or $1$, no constant larger than $2 \log(2/(1 + \beta))$ keeps the interval of
predictions nonempty.** Let $0 < \beta < 1$ and $c' > 2 \log(2/(1 + \beta))$. At $r = 1/2$, where
$\beta + (1 - \beta)/2 = 1 - (1 - \beta)/2 = (1 + \beta)/2$, the left end
$1 + \log((1 + \beta)/2)/c'$ is larger than the right end $-\log((1 + \beta)/2)/c'$.

Source: derived here. -/
theorem not_lower_le_upper {β c : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : absConst β < c) :
    ¬ 1 + log (β + (1 - β) / 2) / c ≤ -log (1 - (1 - β) / 2) / c := by
  have hc0 := absConst_pos hβ0.le hβ1
  have hcpos : 0 < c := hc0.trans hc
  have e1 : β + (1 - β) / 2 = (1 + β) / 2 := by ring
  have e2 : 1 - (1 - β) / 2 = (1 + β) / 2 := by ring
  rw [e1, e2]
  intro h
  have e3 : c * (1 + log ((1 + β) / 2) / c) = c + log ((1 + β) / 2) := by
    field_simp
  have e4 : c * (-log ((1 + β) / 2) / c) = -log ((1 + β) / 2) := by
    field_simp
  have h1 := mul_le_mul_of_nonneg_left h hcpos.le
  rw [e3, e4] at h1
  have := absConst_eq hβ0.le
  linarith

/-- **The constant of the absolute loss with outcomes $0$ or $1$ is larger than $1 - \beta$.** For
$0 < \beta < 1$, $1 - \beta < 2 \log(2/(1 + \beta))$.

Source: derived here, from $\log x < x - 1$ for $x > 0$, $x \ne 1$. -/
theorem one_sub_lt_absConst {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 1 - β < absConst β := by
  rw [absConst_eq hβ0.le]
  have h := log_lt_sub_one_of_pos (x := (1 + β) / 2) (by linarith) (by intro h; linarith)
  linarith

-- The weights of a Hedge run from unit weights are positive.
private theorem weights_pos (η : ℝ) (ls : List (Fin n → ℝ)) (i : Fin n) :
    0 < weights η ls (fun _ => 1) i := by
  rw [weights_apply]
  positivity

-- The losses of the first `t + 1` rounds are those of the first `t` rounds and one more.
private theorem absLosses_succ (x : ℕ → Fin n → ℝ) (y : ℕ → ℝ) (t : ℕ) :
    absLosses x y (t + 1) = absLosses x y t ++ [fun i => |x t i - y t|] := by
  simp [absLosses, List.range_succ]

-- The weights after one more round are the Hedge update of the weights.
private theorem weights_absLosses_succ (η : ℝ) (x : ℕ → Fin n → ℝ) (y : ℕ → ℝ) (t : ℕ) :
    weights η (absLosses x y (t + 1)) (fun _ => 1) =
      update η (weights η (absLosses x y t) fun _ => 1) (fun i => |x t i - y t|) := by
  rw [absLosses_succ, weights_append]
  rfl

-- For an outcome in `{0, 1}`, the weighted absolute loss is the absolute loss of the weighted
-- mean, which lies in `[0, 1]`.
private theorem roundLoss_abs [NeZero n] {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) {y : ℝ} (hy : y = 0 ∨ y = 1) :
    roundLoss w (fun i => |v i - y|) = |roundLoss w v - y| ∧
      0 ≤ roundLoss w v ∧ roundLoss w v ≤ 1 := by
  have hW : 0 < total w := sum_pos (fun i _ => hw i) ⟨0, mem_univ _⟩
  have h0 : 0 ≤ ∑ i, w i * v i := sum_nonneg fun i _ => mul_nonneg (hw i).le (hv i).1
  have h1 : ∑ i, w i * v i ≤ total w :=
    sum_le_sum fun i _ => by nlinarith [hw i, (hv i).2]
  have hm0 : 0 ≤ roundLoss w v := div_nonneg h0 hW.le
  have hm1 : roundLoss w v ≤ 1 := (div_le_one hW).2 h1
  refine ⟨?_, hm0, hm1⟩
  rcases hy with rfl | rfl
  · simp only [sub_zero, abs_of_nonneg hm0]
    unfold roundLoss
    congr 1
    exact sum_congr rfl fun i _ => by dsimp only; rw [abs_of_nonneg (hv i).1]
  · rw [abs_of_nonpos (by linarith), neg_sub]
    unfold roundLoss
    have : ∑ i, w i * |v i - 1| = total w - ∑ i, w i * v i := by
      rw [total, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by
        rw [abs_of_nonpos (by linarith [(hv i).2])]
        ring
    rw [this, sub_div, div_self hW.ne']

-- A Hedge round multiplies the total weight by at most `1 - (1 - e^{-η})` times the round's loss.
private theorem total_update_le_linear [NeZero n] (η : ℝ) {w ℓ : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hℓ : ∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ 1) :
    total (update η w ℓ) ≤ total w * (1 - (1 - exp (-η)) * roundLoss w ℓ) := by
  have hW : 0 < total w := sum_pos (fun i _ => hw i) ⟨0, mem_univ _⟩
  have h1 : total (update η w ℓ) ≤ total w - (1 - exp (-η)) * ∑ i, w i * ℓ i := by
    unfold total update
    calc ∑ i, w i * exp (-η * ℓ i) ≤ ∑ i, w i * (1 - (1 - exp (-η)) * ℓ i) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (exp_neg_mul_le (hℓ i).1 (hℓ i).2)
            (hw i).le
      _ = ∑ i, w i - (1 - exp (-η)) * ∑ i, w i * ℓ i := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by ring
  have h2 : total w * (1 - (1 - exp (-η)) * roundLoss w ℓ) =
      total w - (1 - exp (-η)) * ∑ i, w i * ℓ i := by
    unfold roundLoss
    field_simp
  linarith

/-- **For outcomes $0$ or $1$, the weighted mean as a forecaster pays the loss of Hedge.** Let
$n \ge 1$, let $\eta$ be real, let the experts' predictions be $x_t(i) \in [0, 1]$ and the outcomes
$y_t \in \{0, 1\}$, and let $T \in \mathbb{N}$. The loss of Hedge with rate $\eta$ from unit weights
on the first $T$ vectors of absolute losses equals $\sum_{t < T} |r_t - y_t|$, the absolute loss of
the forecaster that predicts the weighted mean $r_t$. So, by the bound of Hedge, for $\eta > 0$ this
loss is at most $(\eta L_T(i) + \log n)/(1 - e^{-\eta})$ for every expert $i$.

Source: derived here. -/
theorem algLoss_absLosses [NeZero n] (η : ℝ) {x : ℕ → Fin n → ℝ}
    (hx : ∀ t i, 0 ≤ x t i ∧ x t i ≤ 1) {y : ℕ → ℝ} (hy : ∀ t, y t = 0 ∨ y t = 1) (T : ℕ) :
    algLoss η (absLosses x y T) (fun _ => 1) = ∑ t ∈ range T, |mean η x y t - y t| := by
  induction T with
  | zero => simp [absLosses, algLoss]
  | succ T ih =>
    rw [absLosses_succ, algLoss_append, ih, sum_range_succ]
    congr 1
    simp only [algLoss, add_zero]
    exact (roundLoss_abs (weights_pos η _) (hx T) (hy T)).1

/-- **For outcomes $0$ or $1$ and experts' predictions in $[0, 1]$, a forecaster that predicts in
$[0, 1]$ and in the interval of the absolute loss loses at most $(\log n + \eta L_T(i))/c$.** Let
$\eta > 0$, $\beta = e^{-\eta}$ and $c = 2 \log(2/(1 + \beta))$. Let the experts $i \in \{0, \dots,
n - 1\}$ predict $x_t(i) \in [0, 1]$, let the outcomes be $y_t \in \{0, 1\}$, let $T \in
\mathbb{N}$, and let $r_t$ be the weighted mean of the experts' predictions. If in every round $t <
T$ the forecaster predicts $p_t \in [0, 1]$ with

$$1 + \frac{\log(\beta + (1 - \beta) r_t)}{c} \le p_t \le -\frac{\log(1 - (1 - \beta) r_t)}{c},$$

then for every expert $i$

$$c \sum_{t < T} |p_t - y_t| \le \eta L_T(i) + \log n,$$

where $L_T(i) = \sum_{t < T} |x_t(i) - y_t|$. Since $\eta = \log(1/\beta)$, this is the bound
$(\log n + L_T(i) \log(1/\beta))/c$.

Source: in substance, the bound for the absolute loss of N. Cesa-Bianchi, Y. Freund, D. Haussler, D.
P. Helmbold, R. E. Schapire and M. K. Warmuth, *How to use expert advice*, Journal of the ACM 44
(1997), and of V. Vovk, *Aggregating strategies*, Proceedings of COLT 1990. Derived here: this form,
with the Hedge weights, and its proof. -/
theorem absConst_mul_sum_le {η : ℝ} (hη : 0 < η) {x : ℕ → Fin n → ℝ}
    (hx : ∀ t i, 0 ≤ x t i ∧ x t i ≤ 1) {y : ℕ → ℝ} (hy : ∀ t, y t = 0 ∨ y t = 1)
    {p : ℕ → ℝ} {T : ℕ}
    (hp : ∀ t < T, 0 ≤ p t ∧ p t ≤ 1 ∧
      1 + log (exp (-η) + (1 - exp (-η)) * mean η x y t) / absConst (exp (-η)) ≤ p t ∧
      p t ≤ -log (1 - (1 - exp (-η)) * mean η x y t) / absConst (exp (-η)))
    (i : Fin n) :
    absConst (exp (-η)) * ∑ t ∈ range T, |p t - y t| ≤
      η * expertLoss i (absLosses x y T) + log n := by
  have : NeZero n := ⟨Fin.pos i |>.ne'⟩
  set β := exp (-η) with hβ
  have hβ0 : 0 < β := exp_pos _
  have hβ1 : β < 1 := exp_lt_one_iff.2 (by linarith)
  set c := absConst β with hcdef
  have hc : 0 < c := absConst_pos hβ0.le hβ1
  set W : ℕ → ℝ := fun t => total (weights η (absLosses x y t) fun _ => 1) with hW
  have hstep : ∀ t < T, W (t + 1) ≤ W t * exp (-c * |p t - y t|) := by
    intro t ht
    obtain ⟨hp0, hp1, hlo, hup⟩ := hp t ht
    have hpos := weights_pos η (absLosses x y t)
    obtain ⟨hr, hm0, hm1⟩ := roundLoss_abs (v := x t) hpos (hx t) (hy t)
    have hr' : roundLoss (weights η (absLosses x y t) fun _ => 1) (fun i => |x t i - y t|) =
        |mean η x y t - y t| := hr
    have hm0' : 0 ≤ mean η x y t := hm0
    have hm1' : mean η x y t ≤ 1 := hm1
    have hWt : 0 < W t := sum_pos (fun i _ => hpos i) ⟨0, mem_univ _⟩
    have h1 : W (t + 1) ≤ W t * (1 - (1 - β) * |mean η x y t - y t|) := by
      simp only [hW, weights_absLosses_succ]
      have := total_update_le_linear η hpos (ℓ := fun i => |x t i - y t|)
        (fun i => ⟨abs_nonneg _, by
          rcases hy t with h | h <;> rw [h] <;>
            [rw [sub_zero, abs_of_nonneg (hx t i).1]; rw [abs_of_nonpos (by linarith [(hx t i).2])]]
            <;> linarith [(hx t i).1, (hx t i).2]⟩)
      rw [hr'] at this
      exact this
    have h2 : 1 - (1 - β) * |mean η x y t - y t| ≤ exp (-c * |p t - y t|) := by
      rcases hy t with h | h
      · rw [h, sub_zero, sub_zero, abs_of_nonneg hm0', abs_of_nonneg hp0]
        have hb0 : 0 < 1 - (1 - β) * mean η x y t := by nlinarith
        have : c * p t ≤ -log (1 - (1 - β) * mean η x y t) := by
          rw [le_div_iff₀ hc] at hup
          linarith
        calc 1 - (1 - β) * mean η x y t = exp (log (1 - (1 - β) * mean η x y t)) :=
              (exp_log hb0).symm
          _ ≤ exp (-c * p t) := exp_le_exp.2 (by linarith)
      · rw [h, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        have ha0 : 0 < β + (1 - β) * mean η x y t := by nlinarith
        have : c * (1 - p t) ≤ -log (β + (1 - β) * mean η x y t) := by
          have h' : log (β + (1 - β) * mean η x y t) / c ≤ p t - 1 := by linarith
          rw [div_le_iff₀ hc] at h'
          linarith
        calc 1 - (1 - β) * -(mean η x y t - 1) = exp (log (β + (1 - β) * mean η x y t)) := by
              rw [exp_log ha0]; ring
          _ ≤ exp (-c * -(p t - 1)) := exp_le_exp.2 (by linarith)
    calc W (t + 1) ≤ W t * (1 - (1 - β) * |mean η x y t - y t|) := h1
      _ ≤ W t * exp (-c * |p t - y t|) := mul_le_mul_of_nonneg_left h2 hWt.le
  have hdecay : ∀ t ≤ T, W t ≤ n * exp (-c * ∑ s ∈ range t, |p s - y s|) := by
    intro t ht
    induction t with
    | zero => simp [hW, absLosses, weights, total]
    | succ t ih =>
      calc W (t + 1) ≤ W t * exp (-c * |p t - y t|) := hstep t (by omega)
        _ ≤ n * exp (-c * ∑ s ∈ range t, |p s - y s|) * exp (-c * |p t - y t|) :=
            mul_le_mul_of_nonneg_right (ih (by omega)) (exp_pos _).le
        _ = n * exp (-c * ∑ s ∈ range (t + 1), |p s - y s|) := by
            rw [mul_assoc, ← exp_add, sum_range_succ]
            ring_nf
  have hlow : exp (-η * expertLoss i (absLosses x y T)) ≤ W T := by
    have := single_le_sum (fun j _ => (weights_pos η (absLosses x y T) j).le) (mem_univ i)
    rw [weights_apply, one_mul] at this
    exact this
  have hT := (hlow.trans (hdecay T le_rfl))
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  have := log_le_log (exp_pos _) hT
  rw [log_exp, log_mul hn.ne' (exp_pos _).ne', log_exp] at this
  linarith

/-- **For outcomes $0$ or $1$ and $\beta$ close to $0$, the bound with an expert of loss $0$
approaches $\log_2 n / 2$.** For $m \in \mathbb{N}$ and $\varepsilon > 0$, every large enough $\eta$
has $\log m / c \le (1 + \varepsilon) \log_2 m / 2$, where $c = 2 \log(2/(1 + e^{-\eta}))$. So, when
some expert has loss $0$, a forecaster that predicts in the interval with $\beta = e^{-\eta}$ for
such an $\eta$ loses at most $(1 + \varepsilon) \log_2 n / 2$, by the bound with $c$.

Source: derived here. -/
theorem eventually_log_div_absConst_le (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in atTop, log m / absConst (exp (-η)) ≤ (1 + ε) * (logb 2 m / 2) := by
  have hlog : 0 ≤ log m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · exact log_nonneg (by exact_mod_cast h)
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlim : Tendsto (fun η : ℝ => absConst (exp (-η))) atTop (𝓝 (2 * log 2)) := by
    have h0 : Tendsto (fun η : ℝ => exp (-η)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
    have h1 : Tendsto (fun η : ℝ => 2 / (1 + exp (-η))) atTop (𝓝 (2 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add h0) (by norm_num)
    have h2 := (h1.log (by norm_num)).const_mul 2
    simpa [absConst] using h2
  have hlt : 2 * log 2 / (1 + ε) < 2 * log 2 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with η hη
  have hA : 0 < absConst (exp (-η)) := lt_trans (by positivity) hη
  rw [div_le_iff₀ hA, logb]
  rw [div_lt_iff₀ (by linarith)] at hη
  have : log m * (2 * log 2) ≤ log m * (absConst (exp (-η)) * (1 + ε)) :=
    mul_le_mul_of_nonneg_left hη.le hlog
  field_simp
  nlinarith

end Cslib.MachineLearning.AbsoluteLossExperts
