/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.HedgeTuning
import Mathlib.Algebra.BigOperators.Field

/-!
# Experts with confidences between zero and one

In prediction with expert advice, some experts may give no advice in some rounds. A learner
facing such sleeping experts should do as well as each expert on the rounds where this expert is
awake. More generally each expert $i$ has a confidence $c_t(i) \in [0, 1]$ in round $t$, $1$ when
it is awake and $0$ when it is asleep, and the learner is compared with expert $i$ in proportion
to its confidence.

For $N$ experts with positive weights $w_t(i)$ and losses $\ell_t(i) \in [0,1]$, the learner pays
$\hat\ell_t = \sum_i w_t(i)c_t(i)\ell_t(i)/\sum_i w_t(i)c_t(i)$. This is the mean under the law
proportional to $w_t(i)c_t(i)$ when the denominator is positive, and $0$ otherwise. Then each weight
is multiplied by $e^{-\eta \tilde\ell_t(i)}$, where $\tilde\ell_t(i) = c_t(i) \ell_t(i) + (1 -
c_t(i)) \hat\ell_t$: an awake expert is charged its own loss and a sleeping one the learner's loss.

* `sleeping_experts_regret`: for $\eta>0$, every expert $i$ and every horizon $T$,
  $\sum_{t<T}c_t(i)(\hat\ell_t-\ell_t(i))\le\log(W_0/w_0(i))/\eta+\eta T/8$, where $W_0$ is the
  total initial weight. For $N\ge2$, $T\ge1$, unit initial weights and $\eta=\sqrt{8\log N/T}$ the
  bound is $\sqrt{T\log N/2}$.
* `sleeping_experts_subsets`: with one copy of each expert for each of $m$ fixed finite sets of
  rounds, retaining its confidence on its set and zero elsewhere, unit initial weights and
  $\eta=\sqrt{8\log(Nm)/T}$ (zero if $T=0$ or $Nm\le1$), the learner's loss is a combination of the
  experts' losses and its confidence-weighted regret against every expert on every set is at most
  $\sqrt{T\log(Nm)/2}$; final intervals $\{s,\dots,T-1\}$ are such sets.

## Implementation notes

With the charges $\tilde\ell_t$, the learner's loss is the loss of exponential weights over all
experts: for the normalized weights $q_t$, $\sum_i q_t(i) \tilde\ell_t(i) = \hat\ell_t$, also in a
round where no expert is awake, in which both sides are $0$. So the sleeping weights are the
weights of Hedge (`Cslib.MachineLearning.Hedge`) on the losses $\tilde\ell_t$, which lie in
$[0, 1]$ and may depend on the weights, and its Hoeffding regret bound applies, for every positive
initial weights. The regret of Hedge against expert $i$ is
$\sum_t (\hat\ell_t - \tilde\ell_t(i)) = \sum_t c_t(i)(\hat\ell_t - \ell_t(i))$: the rounds where
$i$ sleeps contribute $0$. The experts may form any finite type; they are relabelled by `Fin n`
for the reduction to Hedge.

## References

* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press,
  2006, Chapter 2, in particular Section 2.2 (not read; unverified).
* Y. Freund, R. E. Schapire, Y. Singer and M. K. Warmuth, *Using and Combining Predictors That
  Specialize*, STOC 1997 (not read; unverified).
* P. Gaillard, G. Stoltz and T. van Erven, *A Second-order Bound with Excess Losses*, 2014 (not
  read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.ExpertsWithConfidences

open Finset Real

section Defs

variable {ι : Type*} [Fintype ι]

/-- **Loss of the learner in one round.** Let finitely many experts $i$ have real weights $w(i)$,
confidences $c(i)$ and losses $\ell(i)$. The loss of the learner is $\hat\ell = \sum_i w(i)\, c(i)\,
\ell(i) / \sum_i w(i)\, c(i)$, read as $0$ when the denominator is $0$; for nonnegative weights and
confidences with $\sum_i w(i)\, c(i) > 0$ it is the mean loss under the law proportional to
$w(i)\, c(i)$.

Source: the confidence-weighted prediction rule of P. Gaillard, G. Stoltz and T. van Erven, *A
Second-order Bound with Excess Losses*, 2014 (not read; unverified), with zero loss here for zero
total weight. -/
noncomputable def mixLoss (w c ℓ : ι → ℝ) : ℝ := (∑ a, w a * c a * ℓ a) / ∑ a, w a * c a

/-- **Weights of the learner with experts that have confidences.** Let finitely many experts $i$
have initial weights $w_0(i)$, let $\eta$ be a real rate, and let $c_t(i)$ and $\ell_t(i)$ be real
confidences and losses in the rounds $t = 0, 1, \dots$. The weights are $w_{t+1}(i) = w_t(i)\,
e^{-\eta \tilde\ell_t(i)}$ with $\tilde\ell_t(i) = c_t(i)\, \ell_t(i) + (1 - c_t(i))\, \hat\ell_t$,
where $\hat\ell_t = \sum_i w_t(i)\, c_t(i)\, \ell_t(i) / \sum_i w_t(i)\, c_t(i)$, read as $0$ when
the denominator is $0$: an awake expert ($c = 1$) is charged its own loss and a sleeping one ($c =
0$) the loss of the learner.

Source: exponential weights as in N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*,
Cambridge University Press, 2006 (not read; unverified), applied to the modified losses of P.
Gaillard, G. Stoltz and T. van Erven, *A Second-order Bound with Excess Losses*, 2014 (not read;
unverified). -/
noncomputable def sleepWeights (η : ℝ) (w₀ : ι → ℝ) (c ℓ : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => w₀
  | t + 1 => fun a => sleepWeights η w₀ c ℓ t a * Real.exp (-η * (c t a * ℓ t a +
      (1 - c t a) * mixLoss (sleepWeights η w₀ c ℓ t) (c t) (ℓ t)))

/-- **Loss of the learner in a round.** For initial weights $w_0(i)$, a real rate $\eta$,
confidences $c_t(i)$ and losses $\ell_t(i)$, the loss of the learner in round $t$ is $\hat\ell_t =
\sum_i w_t(i)\, c_t(i)\, \ell_t(i) / \sum_i w_t(i)\, c_t(i)$, read as $0$ when the denominator is
$0$, where $w_t$ are its weights after $t$ rounds, multiplied in each round by
$e^{-\eta(c(i)\ell(i) + (1 - c(i))\hat\ell)}$.

Source: the confidence-weighted loss in the reduction of P. Gaillard, G. Stoltz and T. van Erven, *A
Second-order Bound with Excess Losses*, 2014 (not read; unverified), here with exponential weights
and zero loss when the denominator vanishes. -/
noncomputable def learnerLoss (η : ℝ) (w₀ : ι → ℝ) (c ℓ : ℕ → ι → ℝ) (t : ℕ) : ℝ :=
  mixLoss (sleepWeights η w₀ c ℓ t) (c t) (ℓ t)

end Defs

section Basic

variable {ι : Type*} [Fintype ι]

-- The weights stay positive.
private lemma sleepWeights_pos {η : ℝ} {w₀ : ι → ℝ} (hw₀ : ∀ i, 0 < w₀ i) (c ℓ : ℕ → ι → ℝ) :
    ∀ t i, 0 < sleepWeights η w₀ c ℓ t i
  | 0, i => hw₀ i
  | t + 1, i => mul_pos (sleepWeights_pos hw₀ c ℓ t i) (Real.exp_pos _)

-- The numerator of the learner's loss is the loss times the denominator, also when no expert is
-- awake.
private lemma num_eq_mixLoss_mul {w c ℓ : ι → ℝ} (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 ≤ c i) :
    ∑ i, w i * c i * ℓ i = mixLoss w c ℓ * ∑ i, w i * c i := by
  by_cases h : ∑ i, w i * c i = 0
  · have h0 : ∀ i, w i * c i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hw j).le (hc j)).1 h i (mem_univ i)
    simp [h0]
  · simp only [mixLoss]
    field_simp

-- With a single expert, the learner's loss is the loss of this expert whenever it is awake.
private lemma mul_learnerLoss_sub_eq_zero [Subsingleton ι] {η : ℝ} {w₀ : ι → ℝ}
    (hw₀ : ∀ i, 0 < w₀ i) {c ℓ : ℕ → ι → ℝ} (hc : ∀ t i, 0 ≤ c t i) (t : ℕ) (i : ι) :
    c t i * (learnerLoss η w₀ c ℓ t - ℓ t i) = 0 := by
  have hw := sleepWeights_pos (η := η) hw₀ c ℓ t
  have h := num_eq_mixLoss_mul (ℓ := ℓ t) hw (hc t)
  rw [Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i] at h
  have h2 : sleepWeights η w₀ c ℓ t i * (c t i * (learnerLoss η w₀ c ℓ t - ℓ t i)) = 0 := by
    rw [learnerLoss]
    linear_combination -h
  exact (mul_eq_zero.1 h2).resolve_left (hw i).ne'

-- The learner's loss lies in `[0, 1]`.
private lemma mixLoss_mem {w c ℓ : ι → ℝ} (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 ≤ c i)
    (hℓ : ∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ 1) : 0 ≤ mixLoss w c ℓ ∧ mixLoss w c ℓ ≤ 1 := by
  have hB : 0 ≤ ∑ i, w i * c i := sum_nonneg fun i _ => mul_nonneg (hw i).le (hc i)
  have hA : 0 ≤ ∑ i, w i * c i * ℓ i :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hw i).le (hc i)) (hℓ i).1
  have hAB : ∑ i, w i * c i * ℓ i ≤ ∑ i, w i * c i :=
    sum_le_sum fun i _ => by
      have := mul_nonneg (hw i).le (hc i)
      nlinarith [(hℓ i).2]
  refine ⟨div_nonneg hA hB, div_le_one_of_le₀ hAB hB⟩

end Basic

/-! ### Reduction to Hedge on the modified losses -/

section Fin

open Cslib.MachineLearning.Hedge

variable {n : ℕ} {η : ℝ} {w₀ : Fin n → ℝ} {c ℓ : ℕ → Fin n → ℝ}

-- The modified losses of round `t`: an expert's own loss when it is awake, the learner's loss
-- when it is asleep.
private noncomputable def tilde (η : ℝ) (w₀ : Fin n → ℝ) (c ℓ : ℕ → Fin n → ℝ) (t : ℕ) :
    Fin n → ℝ :=
  fun j => c t j * ℓ t j + (1 - c t j) * learnerLoss η w₀ c ℓ t

-- The Hedge weights on the modified losses are the sleeping weights.
private lemma weights_tilde (T : ℕ) :
    weights η ((List.range T).map (tilde η w₀ c ℓ)) w₀ = sleepWeights η w₀ c ℓ T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [List.range_succ, List.map_append, weights_append, ih]
    rfl

-- Hedge's loss on a modified round is the learner's loss.
private lemma roundLoss_tilde (hw₀ : ∀ i, 0 < w₀ i) (hc : ∀ t i, 0 ≤ c t i) (hn : 0 < n)
    (t : ℕ) : roundLoss (sleepWeights η w₀ c ℓ t) (tilde η w₀ c ℓ t) = learnerLoss η w₀ c ℓ t := by
  have hw := sleepWeights_pos (η := η) hw₀ c ℓ t
  have hW : 0 < total (sleepWeights η w₀ c ℓ t) :=
    sum_pos (fun i _ => hw i) ⟨⟨0, hn⟩, mem_univ _⟩
  have key := num_eq_mixLoss_mul (ℓ := ℓ t) hw (hc t)
  simp only [roundLoss, tilde, learnerLoss]
  rw [div_eq_iff hW.ne']
  set w := sleepWeights η w₀ c ℓ t
  set L := mixLoss w (c t) (ℓ t)
  have e : ∀ x, w x * (c t x * ℓ t x + (1 - c t x) * L) =
      w x * c t x * ℓ t x + L * w x - L * (w x * c t x) := fun x => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, total]
  rw [key]
  ring

-- Hedge's total loss on the modified losses is the learner's total loss.
private lemma algLoss_tilde (hw₀ : ∀ i, 0 < w₀ i) (hc : ∀ t i, 0 ≤ c t i) (hn : 0 < n)
    (T : ℕ) : algLoss η ((List.range T).map (tilde η w₀ c ℓ)) w₀ =
      ∑ t ∈ range T, learnerLoss η w₀ c ℓ t := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [List.range_succ, List.map_append, algLoss_append, ih, weights_tilde, sum_range_succ]
    simp only [List.map_cons, List.map_nil, algLoss, add_zero,
      roundLoss_tilde hw₀ hc hn T]

-- An expert's total modified loss.
private lemma expertLoss_tilde (i : Fin n) (T : ℕ) :
    expertLoss i ((List.range T).map (tilde η w₀ c ℓ)) = ∑ t ∈ range T, tilde η w₀ c ℓ t i := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [List.range_succ, List.map_append, sum_range_succ, ← ih]
    simp [expertLoss]

-- The modified losses lie in `[0, 1]`.
private lemma bounded_tilde (hw₀ : ∀ i, 0 < w₀ i) (hc : ∀ t i, 0 ≤ c t i ∧ c t i ≤ 1)
    (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (T : ℕ) :
    Bounded ((List.range T).map (tilde η w₀ c ℓ)) := by
  intro x hx j
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
  have hL := mixLoss_mem (sleepWeights_pos (η := η) hw₀ c ℓ t) (fun i => (hc t i).1) (hℓ t)
  simp only [tilde, learnerLoss]
  obtain ⟨hc0, hc1⟩ := hc t j
  obtain ⟨hl0, hl1⟩ := hℓ t j
  constructor <;> nlinarith [hL.1, hL.2]

-- The regret bound for experts indexed by `Fin n`.
private lemma regret_fin (hη : 0 < η) (hw₀ : ∀ i, 0 < w₀ i)
    (hc : ∀ t i, 0 ≤ c t i ∧ c t i ≤ 1) (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (T : ℕ)
    (i : Fin n) :
    ∑ t ∈ range T, c t i * (learnerLoss η w₀ c ℓ t - ℓ t i) ≤
      Real.log ((∑ j, w₀ j) / w₀ i) / η + η * T / 8 := by
  have hn : 0 < n := Fin.pos i
  set ls := (List.range T).map (tilde η w₀ c ℓ) with hls
  have hup := total_weights_le_hoeffding hn hη.le ls w₀ hw₀ (bounded_tilde hw₀ hc hℓ T)
  have hlow : weights η ls w₀ i ≤ total (weights η ls w₀) := by
    refine single_le_sum (fun j _ => ?_) (mem_univ i)
    rw [weights_apply]
    exact mul_nonneg (hw₀ j).le (Real.exp_pos _).le
  rw [weights_apply] at hlow
  have hW : 0 < total w₀ := sum_pos (fun j _ => hw₀ j) ⟨i, mem_univ _⟩
  have hlog := Real.log_le_log (mul_pos (hw₀ i) (Real.exp_pos _)) (hlow.trans hup)
  rw [Real.log_mul (hw₀ i).ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hW.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hA := algLoss_tilde (η := η) (ℓ := ℓ) hw₀ (fun t j => (hc t j).1) hn T
  have hE := expertLoss_tilde (η := η) (w₀ := w₀) (c := c) (ℓ := ℓ) i T
  rw [← hls] at hA hE
  rw [hA, hE] at hlog
  have hlen : (ls.length : ℝ) = T := by simp [hls]
  rw [hlen] at hlog
  have hdiff : ∑ t ∈ range T, c t i * (learnerLoss η w₀ c ℓ t - ℓ t i) =
      ∑ t ∈ range T, learnerLoss η w₀ c ℓ t - ∑ t ∈ range T, tilde η w₀ c ℓ t i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by simp only [tilde]; ring
  have hq : Real.log ((∑ j, w₀ j) / w₀ i) = Real.log (total w₀) - Real.log (w₀ i) :=
    Real.log_div hW.ne' (hw₀ i).ne'
  rw [hdiff, hq]
  rw [div_add_div _ _ hη.ne' (by norm_num : (8 : ℝ) ≠ 0), le_div_iff₀ (by positivity)]
  nlinarith

end Fin

/-! ### Relabelling the experts -/

section Relabel

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

-- The learner's loss does not depend on the names of the experts.
private lemma mixLoss_comp (e : κ ≃ ι) (w c ℓ : ι → ℝ) :
    mixLoss (w ∘ e) (c ∘ e) (ℓ ∘ e) = mixLoss w c ℓ := by
  simp only [mixLoss, Function.comp_apply]
  rw [e.sum_comp (fun i => w i * c i * ℓ i), e.sum_comp (fun i => w i * c i)]

-- The sleeping weights do not depend on the names of the experts.
private lemma sleepWeights_comp (e : κ ≃ ι) (η : ℝ) (w₀ : ι → ℝ) (c ℓ : ℕ → ι → ℝ) :
    ∀ t, sleepWeights η (w₀ ∘ e) (fun s => c s ∘ e) (fun s => ℓ s ∘ e) t =
      sleepWeights η w₀ c ℓ t ∘ e
  | 0 => rfl
  | t + 1 => by
    funext j
    simp only [sleepWeights, Function.comp_apply]
    rw [sleepWeights_comp e η w₀ c ℓ t, mixLoss_comp]
    rfl

-- The learner's losses do not depend on the names of the experts.
private lemma learnerLoss_comp (e : κ ≃ ι) (η : ℝ) (w₀ : ι → ℝ) (c ℓ : ℕ → ι → ℝ) (t : ℕ) :
    learnerLoss η (w₀ ∘ e) (fun s => c s ∘ e) (fun s => ℓ s ∘ e) t = learnerLoss η w₀ c ℓ t := by
  simp only [learnerLoss]
  rw [sleepWeights_comp, mixLoss_comp]

end Relabel

/-! ### The theorems -/

/-- **Regret of exponential weights with sleeping experts.** Let finitely many experts $i$ have
positive initial weights $w_0(i)$ of total $W_0$, and let $\eta > 0$. In each round $t = 0, 1,
\dots$ every expert $i$ has a confidence $c_t(i) \in [0, 1]$ ($1$ when it is awake, $0$ when it is
asleep) and a loss $\ell_t(i) \in [0, 1]$; both may be chosen in any way, depending on the past. If
$\sum_i w_t(i)c_t(i)>0$, the learner plays the law proportional to $w_t(i)c_t(i)$ and pays
$\hat\ell_t = \sum_i w_t(i)c_t(i)\ell_t(i)/\sum_i w_t(i)c_t(i)$; otherwise it pays $0$. Then every
weight is multiplied by $e^{-\eta \tilde\ell_t(i)}$ with $\tilde\ell_t(i) = c_t(i) \ell_t(i) + (1 -
c_t(i)) \hat\ell_t$. Then:

1. for every horizon $T$ and every expert $i$,
   $\sum_{t < T} c_t(i) (\hat\ell_t - \ell_t(i)) \le \log(W_0 / w_0(i))/\eta + \eta T/8$;
2. if all initial weights are $1$ and $\eta = \sqrt{8 \log N / T}$ for the number $N$ of experts and
   a horizon $T$ (so that $N \ge 2$ and $T \ge 1$, because $\eta > 0$), then
   $\sum_{t < T} c_t(i) (\hat\ell_t - \ell_t(i)) \le \sqrt{T \log N / 2}$ for every expert $i$.

For an expert that is awake or asleep in each round, the left side is the regret against $i$ on
the rounds where $i$ is awake.

Source: the confidence-weighted prediction and the reduction to ordinary regret on modified losses
are from P. Gaillard, G. Stoltz and T. van Erven, *A Second-order Bound with Excess Losses*, 2014
(not read; unverified). For unit confidences, item 1 with unit weights and the tuning in item 2 are
the exponential-weights bounds of N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*,
2006, Section 2.2, Theorem 2.2 (not read; unverified); the total-weight argument in Chapter 2 (not
read; unverified) gives item 1 with positive initial weights. Here the reduction also covers rounds
with all confidences zero. -/
theorem sleeping_experts_regret {ι : Type*} [Fintype ι] {η : ℝ} (hη : 0 < η) {w₀ : ι → ℝ}
    (hw₀ : ∀ a, 0 < w₀ a) {c ℓ : ℕ → ι → ℝ} (hc : ∀ t a, 0 ≤ c t a ∧ c t a ≤ 1)
    (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1) :
    (∀ (T : ℕ) (a : ι), ∑ t ∈ Finset.range T, c t a * (learnerLoss η w₀ c ℓ t - ℓ t a) ≤
      Real.log ((∑ j, w₀ j) / w₀ a) / η + η * T / 8) ∧
    (w₀ = (fun _ => 1) → ∀ T : ℕ, η = √(8 * Real.log (Fintype.card ι) / T) → ∀ a : ι,
        ∑ t ∈ Finset.range T, c t a * (learnerLoss η w₀ c ℓ t - ℓ t a) ≤
          √(T * Real.log (Fintype.card ι) / 2)) := by
  have hgen : ∀ (T : ℕ) (i : ι), ∑ t ∈ Finset.range T, c t i * (learnerLoss η w₀ c ℓ t - ℓ t i) ≤
      Real.log ((∑ j, w₀ j) / w₀ i) / η + η * T / 8 := by
    intro T i
    set e := (Fintype.equivFin ι).symm
    have h := regret_fin (η := η) (w₀ := w₀ ∘ e) (c := fun s => c s ∘ e) (ℓ := fun s => ℓ s ∘ e)
      hη (fun j => hw₀ (e j)) (fun t j => hc t (e j)) (fun t j => hℓ t (e j)) T (e.symm i)
    simp only [learnerLoss_comp, Function.comp_apply, Equiv.apply_symm_apply] at h
    rwa [e.sum_comp w₀] at h
  refine ⟨hgen, fun hw T hηT i => ?_⟩
  have h := hgen T i
  have hcard : (∑ j, w₀ j) / w₀ i = Fintype.card ι := by simp [hw]
  rw [hcard] at h
  -- the rate is positive, so `T ≥ 1` and `N ≥ 2`
  have hpos : 0 < 8 * Real.log (Fintype.card ι) / T := Real.sqrt_pos.1 (hηT ▸ hη)
  have hTpos : (0 : ℝ) < T := by
    rcases (Nat.cast_nonneg (α := ℝ) T).eq_or_lt with h0 | h0
    · rw [← h0, div_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact h0
  have hlog : 0 < Real.log (Fintype.card ι) := by
    have := (div_pos_iff_of_pos_right hTpos).1 hpos
    linarith
  have ht := Cslib.MachineLearning.Hedge.hoeffdingBound_tuned hTpos hlog
  simp only [Cslib.MachineLearning.Hedge.hoeffdingBound] at ht
  rw [hηT] at h ⊢
  linarith

/-- **Regret on sets of rounds fixed in advance.** Let $N$ experts have arbitrary confidences
$c_t(i)$ and losses $\ell_t(i)$ in $[0,1]$ in rounds $t=0,1,\dots$. Fix finite sets of rounds
$R_1,\dots,R_m$ and a horizon $T$, with $\log 0=0$ and $x/0=0$. Run the learner with sleeping
experts on the $N m$ pairs $(i, k)$, with unit initial weights, rate $\eta = \sqrt{8 \log(N m)/T}$
($\eta = 0$ if $T = 0$ or $N m \le 1$), confidence $c_t(i)$ for the pair $(i, k)$ in the rounds $t
\in R_k$ and $0$ in the others, and loss $\ell_t(i)$. Write $w_t(i, k)$ for its weights, $c'_t(i,
k)$ for these confidences and $\hat\ell_t$ for its loss. Then:

1. in every round, $\hat\ell_t=\sum_i p_t(i)\ell_t(i)$ with $p_t(i)=\sum_k
   w_t(i,k)c'_t(i,k)/\sum_{j,k}w_t(j,k)c'_t(j,k)$; all coefficients are zero if the denominator
   vanishes;
2. for every expert $i$ and every $k$,
   $\sum_{t < T,\, t \in R_k} c_t(i) (\hat\ell_t - \ell_t(i)) \le \sqrt{T \log(N m)/2}$.

Source: the copies are specialists in the sense of Y. Freund, R. E. Schapire, Y. Singer and M. K.
Warmuth, *Using and Combining Predictors That Specialize*, STOC 1997 (not read; unverified). We
apply the confidence reduction of P. Gaillard, G. Stoltz and T. van Erven, *A Second-order Bound
with Excess Losses*, 2014 (not read; unverified). For unit confidences and sets containing all
rounds before $T$, with $N m \ge 2$ and $T \ge 1$, item 2 is the tuned exponential-weights bound on
the pairs: N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, 2006, §2.2 (not read;
unverified). Derived here: the grouped coefficients in item 1 and the application to the stated sets
including the zero-rate cases. -/
theorem sleeping_experts_subsets {ι : Type*} [Fintype ι] {m T : ℕ} (R : Fin m → Finset ℕ)
    {c ℓ : ℕ → ι → ℝ} (hc : ∀ t a, 0 ≤ c t a ∧ c t a ≤ 1) (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1) :
    let c' : ℕ → ι × Fin m → ℝ := fun t p => c t p.1 * if t ∈ R p.2 then 1 else 0
    let ℓ' : ℕ → ι × Fin m → ℝ := fun t p => ℓ t p.1
    let η := √(8 * Real.log (Fintype.card ι * m) / T)
    let L := learnerLoss η (fun _ => 1) c' ℓ'
    (∀ t, L t = ∑ a, ((∑ k, sleepWeights η (fun _ => 1) c' ℓ' t (a, k) * c' t (a, k)) /
        ∑ p, sleepWeights η (fun _ => 1) c' ℓ' t p * c' t p) * ℓ t a) ∧
    ∀ (a : ι) (k : Fin m),
      ∑ t ∈ (Finset.range T).filter (· ∈ R k), c t a * (L t - ℓ t a) ≤
        √(T * Real.log (Fintype.card ι * m) / 2) := by
  intro c' ℓ' η L
  have hcard : Fintype.card (ι × Fin m) = Fintype.card ι * m := by
    simp [Fintype.card_prod]
  have hc' : ∀ t p, 0 ≤ c' t p ∧ c' t p ≤ 1 := fun t p => by
    simp only [c']
    obtain ⟨h0, h1⟩ := hc t p.1
    split_ifs <;> simp [h0, h1]
  have hℓ' : ∀ t p, 0 ≤ ℓ' t p ∧ ℓ' t p ≤ 1 := fun t p => hℓ t p.1
  refine ⟨fun t => ?_, fun i k => ?_⟩
  · simp only [L, learnerLoss, mixLoss, ℓ', Fintype.sum_prod_type, div_mul_eq_mul_div, sum_mul]
    rw [Finset.sum_div]
  · rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    have hterm : ∀ t, (if t ∈ R k then c t i * (L t - ℓ t i) else 0) =
        c' t (i, k) * (L t - ℓ' t (i, k)) := fun t => by
      simp only [c', ℓ']
      split_ifs <;> ring
    rw [sum_filter, sum_congr rfl fun t _ => hterm t]
    by_cases hNm : 2 ≤ Fintype.card ι * m
    swap
    · -- a single pair: the learner's loss is its loss whenever it is awake
      have hsub : Subsingleton (ι × Fin m) :=
        Fintype.card_le_one_iff_subsingleton.1 (by rw [hcard]; omega)
      rw [sum_eq_zero fun t _ =>
        mul_learnerLoss_sub_eq_zero (fun _ => one_pos) (fun t p => (hc' t p).1) t (i, k)]
      exact Real.sqrt_nonneg _
    have hlog : 0 < Real.log (Fintype.card ι * m) := Real.log_pos (by exact_mod_cast hNm)
    have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
    obtain ⟨-, h⟩ := sleeping_experts_regret hη (fun _ => one_pos) hc' hℓ'
    have h2 := h rfl T (by rw [hcard]; push_cast; rfl) (i, k)
    rw [hcard] at h2
    push_cast at h2
    exact h2

end Cslib.MachineLearning.ExpertsWithConfidences
