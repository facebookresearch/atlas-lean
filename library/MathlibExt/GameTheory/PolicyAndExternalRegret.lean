/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SwitchingCostPolicyRegret
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Policy regret and external regret cannot both be small

Against an opponent whose losses depend on the learner's previous action, regret has two meanings.
External regret asks: on the losses that the learner met, would a fixed action have been better?
Policy regret asks: had the learner played one fixed action in every round, would it have lost less?
Can a learner keep both small?

There are two actions, $0$ and $1$, and $T$ rounds; before the first round the previous action is
$0$. After action $0$ the losses of the two actions are $(\delta, 0)$, after action $1$ they are
$(1, \beta)$. For a sequence of actions with realized loss $L$, the external regret is $L$ minus the
smaller total loss of a fixed action on the losses met along the sequence, and the policy regret is
$L$ minus the smaller of the losses of the two constant sequences. These are the regrets
`pathExternalRegret` and `pathPolicyRegret` along one sequence of actions.

* `lastAction`: the last action of a history, $0$ for the empty history.
* `memoryOneLoss`: the losses $(\delta, 0)$ after action $0$ and $(1, \beta)$ after action $1$.
* `sum_regrets_third`: for $(\delta, \beta) = (1/3, 2/3)$ and $T \ge 2$, every sequence of actions
  has policy regret plus external regret equal to $T/3$, minus $2/3$ if its last action is $1$. So
  if one of the two regrets is at most $r$, the other is at least $(T - 2)/3 - r$.
* `sum_regrets_ge`: for $0 \le \delta$ and $2\delta \le \beta \le 2 - 4\delta$, every sequence of
  $T \ge 0$ actions has policy regret plus external regret at least $\delta(T - 2)$.
* `regrets_switch_last`: for $0 \le \delta$, $2\delta \le \beta$ and $T \ge 2$, the sequence
  $0, \dots, 0, 1$ has policy regret $-\delta$ and external regret $\delta(T - 1)$, so the bound of
  `sum_regrets_ge` is attained.
* `expected_sum_regrets_ge`: under the conditions of `sum_regrets_ge`, the same bound holds for the
  mean under every probability law on the sequences of actions, so for every randomized learner,
  whose play against this deterministic opponent is a law on the sequences of actions; both regrets
  are taken along each sequence and then averaged.
* `regrets_constant`: for $0 \le \delta$, $2\delta \le \beta \le 1$ and $T \ge 2$, playing $0$ in
  every round has policy regret $0$ and external regret $\delta T$; playing $1$ in every round has
  external regret $0$ and policy regret $\beta(T - 1) - \delta T$.
* `exists_sum_regrets_le`: for $\delta \ge 0$, $0 \le \beta \le 1$ and every $T \ge 0$, one of the
  three sequences $0, 0, \dots$, $1, 1, \dots$ and $1, 0, 1, 0, \dots$ has policy regret plus
  external regret at most $T/3$.

**Reading.** With the losses $(1/3, 0)$ after action $0$ and $(1, 2/3)$ after action $1$, the sum of
the two regrets is $T/3$ up to $2/3$ for every sequence of actions, and its mean is at least $(T -
2)/3$ for every randomized learner, both regrets being taken along each sequence and then averaged:
a learner whose regret against one benchmark is at most $r$, or at most $r$ on average, has regret
at least $(T - 2)/3 - r$ against the other, or on average. Among the tables $(\delta, 0; 1, \beta)$
with $\delta \ge 0$ and $0 \le \beta \le 1$, none forces a larger sum: for every $T$ one of three
simple sequences has sum at most $T/3$.



## References

* R. Arora, O. Dekel and A. Tewari, *Online Bandit Learning against an Adaptive Adversary: from
  Regret to Policy Regret*, International Conference on Machine Learning (ICML), 2012.
* N. Merhav, E. Ordentlich, G. Seroussi and M. J. Weinberger, *On sequential strategies for loss
  functions with memory*, IEEE Transactions on Information Theory 48 (2002).
* A. R. Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society, 2017 (authors'
  version of 13 December 2016, Section 18.5.4).
-/

@[expose] public section

open Finset Convexity
open MathlibExt.GameTheory.Regret

namespace MathlibExt.GameTheory.Regret.PolicyAndExternal

variable {T : ℕ}

/-- **Last action of a history.** For a history $(h_0, \dots, h_{t-1})$ of $t$ actions in
$\{0, 1\}$, the action $h_{t-1}$ if $t \ge 1$, and the action $0$ for the empty history.

Source: introduced here as notation. -/
def lastAction {t : ℕ} (h : Fin t → Fin 2) : Fin 2 :=
  if ht : 0 < t then h ⟨t - 1, by omega⟩ else 0

/-- **Losses with memory one.** For real numbers $\delta$ and $\beta$, $T$ rounds and two actions
$0$ and $1$: in a round whose previous action is $0$, action $0$ loses $\delta$ and action $1$ loses
$0$; in a round whose previous action is $1$, action $0$ loses $1$ and action $1$ loses $\beta$;
before the first round the previous action is $0$.

Source: the losses with memory of N. Merhav, E. Ordentlich, G. Seroussi and M. J. Weinberger, *On
sequential strategies for loss functions with memory*, IEEE Transactions on Information Theory 48
(2002), and the adversaries with memory one of R. Arora, O. Dekel and A. Tewari, *Online Bandit
Learning against an Adaptive Adversary: from Regret to Policy Regret*, International Conference on
Machine Learning (ICML), 2012; the table $(\delta, 0; 1, \beta)$ is written here as an example. -/
def memoryOneLoss (δ β : ℝ) : HistoryLoss T (Fin 2) :=
  fun _ h i ↦ !![δ, 0; 1, β] (lastAction h) i

/-! ### The regrets as sums along the sequence of actions -/

-- The sequence of actions preceded by the action `0`: `seqExt a 0 = 0` and
-- `seqExt a (t + 1) = a t` for `t < T`.
private def seqExt (a : Fin T → Fin 2) : ℕ → Fin 2
  | 0 => 0
  | t + 1 => if h : t < T then a ⟨t, h⟩ else 0

-- The last action before round `t` is `seqExt a t`.
private theorem lastAction_priorActions (a : Fin T → Fin 2) (t : Fin T) :
    lastAction (priorActions a t) = seqExt a t.val := by
  rcases t with ⟨t, ht⟩
  cases t with
  | zero => simp [lastAction, seqExt]
  | succ s => simp [lastAction, seqExt, priorActions, show s < T by omega]

-- The action of round `t` is `seqExt a (t + 1)`.
private theorem apply_eq_seqExt (a : Fin T → Fin 2) (t : Fin T) :
    a t = seqExt a (t.val + 1) := by
  simp [seqExt, t.isLt]

-- External regret along the sequence: the realized loss minus the smaller of the losses of the
-- two actions on the realized losses.
private theorem pathExternalRegret_eq (δ β : ℝ) (a : Fin T → Fin 2) :
    pathExternalRegret (memoryOneLoss δ β) a =
      (∑ t ∈ range T, !![δ, 0; 1, β] (seqExt a t) (seqExt a (t + 1))) -
        min (∑ t ∈ range T, !![δ, 0; 1, β] (seqExt a t) 0)
          (∑ t ∈ range T, !![δ, 0; 1, β] (seqExt a t) 1) := by
  unfold pathExternalRegret externalRegret expectedLoss
  rw [show ∀ f : Fin 2 → ℝ, univ.inf' univ_nonempty f = min (f 0) (f 1) from fun _ ↦ rfl]
  simp only [cumulativeLoss, memoryOneLoss, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true, lastAction_priorActions]
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ !![δ, 0; 1, β] (seqExt a t) 0) T,
    Fin.sum_univ_eq_sum_range (fun t ↦ !![δ, 0; 1, β] (seqExt a t) 1) T,
    ← Fin.sum_univ_eq_sum_range (fun t ↦ !![δ, 0; 1, β] (seqExt a t) (seqExt a (t + 1))) T]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  rw [apply_eq_seqExt a t]

-- Policy regret along the sequence: the realized loss minus the smaller of the losses of the two
-- constant sequences.
private theorem pathPolicyRegret_eq (δ β : ℝ) (a : Fin T → Fin 2) :
    pathPolicyRegret (memoryOneLoss δ β) a =
      (∑ t ∈ range T, !![δ, 0; 1, β] (seqExt a t) (seqExt a (t + 1))) -
        min (T * δ) (∑ t ∈ range T, if t = 0 then 0 else β) := by
  unfold pathPolicyRegret
  rw [show ∀ f : Fin 2 → ℝ, univ.inf' univ_nonempty f = min (f 0) (f 1) from fun _ ↦ rfl]
  simp only [memoryOneLoss, lastAction_priorActions]
  have h0 : (∑ t : Fin T, !![δ, 0; 1, β] (lastAction (fun _ : Fin t.val ↦ (0 : Fin 2))) 0) =
      T * δ := by
    simp [lastAction]
  have h1 : (∑ t : Fin T, !![δ, 0; 1, β] (lastAction (fun _ : Fin t.val ↦ (1 : Fin 2))) 1) =
      ∑ t ∈ range T, if t = 0 then 0 else β := by
    rw [← Fin.sum_univ_eq_sum_range (fun t ↦ if t = 0 then (0 : ℝ) else β) T]
    refine sum_congr rfl fun t _ ↦ ?_
    rcases t with ⟨t, ht⟩
    cases t <;> simp [lastAction]
  rw [h0, h1, ← Fin.sum_univ_eq_sum_range
    (fun t ↦ !![δ, 0; 1, β] (seqExt a t) (seqExt a (t + 1))) T]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  rw [apply_eq_seqExt a t]

-- The policy benchmark of the constant sequence of the action `1`.
private theorem sum_ite_zero (β : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ range T, if t = 0 then (0 : ℝ) else β) = (T - 1) * β := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  rw [sum_range_succ']
  simp

-- A sum over the rounds that depends only on the parity of the round.
private theorem sum_parity (x y : ℝ) (T : ℕ) :
    (∑ t ∈ range T, if t % 2 = 0 then x else y) =
      ((T - T / 2 : ℕ) : ℝ) * x + ((T / 2 : ℕ) : ℝ) * y := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [ite_eq_left h, show (n + 1) / 2 = n / 2 by omega,
        show n + 1 - n / 2 = n - n / 2 + 1 by omega]
      push_cast
      ring
    · rw [ite_eq_right (by omega), show (n + 1) / 2 = n / 2 + 1 by omega,
        show n + 1 - (n / 2 + 1) = n - n / 2 by omega]
      push_cast
      ring

/-! ### The table `(1/3, 0; 1, 2/3)` -/

/-- **With losses $(1/3, 0)$ after action $0$ and $(1, 2/3)$ after action $1$, for $T \ge 2$ rounds
every sequence of actions has policy regret plus external regret equal to $T/3$, minus $2/3$ if its
last action is $1$.** Let $T \ge 0$ be a number of rounds and $a_1, \dots, a_T$ actions in
$\{0, 1\}$, with $a_0 = 0$. In round $t$, if $a_{t-1} = 0$ action $0$ loses $\ell_t(0) = 1/3$ and
action $1$ loses $\ell_t(1) = 0$; if $a_{t-1} = 1$, $\ell_t(0) = 1$ and $\ell_t(1) = 2/3$. The
realized loss is $L = \sum_t \ell_t(a_t)$. The external regret is $L - \min_i \sum_t \ell_t(i)$, the
losses $\ell_t$ being those met along $a$; the policy regret is $L - \min(T/3, C)$, where $T/3$ and
$C$ are the losses of the constant sequences $0, \dots, 0$ and $1, \dots, 1$, with $C = 2(T - 1)/3$
for $T \ge 1$ and $C = 0$ for $T = 0$. Then, for $T \ge 2$, the policy regret plus the external
regret equals $T/3 - 2/3$ if $a_T = 1$ and $T/3$ if $a_T = 0$.

Source: in substance, that policy regret and external regret cannot both be small against an
adversary with memory one is in R. Arora, O. Dekel and A. Tewari, *Online Bandit Learning against an
Adaptive Adversary: from Regret to Policy Regret*, International Conference on Machine Learning
(ICML), 2012. Derived here: the table and the exact sum. -/
theorem sum_regrets_third (hT : 2 ≤ T) (a : Fin T → Fin 2) :
    pathPolicyRegret (memoryOneLoss (1 / 3) (2 / 3)) a +
        pathExternalRegret (memoryOneLoss (1 / 3) (2 / 3)) a =
      (T - if a ⟨T - 1, by omega⟩ = 1 then 2 else 0) / 3 := by
  rw [pathPolicyRegret_eq, pathExternalRegret_eq, sum_ite_zero _ (by omega : 1 ≤ T)]
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 3, 0; 1, 2 / 3] with hM
  set e := seqExt a
  set φ : Fin 2 → ℝ := fun p ↦ if p = 0 then 0 else -2 / 3 with hφ
  have hstep : ∀ p q : Fin 2, 2 * M p q - M p 1 - 1 / 3 = 1 / 3 + φ q - φ p := by
    intro p q
    fin_cases p <;> fin_cases q <;> simp [hM, hφ] <;> norm_num
  have hC : (∑ t ∈ range T, M (e t) 1) ≤ ∑ t ∈ range T, M (e t) 0 :=
    sum_le_sum fun t _ ↦ by
      rcases Fin.exists_fin_two.1 ⟨e t, rfl⟩ with h | h <;> rw [h] <;> norm_num [hM]
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  rw [min_eq_left (by nlinarith), min_eq_right hC]
  have htel : (∑ t ∈ range T, (2 * M (e t) (e (t + 1)) - M (e t) 1 - 1 / 3)) =
      T / 3 + φ (e T) - φ (e 0) := by
    rw [sum_congr rfl fun t _ ↦ hstep (e t) (e (t + 1))]
    have := sum_range_sub (fun t ↦ φ (e t)) T
    simp only [add_sub_assoc, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, this]
    ring
  have he0 : φ (e 0) = 0 := by simp [hφ, e, seqExt]
  have heT : e T = a ⟨T - 1, by omega⟩ := by
    obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
    simp [e, seqExt]
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at htel
  rw [he0, heT] at htel
  have hφa : φ (a ⟨T - 1, by omega⟩) = -(if a ⟨T - 1, by omega⟩ = 1 then 2 else 0) / 3 := by
    rcases Fin.exists_fin_two.1 ⟨a ⟨T - 1, by omega⟩, rfl⟩ with h | h <;> rw [h] <;>
      norm_num [hφ]
  rw [hφa] at htel
  linarith

/-! ### The forced sum -/

/-- **With losses $(\delta, 0)$ after action $0$ and $(1, \beta)$ after action $1$, where
$0 \le \delta$ and $2\delta \le \beta \le 2 - 4\delta$, every sequence of $T \ge 0$ actions has
policy regret plus external regret at least $\delta (T - 2)$.** Let $T \ge 0$ be a number of rounds
and $a_1, \dots, a_T$ actions in $\{0, 1\}$, with $a_0 = 0$. In round $t$, if $a_{t-1} = 0$ action
$0$ loses $\ell_t(0) = \delta$ and action $1$ loses $\ell_t(1) = 0$; if $a_{t-1} = 1$,
$\ell_t(0) = 1$ and $\ell_t(1) = \beta$. The realized loss is $L = \sum_t \ell_t(a_t)$. The external
regret is $L - \min_i \sum_t \ell_t(i)$, the losses $\ell_t$ being those met along $a$; the policy
regret is $L - \min(T \delta, C)$, where $T \delta$ and $C$ are the losses of the constant sequences
$0, \dots, 0$ and $1, \dots, 1$, with $C = \beta (T - 1)$ for $T \ge 1$ and $C = 0$ for $T = 0$.
Then the policy regret plus the external regret is at least $\delta (T - 2)$.

Source: in substance, that policy regret and external regret cannot both be small against an
adversary with memory one is in R. Arora, O. Dekel and A. Tewari, *Online Bandit Learning against an
Adaptive Adversary: from Regret to Policy Regret*, International Conference on Machine Learning
(ICML), 2012. Derived here: the family of tables and the constant $\delta$. -/
theorem sum_regrets_ge {δ β : ℝ} (hδ : 0 ≤ δ) (h2δ : 2 * δ ≤ β) (hβ : β ≤ 2 - 4 * δ)
    (a : Fin T → Fin 2) :
    δ * (T - 2) ≤
      pathPolicyRegret (memoryOneLoss δ β) a + pathExternalRegret (memoryOneLoss δ β) a := by
  rw [pathPolicyRegret_eq, pathExternalRegret_eq]
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![δ, 0; 1, β] with hM
  set e := seqExt a
  set φ : Fin 2 → ℝ := fun p ↦ if p = 0 then 0 else -2 * δ with hφ
  have hstep : ∀ p q : Fin 2, δ + φ q - φ p ≤ 2 * M p q - M p 1 - δ := by
    intro p q
    fin_cases p <;> fin_cases q <;> simp [hM, hφ] <;> linarith
  have hsum := sum_le_sum (s := range T) fun t _ ↦ hstep (e t) (e (t + 1))
  have htel : (∑ t ∈ range T, (δ + φ (e (t + 1)) - φ (e t))) = T * δ + φ (e T) - φ (e 0) := by
    have := sum_range_sub (fun t ↦ φ (e t)) T
    simp only [add_sub_assoc, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, this]
  have he0 : φ (e 0) = 0 := by simp [hφ, e, seqExt]
  have heT : -2 * δ ≤ φ (e T) := by
    simp only [hφ]
    split_ifs <;> linarith
  have hK := min_le_left ((T : ℝ) * δ) (∑ t ∈ range T, if t = 0 then 0 else β)
  have hC := min_le_right (∑ t ∈ range T, M (e t) 0) (∑ t ∈ range T, M (e t) 1)
  rw [htel, he0] at hsum
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum
  nlinarith

/-- **With losses $(\delta, 0)$ after action $0$ and $(1, \beta)$ after action $1$, where
$0 \le \delta$ and $2\delta \le \beta$, for $T \ge 2$ the sequence $0, \dots, 0, 1$ has policy
regret $-\delta$ and external regret $\delta (T - 1)$.** Let $T \ge 0$ be a number of rounds and
$a_1, \dots, a_T$ actions in $\{0, 1\}$, with $a_0 = 0$. In round $t$, if $a_{t-1} = 0$ action $0$
loses $\ell_t(0) = \delta$ and action $1$ loses $\ell_t(1) = 0$; if $a_{t-1} = 1$, $\ell_t(0) = 1$
and $\ell_t(1) = \beta$. The realized loss is $L = \sum_t \ell_t(a_t)$. The external regret is
$L - \min_i \sum_t \ell_t(i)$, the losses $\ell_t$ being those met along $a$; the policy regret is
$L - \min(T \delta, C)$, where $T \delta$ and $C$ are the losses of the constant sequences
$0, \dots, 0$ and $1, \dots, 1$, with $C = \beta (T - 1)$ for $T \ge 1$ and $C = 0$ for $T = 0$.
Then for $T \ge 2$ and $a = (0, \dots, 0, 1)$ the policy regret is $-\delta$ and the external regret
is $\delta (T - 1)$; their sum is $\delta (T - 2)$.

Source: derived here. -/
theorem regrets_switch_last {δ β : ℝ} (hδ : 0 ≤ δ) (h2δ : 2 * δ ≤ β) (hT : 2 ≤ T) :
    pathPolicyRegret (memoryOneLoss δ β) (fun t : Fin T ↦ if t.val + 1 = T then 1 else 0) = -δ ∧
    pathExternalRegret (memoryOneLoss δ β) (fun t : Fin T ↦ if t.val + 1 = T then 1 else 0) =
      δ * (T - 1) := by
  set a : Fin T → Fin 2 := fun t ↦ if t.val + 1 = T then 1 else 0
  have he : ∀ t < T, seqExt a t = 0 ∧ seqExt a (t + 1) = if t + 1 = T then 1 else 0 := by
    intro t ht
    refine ⟨?_, by simp [seqExt, ht, a]⟩
    cases t with
    | zero => rfl
    | succ s => simp [seqExt, show s < T by omega, a, show s + 1 ≠ T by omega]
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have hR : (∑ t ∈ range (n + 1), !![δ, 0; 1, β] (seqExt a t) (seqExt a (t + 1))) = n * δ := by
    rw [sum_congr rfl fun t ht ↦ by
      rw [(he t (mem_range.1 ht)).1, (he t (mem_range.1 ht)).2]]
    rw [sum_range_succ, sum_congr rfl fun t ht ↦ by
      rw [ite_eq_right (show t + 1 ≠ n + 1 by have := mem_range.1 ht; omega)]]
    simp
  have hC0 : (∑ t ∈ range (n + 1), !![δ, 0; 1, β] (seqExt a t) 0) = (n + 1) * δ := by
    rw [sum_congr rfl fun t ht ↦ by rw [(he t (mem_range.1 ht)).1]]
    simp
  have hC1 : (∑ t ∈ range (n + 1), !![δ, 0; 1, β] (seqExt a t) 1) = 0 := by
    rw [sum_congr rfl fun t ht ↦ by rw [(he t (mem_range.1 ht)).1]]
    simp
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [pathPolicyRegret_eq, pathExternalRegret_eq, hR, hC0, hC1, sum_ite_zero β (by omega)]
  push_cast
  constructor
  · rw [min_eq_left (by nlinarith)]
    ring
  · rw [min_eq_right (by positivity)]
    ring

/-- **For losses $(\delta, 0)$ after action $0$ and $(1, \beta)$ after action $1$, where $0 \le
\delta$ and $2\delta \le \beta \le 2 - 4\delta$, and every probability law on the sequences of $T
\ge 0$ actions, the mean of policy regret plus external regret is at least $\delta (T - 2)$.** Let
$T \ge 0$ be a number of rounds and $a_1, \dots, a_T$ actions in $\{0, 1\}$, with $a_0 = 0$. In
round $t$, if $a_{t-1} = 0$ action $0$ loses $\ell_t(0) = \delta$ and action $1$ loses $\ell_t(1) =
0$; if $a_{t-1} = 1$, $\ell_t(0) = 1$ and $\ell_t(1) = \beta$. The realized loss is $L = \sum_t
\ell_t(a_t)$. The external regret is $L - \min_i \sum_t \ell_t(i)$, the losses $\ell_t$ being those
met along $a$; the policy regret is $L - \min(T \delta, C)$, where $T \delta$ and $C$ are the losses
of the constant sequences $0, \dots, 0$ and $1, \dots, 1$, with $C = \beta (T - 1)$ for $T \ge 1$
and $C = 0$ for $T = 0$. Let $\mu$ be a probability law on $\{0, 1\}^T$. Then the mean under $\mu$
of the policy regret plus the external regret of $a$ is at least $\delta (T - 2)$. A randomized
learner, whose play against this deterministic opponent is a law on the sequences of actions, is
covered by the statement; both regrets are taken along each sequence and then averaged.

Source: in substance, that policy regret and external regret cannot both be small against an
adversary with memory one is in R. Arora, O. Dekel and A. Tewari, *Online Bandit Learning against an
Adaptive Adversary: from Regret to Policy Regret*, International Conference on Machine Learning
(ICML), 2012. Derived here: the family of tables and the constant $\delta$. -/
theorem expected_sum_regrets_ge {δ β : ℝ} (hδ : 0 ≤ δ) (h2δ : 2 * δ ≤ β) (hβ : β ≤ 2 - 4 * δ)
    (μ : StdSimplex ℝ (Fin T → Fin 2)) :
    δ * (T - 2) ≤ ∑ a, μ.weights a * (pathPolicyRegret (memoryOneLoss δ β) a +
      pathExternalRegret (memoryOneLoss δ β) a) := by
  calc δ * (T - 2) = ∑ a, μ.weights a * (δ * (T - 2)) := by
        rw [← sum_mul, μ.total_of_fintype, one_mul]
    _ ≤ _ := sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (sum_regrets_ge hδ h2δ hβ a) (StdSimplex.weights_nonneg a)

/-! ### Constant play -/

/-- **With losses $(\delta, 0)$ after action $0$ and $(1, \beta)$ after action $1$, where
$0 \le \delta$, $2\delta \le \beta \le 1$ and $T \ge 2$, playing $0$ in every round has policy
regret $0$ and external regret $\delta T$, and playing $1$ in every round has policy regret
$\beta(T - 1) - \delta T$ and external regret $0$.** Let $T \ge 0$ be a number of rounds and
$a_1, \dots, a_T$ actions in $\{0, 1\}$, with $a_0 = 0$. In round $t$, if $a_{t-1} = 0$ action $0$
loses $\ell_t(0) = \delta$ and action $1$ loses $\ell_t(1) = 0$; if $a_{t-1} = 1$, $\ell_t(0) = 1$
and $\ell_t(1) = \beta$. The realized loss is $L = \sum_t \ell_t(a_t)$. The external regret is
$L - \min_i \sum_t \ell_t(i)$, the losses $\ell_t$ being those met along $a$; the policy regret is
$L - \min(T \delta, C)$, where $T \delta$ and $C$ are the losses of the constant sequences
$0, \dots, 0$ and $1, \dots, 1$, with $C = \beta (T - 1)$ for $T \ge 1$ and $C = 0$ for $T = 0$.
Then for $T \ge 2$:

1. for $a = (0, \dots, 0)$ the policy regret is $0$ and the external regret is $\delta T$;
2. for $a = (1, \dots, 1)$ the policy regret is $\beta(T - 1) - \delta T$ and the external regret is
   $0$.

Source: derived here. -/
theorem regrets_constant {δ β : ℝ} (hδ : 0 ≤ δ) (h2δ : 2 * δ ≤ β) (hβ1 : β ≤ 1) (hT : 2 ≤ T) :
    (pathPolicyRegret (memoryOneLoss δ β) (fun _ : Fin T ↦ 0) = 0 ∧
      pathExternalRegret (memoryOneLoss δ β) (fun _ : Fin T ↦ 0) = δ * T) ∧
    (pathPolicyRegret (memoryOneLoss δ β) (fun _ : Fin T ↦ 1) = β * (T - 1) - δ * T ∧
      pathExternalRegret (memoryOneLoss δ β) (fun _ : Fin T ↦ 1) = 0) := by
  have hK : (T : ℝ) * δ ≤ (T - 1) * β := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  have hzero : ∀ t, seqExt (fun _ : Fin T ↦ (0 : Fin 2)) t = 0 := by
    intro t; cases t <;> simp [seqExt]
  have hone : ∀ t < T + 1, seqExt (fun _ : Fin T ↦ (1 : Fin 2)) t = if t = 0 then 0 else 1 := by
    intro t ht; cases t with
    | zero => rfl
    | succ s => simp [seqExt, show s < T by omega]
  refine ⟨?_, ?_⟩
  · rw [pathPolicyRegret_eq, pathExternalRegret_eq]
    simp only [hzero, sum_ite_zero β (by omega : 1 ≤ T)]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, sum_const, card_range,
      nsmul_eq_mul, mul_zero]
    constructor
    · rw [min_eq_left hK]; ring
    · rw [min_eq_right (by positivity)]; ring
  · rw [pathPolicyRegret_eq, pathExternalRegret_eq, sum_ite_zero β (by omega : 1 ≤ T)]
    have hR : (∑ t ∈ range T, !![δ, 0; 1, β] (seqExt (fun _ : Fin T ↦ (1 : Fin 2)) t)
        (seqExt (fun _ : Fin T ↦ (1 : Fin 2)) (t + 1))) = (T - 1) * β := by
      rw [← sum_ite_zero β (by omega : 1 ≤ T)]
      refine sum_congr rfl fun t ht ↦ ?_
      have ht' := mem_range.1 ht
      rw [hone t (by omega), hone (t + 1) (by omega)]
      split_ifs <;> simp_all
    have hC0 : (∑ t ∈ range T, !![δ, 0; 1, β] (seqExt (fun _ : Fin T ↦ (1 : Fin 2)) t) 0) =
        δ + (T - 1) := by
      obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
      rw [sum_range_succ']
      rw [sum_congr rfl fun t ht ↦ by rw [hone (t + 1) (by have := mem_range.1 ht; omega)]]
      simp [hone 0 (by omega)]
      ring
    have hC1 : (∑ t ∈ range T, !![δ, 0; 1, β] (seqExt (fun _ : Fin T ↦ (1 : Fin 2)) t) 1) =
        (T - 1) * β := by
      rw [← sum_ite_zero β (by omega : 1 ≤ T)]
      refine sum_congr rfl fun t ht ↦ ?_
      rw [hone t (by have := mem_range.1 ht; omega)]
      split_ifs <;> simp
    rw [hR, hC0, hC1]
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
    constructor
    · rw [min_eq_left hK]; ring
    · rw [min_eq_right (by nlinarith)]; ring

/-! ### No table with $\delta \ge 0$ and $0 \le \beta \le 1$ forces a larger sum -/

/-- **With losses $(\delta, 0)$ after action $0$ and $(1, \beta)$ after action $1$, where
$\delta \ge 0$ and $0 \le \beta \le 1$, for every $T \ge 0$ one of the three sequences
$0, 0, \dots$, $1, 1, \dots$ and $1, 0, 1, 0, \dots$ of length $T$ has policy regret plus external
regret at most $T/3$.** Let $T \ge 0$ be a number of rounds and $a_1, \dots, a_T$ actions in
$\{0, 1\}$, with $a_0 = 0$. In round $t$, if $a_{t-1} = 0$ action $0$ loses $\ell_t(0) = \delta$ and
action $1$ loses $\ell_t(1) = 0$; if $a_{t-1} = 1$, $\ell_t(0) = 1$ and $\ell_t(1) = \beta$. The
realized loss is $L = \sum_t \ell_t(a_t)$. The external regret is $L - \min_i \sum_t \ell_t(i)$, the
losses $\ell_t$ being those met along $a$; the policy regret is $L - \min(T \delta, C)$, where
$T \delta$ and $C$ are the losses of the constant sequences $0, \dots, 0$ and $1, \dots, 1$, with
$C = \beta (T - 1)$ for $T \ge 1$ and $C = 0$ for $T = 0$. Then for one of the three sequences
$a = (0, \dots, 0)$, $a = (1, \dots, 1)$ and $a = (1, 0, 1, 0, \dots)$ the policy regret plus the
external regret is at most $T/3$.

Source: derived here. -/
theorem exists_sum_regrets_le {δ β : ℝ} (hδ : 0 ≤ δ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ a ∈ ({fun _ ↦ 0, fun _ ↦ 1, fun t ↦ if t.val % 2 = 0 then 1 else 0} :
      Set (Fin T → Fin 2)),
      pathPolicyRegret (memoryOneLoss δ β) a + pathExternalRegret (memoryOneLoss δ β) a ≤
        T / 3 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · refine ⟨fun _ ↦ 0, by simp, ?_⟩
    rw [pathPolicyRegret_eq, pathExternalRegret_eq]
    simp
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![δ, 0; 1, β] with hM
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  -- the three sums
  have hzero : ∀ t, seqExt (fun _ : Fin T ↦ (0 : Fin 2)) t = 0 := by
    intro t; cases t <;> simp [seqExt]
  have S0 : pathPolicyRegret (memoryOneLoss δ β) (fun _ : Fin T ↦ 0) +
      pathExternalRegret (memoryOneLoss δ β) (fun _ : Fin T ↦ 0) =
        2 * (T * δ) - min (T * δ) ((T - 1) * β) := by
    rw [pathPolicyRegret_eq, pathExternalRegret_eq, sum_ite_zero β hT]
    simp only [hzero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, sum_const, card_range,
      nsmul_eq_mul, mul_zero]
    rw [min_eq_right (by positivity : (0 : ℝ) ≤ T * δ)]
    ring
  have hone : ∀ t < T + 1, seqExt (fun _ : Fin T ↦ (1 : Fin 2)) t = if t = 0 then 0 else 1 := by
    intro t ht; cases t with
    | zero => rfl
    | succ s => simp [seqExt, show s < T by omega]
  have S1 : pathPolicyRegret (memoryOneLoss δ β) (fun _ : Fin T ↦ 1) +
      pathExternalRegret (memoryOneLoss δ β) (fun _ : Fin T ↦ 1) =
        (T - 1) * β - min (T * δ) ((T - 1) * β) := by
    rw [pathPolicyRegret_eq, pathExternalRegret_eq, sum_ite_zero β hT]
    have hR : (∑ t ∈ range T, M (seqExt (fun _ : Fin T ↦ (1 : Fin 2)) t)
        (seqExt (fun _ : Fin T ↦ (1 : Fin 2)) (t + 1))) = (T - 1) * β := by
      rw [← sum_ite_zero β hT]
      refine sum_congr rfl fun t ht ↦ ?_
      have ht' := mem_range.1 ht
      rw [hone t (by omega), hone (t + 1) (by omega)]
      split_ifs <;> simp_all
    have hC0 : (∑ t ∈ range T, M (seqExt (fun _ : Fin T ↦ (1 : Fin 2)) t) 0) = δ + (T - 1) := by
      obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
      rw [sum_range_succ']
      rw [sum_congr rfl fun t ht ↦ by rw [hone (t + 1) (by have := mem_range.1 ht; omega)]]
      simp [hone 0 (by omega), hM]
      ring
    have hC1 : (∑ t ∈ range T, M (seqExt (fun _ : Fin T ↦ (1 : Fin 2)) t) 1) = (T - 1) * β := by
      rw [← sum_ite_zero β hT]
      refine sum_congr rfl fun t ht ↦ ?_
      rw [hone t (by have := mem_range.1 ht; omega)]
      split_ifs <;> simp [hM]
    rw [hR, hC0, hC1, min_eq_right (show (T - 1 : ℝ) * β ≤ δ + (T - 1) by nlinarith)]
    ring
  have halt : ∀ t < T + 1, seqExt (fun t : Fin T ↦ if t.val % 2 = 0 then (1 : Fin 2) else 0) t =
      if t % 2 = 0 then 0 else 1 := by
    intro t ht; cases t with
    | zero => rfl
    | succ s =>
      simp only [seqExt, show s < T by omega, dite_true]
      rcases Nat.mod_two_eq_zero_or_one s with h | h
      · rw [ite_eq_left h, ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have S2 : pathPolicyRegret (memoryOneLoss δ β) (fun t : Fin T ↦ if t.val % 2 = 0 then 1 else 0) +
      pathExternalRegret (memoryOneLoss δ β) (fun t : Fin T ↦ if t.val % 2 = 0 then 1 else 0) =
      (2 - β) * ((T / 2 : ℕ) : ℝ) - min (T * δ) ((T - 1) * β) := by
    rw [pathPolicyRegret_eq, pathExternalRegret_eq, sum_ite_zero β hT]
    have hR : (∑ t ∈ range T, M (seqExt (fun t : Fin T ↦ if t.val % 2 = 0 then (1 : Fin 2) else 0)
        t) (seqExt (fun t : Fin T ↦ if t.val % 2 = 0 then (1 : Fin 2) else 0) (t + 1))) =
        ((T / 2 : ℕ) : ℝ) := by
      rw [sum_congr rfl fun t ht ↦ by
        rw [halt t (by have := mem_range.1 ht; omega), halt (t + 1)
          (by have := mem_range.1 ht; omega)]]
      have := sum_parity 0 1 T
      simp only [mul_zero, zero_add, mul_one] at this
      rw [← this]
      refine sum_congr rfl fun t _ ↦ ?_
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left h]; simp [hM]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; simp [hM]
    have hC : ∀ i : Fin 2, (∑ t ∈ range T, M (seqExt (fun t : Fin T ↦
        if t.val % 2 = 0 then (1 : Fin 2) else 0) t) i) =
        ∑ t ∈ range T, if t % 2 = 0 then M 0 i else M 1 i := by
      intro i
      refine sum_congr rfl fun t ht ↦ ?_
      rw [halt t (by have := mem_range.1 ht; omega)]
      split_ifs <;> rfl
    rw [hR, hC 0, hC 1, sum_parity, sum_parity]
    have hM01 : M 0 1 = 0 := by simp [hM]
    have hM11 : M 1 1 = β := by simp [hM]
    have hM00 : M 0 0 = δ := by simp [hM]
    have hM10 : M 1 0 = 1 := by simp [hM]
    rw [hM01, hM11, hM00, hM10]
    have hk : ((T - T / 2 : ℕ) : ℝ) = T - ((T / 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.div_le_self T 2)]
    have hk0 : (0 : ℝ) ≤ ((T / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hkT : ((T / 2 : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.div_le_self T 2
    rw [hk, min_eq_right (show ((T : ℝ) - ((T / 2 : ℕ) : ℝ)) * 0 + ((T / 2 : ℕ) : ℝ) * β ≤
      (T - ((T / 2 : ℕ) : ℝ)) * δ + ((T / 2 : ℕ) : ℝ) * 1 by nlinarith)]
    ring
  -- the case analysis
  have h2k : 2 * ((T / 2 : ℕ) : ℝ) ≤ T := by
    have : 2 * (T / 2) ≤ T := Nat.mul_div_le T 2
    exact_mod_cast this
  by_cases hm : (T : ℝ) * δ ≤ (T - 1) * β
  · rw [min_eq_left hm] at S0 S1 S2
    by_cases h3 : 3 * δ ≤ 1
    · exact ⟨fun _ ↦ 0, by simp, by rw [S0]; nlinarith⟩
    · by_cases h1 : (T - 1) * β - T * δ ≤ T / 3
      · exact ⟨fun _ ↦ 1, by simp, by rw [S1]; exact h1⟩
      · refine ⟨fun t ↦ if t.val % 2 = 0 then 1 else 0, by simp, ?_⟩
        rw [S2]
        nlinarith
  · push Not at hm
    rw [min_eq_right hm.le] at S1
    exact ⟨fun _ ↦ 1, by simp, by rw [S1, sub_self]; positivity⟩

end MathlibExt.GameTheory.Regret.PolicyAndExternal
