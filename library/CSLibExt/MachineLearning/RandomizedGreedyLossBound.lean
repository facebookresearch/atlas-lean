/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineExperts
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The loss of the Randomized Greedy algorithm with binary losses

In the experts setting with `N` actions and losses `0` or `1`, the Randomized Greedy algorithm
plays, in each round, the uniform distribution on the actions of least total loss over the earlier
rounds. Its expected loss over `T` rounds is at most `ln N + (1 + ln N) L_min`, where `L_min` is
the least total loss of a single action.

## Main results

* `expectedLoss_randomizedGreedy_le`: the bound on the expected loss of Randomized Greedy.

The helpers `randomizedGreedy`, the Randomized Greedy rule as a policy, and
`decision_randomizedGreedy_weights`, its probabilities in each round, have `--` comments. The
other declarations are private.

## Implementation notes

The rule reads the leader set `leaders` of `OnlineExperts` from the losses of the earlier rounds,
extended by `0` from the current round on.

With `m_t` the least number of losses of an action before round `t`, `S_t` the set of actions
attaining it, `L_t` the expected loss of Randomized Greedy before round `t` and
`H_n = 1 + 1/2 + ⋯ + 1/n`, the invariant is `L_t + H_{|S_t|} ≤ H_N + H_N m_t`. In a round where
`m_t` stays, the `j` actions of `S_t` that lose `1` leave it, and the algorithm loses
`j / |S_t| ≤ H_{|S_t|} - H_{|S_t| - j}`. In a round where `m_t` grows, every action of `S_t` loses
`1`, the algorithm loses `1`, `H_{|S_t|} ≥ 1` and `H_{|S_{t+1}|} ≤ H_N`. At `T`, `H_{|S_T|} ≥ 1`,
and `H_N ≤ 1 + ln N` (`harmonic_le_one_add_log`).

## References

* A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan,
  T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
  University Press (2007), Chapter 4, 79–102, doi:10.1017/CBO9780511800481.006 (published version,
  not read); read as posted by A. Blum, with its numbering: Section 4.3, Theorem 4.4 and its proof.
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineExperts

open Convexity MathlibExt.GameTheory.Regret Finset

variable {X : Type*} [Fintype X] [Nonempty X]

open scoped Classical in
-- Helper, stated in the theorem's docstring: the Randomized Greedy rule, which plays, after the
-- losses `h` of the first `t` rounds, the uniform distribution on the actions of least total loss
-- over those rounds.
@[nolint docBlame]
noncomputable def randomizedGreedy : Policy X := fun t h =>
  have hS : (univ.filter fun i => i ∈ leaders
      (fun s => if hs : s < t then h ⟨s, hs⟩ else fun _ => ⟨0, by norm_num⟩) t).Nonempty := by
    obtain ⟨a, ha⟩ := leaders_nonempty
      (fun s => if hs : s < t then h ⟨s, hs⟩ else fun _ => ⟨0, by norm_num⟩) t
    exact ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩
  StdSimplex.ofWeights
    (fun i => if i ∈ univ.filter fun i => i ∈ leaders
        (fun s => if hs : s < t then h ⟨s, hs⟩ else fun _ => ⟨0, by norm_num⟩) t then
      1 / (#(univ.filter fun i => i ∈ leaders
        (fun s => if hs : s < t then h ⟨s, hs⟩ else fun _ => ⟨0, by norm_num⟩) t) : ℝ)
      else 0)
    (fun i => by split_ifs <;> positivity)
    (by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      have : (#(univ.filter fun i => i ∈ leaders
          (fun s => if hs : s < t then h ⟨s, hs⟩ else fun _ => ⟨0, by norm_num⟩) t) : ℝ) ≠ 0 := by
        exact_mod_cast hS.card_pos.ne'
      field_simp)

-- The leader set before round `t` depends only on the losses of the rounds before `t`.
private theorem leaders_congr {loss loss' : ℕ → X → Set.Icc (0 : ℝ) 1} {t : ℕ}
    (h : ∀ s : Fin t, loss s.val = loss' s.val) : leaders loss t = leaders loss' t := by
  ext i
  simp only [leaders, bestLoss, cumulativeLoss, Set.mem_ofPred_eq, h]

open scoped Classical in
-- Helper: in round `t`, Randomized Greedy puts probability `1/|S|` on each action of the leader
-- set `S` of the losses of the earlier rounds, and probability `0` on the other actions.
@[nolint docBlame]
theorem decision_randomizedGreedy_weights (loss : ℕ → X → Set.Icc (0 : ℝ) 1) (t : ℕ) (i : X) :
    (decision randomizedGreedy loss t).weights i =
      if i ∈ leaders loss t then 1 / (#(univ.filter fun j => j ∈ leaders loss t) : ℝ) else 0 := by
  have h : leaders (fun s => if hs : s < t then (fun s : Fin t => loss s.val) ⟨s, hs⟩
      else fun _ => ⟨0, by norm_num⟩) t = leaders loss t :=
    leaders_congr fun s => by simp [s.isLt]
  simp only [decision, randomizedGreedy, StdSimplex.ofWeights_weights, h, mem_filter, mem_univ,
    true_and]

section Count

variable (loss : ℕ → X → Set.Icc (0 : ℝ) 1)

-- The number of rounds before `t` in which the action `i` loses `1`.
private noncomputable def count (t : ℕ) (i : X) : ℕ :=
  ∑ s ∈ range t, if (loss s i : ℝ) = 1 then 1 else 0

-- The least such number over the actions.
private noncomputable def minCount (t : ℕ) : ℕ :=
  univ.inf' univ_nonempty (count loss t)

-- The actions attaining it.
private noncomputable def lead (t : ℕ) : Finset X :=
  univ.filter fun i => count loss t i = minCount loss t

omit [Fintype X] [Nonempty X] in
private theorem count_succ (t : ℕ) (i : X) :
    count loss (t + 1) i = count loss t i + if (loss t i : ℝ) = 1 then 1 else 0 := by
  simp only [count, sum_range_succ]

private theorem minCount_le (t : ℕ) (i : X) : minCount loss t ≤ count loss t i :=
  inf'_le _ (mem_univ i)

private theorem mem_lead {t : ℕ} {i : X} : i ∈ lead loss t ↔ count loss t i = minCount loss t := by
  simp [lead]

private theorem lead_nonempty (t : ℕ) : (lead loss t).Nonempty := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty (count loss t)
  exact ⟨i, (mem_lead loss).mpr hi.symm⟩

omit [Fintype X] [Nonempty X] in
-- With binary losses, the total loss of an action is its number of losses.
private theorem cumulativeLoss_eq_count
    (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1) (t : ℕ) (i : X) :
    cumulativeLoss (fun (s : Fin t) a => (loss s.val a : ℝ)) i = count loss t i := by
  rw [cumulativeLoss, Fin.sum_univ_eq_sum_range (fun s => (loss s i : ℝ)) t, count, Nat.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  rcases hloss s i with h | h <;> simp [h]

-- With binary losses, the least total loss of an action is the least number of losses.
private theorem bestLoss_eq (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1) (t : ℕ) :
    bestLoss loss t = minCount loss t := by
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_inf' univ_nonempty (count loss t)
  rw [bestLoss]
  refine le_antisymm ((inf'_le _ (mem_univ i₀)).trans_eq ?_) (le_inf' _ _ fun i _ => ?_)
  · rw [cumulativeLoss_eq_count loss hloss, minCount, hi₀]
  · rw [cumulativeLoss_eq_count loss hloss]
    exact_mod_cast minCount_le loss t i

-- With binary losses, the leader set is the set of actions of least number of losses.
private theorem mem_leaders_iff (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1)
    (t : ℕ) (i : X) : i ∈ leaders loss t ↔ i ∈ lead loss t := by
  rw [mem_lead, leaders, Set.mem_ofPred_eq, cumulativeLoss_eq_count loss hloss,
    bestLoss_eq loss hloss, Nat.cast_inj]

open scoped Classical in
-- The probabilities of Randomized Greedy in round `t`, with binary losses.
private theorem weights_eq (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1)
    (t : ℕ) (i : X) : (decision randomizedGreedy loss t).weights i =
      if i ∈ lead loss t then 1 / (#(lead loss t) : ℝ) else 0 := by
  have h : (univ.filter fun j => j ∈ leaders loss t) = lead loss t := by
    ext j
    rw [mem_filter, mem_leaders_iff loss hloss]
    simp
  rw [decision_randomizedGreedy_weights, h]
  simp only [mem_leaders_iff loss hloss]

open scoped Classical in
-- The expected loss of Randomized Greedy in round `t` is the number of actions of `S_t` that
-- lose `1`, divided by `|S_t|`.
private theorem roundLoss_eq (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1) (t : ℕ) :
    ∑ i, (decision randomizedGreedy loss t).weights i * (loss t i : ℝ) =
      (#((lead loss t).filter fun i => (loss t i : ℝ) = 1) : ℝ) / #(lead loss t) := by
  simp_rw [weights_eq loss hloss, ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, ← mul_sum]
  have hsum : ∑ i ∈ lead loss t, (loss t i : ℝ) =
      #((lead loss t).filter fun i => (loss t i : ℝ) = 1) := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases hloss t i with h | h <;> simp [h]
  rw [hsum]
  ring

-- If an action of `S_t` loses `0` in round `t`, the least number of losses stays.
private theorem minCount_succ_of_mem {t : ℕ} {j : X} (hj : j ∈ lead loss t)
    (hj1 : (loss t j : ℝ) ≠ 1) : minCount loss (t + 1) = minCount loss t := by
  refine le_antisymm ?_ (le_inf' _ _ fun i _ => ?_)
  · refine (minCount_le loss (t + 1) j).trans_eq ?_
    rw [count_succ]
    simp only [hj1, ↓reduceIte, add_zero]
    exact (mem_lead loss).mp hj
  · rw [count_succ]
    have := minCount_le loss t i
    split_ifs <;> omega

-- Then the actions of `S_t` that lose `0` make up `S_{t+1}`.
private theorem lead_succ_of_mem {t : ℕ} {j : X} (hj : j ∈ lead loss t)
    (hj1 : (loss t j : ℝ) ≠ 1) :
    lead loss (t + 1) = (lead loss t).filter fun i => ¬ (loss t i : ℝ) = 1 := by
  have hm := minCount_succ_of_mem loss hj hj1
  ext i
  rw [mem_lead, hm, count_succ, mem_filter, mem_lead]
  have h1 := minCount_le loss t i
  by_cases hi1 : (loss t i : ℝ) = 1
  · simp only [hi1, ↓reduceIte, not_true_eq_false, and_false, iff_false]
    omega
  · simp only [hi1, ↓reduceIte, add_zero, not_false_eq_true, and_true]

-- If every action of `S_t` loses `1` in round `t`, the least number of losses grows by `1`.
private theorem minCount_succ_of_forall {t : ℕ} (h : ∀ j ∈ lead loss t, (loss t j : ℝ) = 1) :
    minCount loss (t + 1) = minCount loss t + 1 := by
  obtain ⟨a, ha⟩ := lead_nonempty loss t
  refine le_antisymm ?_ (le_inf' _ _ fun i _ => ?_)
  · refine (minCount_le loss (t + 1) a).trans_eq ?_
    rw [count_succ]
    simp only [h a ha, ↓reduceIte, (mem_lead loss).mp ha]
  · rw [count_succ]
    by_cases hi : i ∈ lead loss t
    · simp only [h i hi, ↓reduceIte, (mem_lead loss).mp hi, le_refl]
    · have h1 := minCount_le loss t i
      have h2 : count loss t i ≠ minCount loss t := fun e => hi ((mem_lead loss).mpr e)
      split_ifs <;> omega

end Count

-- The harmonic numbers are monotone.
private theorem harmonic_le_harmonic {a b : ℕ} (h : a ≤ b) : (harmonic a : ℝ) ≤ harmonic b := by
  have : harmonic a ≤ harmonic b := by
    unfold harmonic
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => by positivity
  exact_mod_cast this

private theorem one_le_harmonic {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ harmonic n := by
  have h1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic]
  linarith [harmonic_le_harmonic hn]

-- `k / (a + k) ≤ H_{a+k} - H_a`.
private theorem div_le_harmonic_sub (a : ℕ) :
    ∀ k : ℕ, 0 < a + k → (k : ℝ) / (a + k : ℕ) ≤ harmonic (a + k) - harmonic a
  | 0, _ => by simp
  | k + 1, _ => by
    have hs : (harmonic (a + (k + 1)) : ℝ) = harmonic (a + k) + 1 / ((a + k : ℕ) + 1 : ℝ) := by
      rw [← add_assoc, harmonic_succ]
      push_cast
      ring
    rw [hs]
    rcases Nat.eq_zero_or_pos (a + k) with h0 | hpos
    · have ha : a = 0 := by omega
      have hk : k = 0 := by omega
      subst ha hk
      norm_num
    · have ih := div_le_harmonic_sub a k hpos
      have hpos' : (0 : ℝ) < (a + k : ℕ) := by exact_mod_cast hpos
      have h1 : (k : ℝ) / ((a + k : ℕ) + 1 : ℝ) ≤ (k : ℝ) / (a + k : ℕ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg k) hpos' (by linarith)
      have h2 : ((k + 1 : ℕ) : ℝ) / (a + (k + 1) : ℕ) =
          (k : ℝ) / ((a + k : ℕ) + 1 : ℝ) + 1 / ((a + k : ℕ) + 1 : ℝ) := by
        push_cast
        rw [← add_div]
        ring
      rw [h2]
      linarith

-- The invariant `L_t + H_{|S_t|} ≤ H_N + H_N m_t`.
private theorem expectedLoss_add_harmonic_le (loss : ℕ → X → Set.Icc (0 : ℝ) 1)
    (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1) : ∀ t,
    ∑ s ∈ range t, ∑ i, (decision randomizedGreedy loss s).weights i * (loss s i : ℝ) +
        harmonic #(lead loss t) ≤
      harmonic (Fintype.card X) + harmonic (Fintype.card X) * minCount loss t
  | 0 => by
    have hc : ∀ i, count loss 0 i = 0 := fun i => by simp [count]
    have hm : minCount loss 0 = 0 := by
      have := minCount_le loss 0 (Classical.arbitrary X)
      rw [hc] at this
      omega
    have hl : lead loss 0 = univ := by
      ext i
      simp [mem_lead, hc, hm]
    simp [hl, hm]
  | t + 1 => by
    have ih := expectedLoss_add_harmonic_le loss hloss t
    rw [sum_range_succ, roundLoss_eq loss hloss]
    set n := #(lead loss t) with hn
    set k := #((lead loss t).filter fun i => (loss t i : ℝ) = 1) with hk
    have hn1 : 1 ≤ n := card_pos.mpr (lead_nonempty loss t)
    by_cases hA : ∃ j ∈ lead loss t, (loss t j : ℝ) ≠ 1
    · -- the least number of losses stays, and the `k` actions of `S_t` that lose `1` leave it
      obtain ⟨j, hj, hj1⟩ := hA
      rw [minCount_succ_of_mem loss hj hj1, lead_succ_of_mem loss hj hj1]
      have hsplit := card_filter_add_card_filter_not (s := lead loss t)
        (p := fun i => (loss t i : ℝ) = 1)
      rw [← hn, ← hk] at hsplit
      set n' := #((lead loss t).filter fun i => ¬ (loss t i : ℝ) = 1) with hn'
      have hn'1 : 1 ≤ n' := card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, hj1⟩⟩
      have hdiv := div_le_harmonic_sub n' k (by omega)
      rw [show n' + k = n by omega] at hdiv
      linarith
    · -- every action of `S_t` loses `1`, and the least number of losses grows by `1`
      push Not at hA
      rw [minCount_succ_of_forall loss hA]
      have hkn : k = n := by
        rw [hk, hn, filter_true_of_mem hA]
      have hround : (k : ℝ) / n = 1 := by
        rw [hkn]
        exact div_self (by exact_mod_cast (show n ≠ 0 by omega))
      have h1 := one_le_harmonic hn1
      have h2 := harmonic_le_harmonic (card_le_univ (lead loss (t + 1)))
      rw [hround]
      push_cast
      nlinarith

/-- **Randomized greedy loss bound $\ln N + (1 + \ln N) L_{\min}$.** In the experts setting with a
finite set $X$ of $N \ge 1$ actions, let every loss $\ell_t(i)$ of an action $i$ in a round $t$ be
$0$ or $1$, and let $L_i^t = \sum_{s < t} \ell_s(i)$ be the total loss of action $i$ over the rounds
before $t$. The Randomized Greedy algorithm plays in each round $t$ the uniform distribution $p_t$
on the leader set $S^t = \{i : L_i^t = \min_j L_j^t\}$. For every horizon $T$, its expected loss
$L_{RG}^T = \sum_{t < T} \sum_{i \in X} p_t(i)\, \ell_t(i)$ satisfies
$L_{RG}^T \le \ln N + (1 + \ln N) L_{\min}^T$, where $L_{\min}^T = \min_i L_i^T$ is the least total
loss of a single action and $\ln$ is the natural logarithm.

Source: Theorem 4.4 of A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", in
N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
Cambridge University Press (2007), Chapter 4, 79–102, doi:10.1017/CBO9780511800481.006 (published
version, not read), Section 4.3 (read as posted by A. Blum, with its numbering), which states, in
its warm-up where all losses are $0$ or $1$, this bound for the Randomized Greedy algorithm. -/
theorem expectedLoss_randomizedGreedy_le (loss : ℕ → X → Set.Icc (0 : ℝ) 1)
    (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1) (T : ℕ) :
    expectedLoss (fun (t : Fin T) i => (decision randomizedGreedy loss t.val).weights i)
        (fun t i => (loss t.val i : ℝ)) ≤
      Real.log (Fintype.card X) + (1 + Real.log (Fintype.card X)) * bestLoss loss T := by
  have hinv := expectedLoss_add_harmonic_le loss hloss T
  have hexp : expectedLoss (fun (t : Fin T) i => (decision randomizedGreedy loss t.val).weights i)
      (fun t i => (loss t.val i : ℝ)) =
      ∑ s ∈ range T, ∑ i, (decision randomizedGreedy loss s).weights i * (loss s i : ℝ) := by
    rw [expectedLoss, Fin.sum_univ_eq_sum_range
      (fun s => ∑ i, (decision randomizedGreedy loss s).weights i * (loss s i : ℝ)) T]
  have h1 := one_le_harmonic (card_pos.mpr (lead_nonempty loss T))
  have hlog := harmonic_le_one_add_log (Fintype.card X)
  have hm : (0 : ℝ) ≤ minCount loss T := Nat.cast_nonneg _
  rw [hexp, bestLoss_eq loss hloss]
  nlinarith

end Cslib.MachineLearning.OnlineExperts
