/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineExperts
public import CSLibExt.MachineLearning.FollowTheLeader

/-!
# The loss of the Greedy algorithm with binary losses

In the experts setting with `N` actions and losses `0` or `1`, the Greedy algorithm plays, in each
round, the least-index action of least total loss over the earlier rounds. Its total loss over `T`
rounds is at most `N` times the least total loss of a single action, plus `N - 1`.

## Main results

* `expectedLoss_greedy_le`: the bound on the loss of Greedy.

The helpers `greedy`, the Greedy rule, `greedy_le`, `greedy_le_of_le` and `isFTL_greedy`, which say
that it plays the least-index action of least total loss and follows the leader, have `--`
comments. The other declarations are private.

## Implementation notes

The actions are `Fin N`, so the action `i` is the source's action `i + 1`.

The bound holds for every play that follows the leader, with ties broken in any way. With `m_t`
the least number of losses of an action before round `t` and `S_t` the set of actions attaining it,
the play's number of losses before round `t` plus `|S_t|` is at most `N + N m_t`. In a round where
`m_t` stays, a loss of the play removes the played action from `S_t`; in a round where `m_t`
grows, `|S_t| ≥ 1` before and `|S_{t+1}| ≤ N` after. At `t = T`, `|S_T| ≥ 1`.

## References

* A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan,
  T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
  University Press (2007), Chapter 4, 79–102, doi:10.1017/CBO9780511800481.006 (published version,
  not read); read as posted by A. Blum, with its numbering: Section 4.3, Theorem 4.2 and its proof.
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineExperts

open Convexity MathlibExt.GameTheory.Regret Finset
open Cslib.MachineLearning.FollowTheLeader (cumLoss IsFTL)

variable {N : ℕ} [NeZero N]

open scoped Classical in
-- Helper, stated in the theorem's docstring: the Greedy rule, which plays, after the losses `h` of
-- the first `t` rounds, the least-index action of least total loss over those rounds.
@[nolint docBlame]
noncomputable def greedy (t : ℕ) (h : Fin t → Fin N → Set.Icc (0 : ℝ) 1) : Fin N :=
  (univ.filter fun i => ∀ j, ∑ s, (h s i : ℝ) ≤ ∑ s, (h s j : ℝ)).min' (by
    obtain ⟨i, -, hi⟩ := exists_min_image univ (fun i => ∑ s, (h s i : ℝ)) univ_nonempty
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, fun j => hi j (mem_univ j)⟩⟩)

-- Helper: the Greedy rule plays an action of least total loss.
@[nolint docBlame]
theorem greedy_le (t : ℕ) (h : Fin t → Fin N → Set.Icc (0 : ℝ) 1) (j : Fin N) :
    ∑ s, (h s (greedy t h) : ℝ) ≤ ∑ s, (h s j : ℝ) := by
  classical
  have h' := min'_mem (univ.filter fun i => ∀ j, ∑ s, (h s i : ℝ) ≤ ∑ s, (h s j : ℝ)) (by
    obtain ⟨i, -, hi⟩ := exists_min_image univ (fun i => ∑ s, (h s i : ℝ)) univ_nonempty
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, fun j => hi j (mem_univ j)⟩⟩)
  exact (mem_filter.mp h').2 j

-- Helper: the Greedy rule plays the least index among the actions of least total loss.
@[nolint docBlame]
theorem greedy_le_of_le (t : ℕ) (h : Fin t → Fin N → Set.Icc (0 : ℝ) 1) {i : Fin N}
    (hi : ∀ j, ∑ s, (h s i : ℝ) ≤ ∑ s, (h s j : ℝ)) : greedy t h ≤ i := by
  classical
  unfold greedy
  exact min'_le _ _ (mem_filter.mpr ⟨mem_univ i, hi⟩)

-- Helper: the play of the Greedy rule follows the leader.
@[nolint docBlame]
theorem isFTL_greedy (loss : ℕ → Fin N → Set.Icc (0 : ℝ) 1) :
    IsFTL (fun t i => (loss t i : ℝ)) fun t => greedy t fun s => loss s.val := by
  intro t
  refine isMinOn_univ_iff.mpr fun j => ?_
  have h := greedy_le t (fun s => loss s.val) j
  simp only [cumLoss]
  rwa [← Fin.sum_univ_eq_sum_range (fun s => (loss s _ : ℝ)) t,
    ← Fin.sum_univ_eq_sum_range (fun s => (loss s j : ℝ)) t]

section Count

variable (loss : ℕ → Fin N → Set.Icc (0 : ℝ) 1)

-- The number of rounds before `t` in which the action `i` loses `1`.
private noncomputable def count (t : ℕ) (i : Fin N) : ℕ :=
  ∑ s ∈ range t, if (loss s i : ℝ) = 1 then 1 else 0

-- The least such number over the actions.
private noncomputable def minCount (t : ℕ) : ℕ :=
  univ.inf' univ_nonempty (count loss t)

-- The actions attaining it.
private noncomputable def leaders' (t : ℕ) : Finset (Fin N) :=
  univ.filter fun i => count loss t i = minCount loss t

omit [NeZero N] in
private theorem count_succ (t : ℕ) (i : Fin N) :
    count loss (t + 1) i = count loss t i + if (loss t i : ℝ) = 1 then 1 else 0 := by
  simp only [count, sum_range_succ]

private theorem minCount_le (t : ℕ) (i : Fin N) : minCount loss t ≤ count loss t i :=
  inf'_le _ (mem_univ i)

private theorem mem_leaders' {t : ℕ} {i : Fin N} :
    i ∈ leaders' loss t ↔ count loss t i = minCount loss t := by
  simp [leaders']

private theorem leaders'_nonempty (t : ℕ) : (leaders' loss t).Nonempty := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty (count loss t)
  exact ⟨i, (mem_leaders' loss).mpr hi.symm⟩

-- With binary losses, the cumulative loss of an action is its number of losses.
omit [NeZero N] in
private theorem cumLoss_eq_count (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1)
    (t : ℕ) (i : Fin N) : cumLoss (fun t i => (loss t i : ℝ)) t i = count loss t i := by
  simp only [cumLoss, count, Nat.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  rcases hloss s i with h | h <;> simp [h]

-- A play that follows the leader plays, with binary losses, an action of least number of losses.
private theorem count_eq_minCount (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1)
    {a : ℕ → Fin N} (ha : IsFTL (fun t i => (loss t i : ℝ)) a) (t : ℕ) :
    count loss t (a t) = minCount loss t := by
  refine le_antisymm (le_inf' _ _ fun j _ => ?_) (minCount_le loss t _)
  have h := ha.le t j
  rw [cumLoss_eq_count loss hloss, cumLoss_eq_count loss hloss] at h
  exact_mod_cast h

-- The number of rounds before `t` in which the play `a` loses `1`.
private noncomputable def playCount (a : ℕ → Fin N) (t : ℕ) : ℕ :=
  ∑ s ∈ range t, if (loss s (a s) : ℝ) = 1 then 1 else 0

-- The invariant: the play's number of losses before round `t` plus the number of actions of least
-- number of losses is at most `N + N m_t`.
private theorem playCount_add_card_le (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1)
    {a : ℕ → Fin N} (ha : IsFTL (fun t i => (loss t i : ℝ)) a) :
    ∀ t, playCount loss a t + #(leaders' loss t) ≤ N + N * minCount loss t
  | 0 => by
    have hc : ∀ i, count loss 0 i = 0 := fun i => by simp [count]
    have hm : minCount loss 0 = 0 := by
      have := minCount_le loss 0 (0 : Fin N)
      rw [hc] at this
      omega
    have hl : #(leaders' loss 0) ≤ N := by
      simpa using card_le_univ (leaders' loss 0)
    simp only [playCount, range_zero, sum_empty, zero_add, hm, mul_zero, add_zero]
    exact hl
  | t + 1 => by
    have ih := playCount_add_card_le hloss ha t
    have hat : a t ∈ leaders' loss t := (mem_leaders' loss).mpr (count_eq_minCount loss hloss ha t)
    have hpc : playCount loss a (t + 1) =
        playCount loss a t + if (loss t (a t) : ℝ) = 1 then 1 else 0 := by
      simp only [playCount, sum_range_succ]
    have hcardS : 1 ≤ #(leaders' loss t) := card_pos.mpr ⟨a t, hat⟩
    have hcardL : #(leaders' loss (t + 1)) ≤ N := by
      simpa using card_le_univ (leaders' loss (t + 1))
    set m := minCount loss t with hm
    by_cases hzero : ∃ j ∈ leaders' loss t, (loss t j : ℝ) ≠ 1
    · -- the least number of losses stays at `m`
      obtain ⟨j, hj, hj1⟩ := hzero
      have hm' : minCount loss (t + 1) = m := by
        refine le_antisymm ?_ (le_inf' _ _ fun i _ => ?_)
        · refine (minCount_le loss (t + 1) j).trans_eq ?_
          rw [count_succ, ite_eq_right hj1, add_zero]
          exact (mem_leaders' loss).mp hj
        · rw [count_succ]
          have := minCount_le loss t i
          omega
      have hsub : leaders' loss (t + 1) ⊆ (leaders' loss t).filter
          fun i => (loss t i : ℝ) ≠ 1 := by
        intro i hi
        rw [mem_leaders', hm', count_succ] at hi
        have h1 := minCount_le loss t i
        rw [mem_filter, mem_leaders']
        by_cases hi1 : (loss t i : ℝ) = 1
        · rw [ite_eq_left hi1] at hi
          omega
        · rw [ite_eq_right hi1] at hi
          exact ⟨by omega, hi1⟩
      rw [hpc, hm']
      by_cases ha1 : (loss t (a t) : ℝ) = 1
      · rw [ite_eq_left ha1]
        have hsub' : (leaders' loss t).filter (fun i => (loss t i : ℝ) ≠ 1) ⊆
            (leaders' loss t).erase (a t) := by
          intro i hi
          rw [mem_filter] at hi
          exact mem_erase.mpr ⟨fun h => hi.2 (h ▸ ha1), hi.1⟩
        have hc := (card_le_card (hsub.trans hsub')).trans_eq (card_erase_of_mem hat)
        omega
      · rw [ite_eq_right ha1, add_zero]
        have hc := card_le_card (hsub.trans (filter_subset _ _))
        omega
    · -- every action of least number of losses loses `1`, and the least number grows to `m + 1`
      push Not at hzero
      have hm' : minCount loss (t + 1) = m + 1 := by
        refine le_antisymm ?_ (le_inf' _ _ fun i _ => ?_)
        · refine (minCount_le loss (t + 1) (a t)).trans_eq ?_
          rw [count_succ, ite_eq_left (hzero _ hat), (mem_leaders' loss).mp hat]
        · rw [count_succ]
          by_cases hi : i ∈ leaders' loss t
          · rw [ite_eq_left (hzero i hi), (mem_leaders' loss).mp hi]
          · have h1 := minCount_le loss t i
            have h2 : count loss t i ≠ m := fun h => hi ((mem_leaders' loss).mpr h)
            split_ifs <;> omega
      have hpc' : playCount loss a (t + 1) ≤ playCount loss a t + 1 := by
        rw [hpc]
        split_ifs <;> omega
      rw [hm', mul_add, mul_one]
      omega

end Count

/-- **Greedy (follow-the-leader) loss bound with $N$ experts.** In the experts setting with
actions $1, \dots, N$, where $N \ge 1$, let every loss $\ell_t(i)$ of an action $i$ in a round $t$
be $0$ or $1$, and let $L_i^t = \sum_{s < t} \ell_s(i)$ be the total loss of action $i$ over the
rounds before $t$. The Greedy algorithm plays action $1$ in the first round and, in each later
round $t$, the least action $i$ of least total loss $L_i^t$. For every horizon $T$, the total loss
$L_{\mathrm{Greedy}}^T = \sum_{t < T} \ell_t(x_t)$ of the actions $x_t$ that Greedy plays satisfies
$L_{\mathrm{Greedy}}^T \le N \cdot L_{\min}^T + (N - 1)$, where $L_{\min}^T = \min_i L_i^T$ is the
least total loss of a single action.

Here Greedy is the online algorithm that puts all of its probability on $x_t$ in round $t$, and
its expected loss over the first $T$ rounds is $L_{\mathrm{Greedy}}^T$.

Source: Theorem 4.2 of A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", in
N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
Cambridge University Press (2007), Chapter 4, 79–102, doi:10.1017/CBO9780511800481.006 (published
version, not read), Section 4.3 (read as posted by A. Blum, with its numbering), which states, in
its warm-up where all losses are $0$ or $1$, this bound for the Greedy algorithm with ties broken
towards the lowest index. -/
theorem expectedLoss_greedy_le (loss : ℕ → Fin N → Set.Icc (0 : ℝ) 1)
    (hloss : ∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1) (T : ℕ) :
    expectedLoss (fun (t : Fin T) i => (decision (ofDeterministic greedy) loss t.val).weights i)
        (fun t i => (loss t.val i : ℝ)) ≤ N * bestLoss loss T + (N - 1) := by
  set a : ℕ → Fin N := fun t => greedy t fun s => loss s.val with ha
  have hftl : IsFTL (fun t i => (loss t i : ℝ)) a := isFTL_greedy loss
  -- the expected loss of Greedy is its number of losses
  have hexp : expectedLoss
      (fun (t : Fin T) i => (decision (ofDeterministic greedy) loss t.val).weights i)
      (fun t i => (loss t.val i : ℝ)) = playCount loss a T := by
    rw [expectedLoss, playCount, Nat.cast_sum,
      ← Fin.sum_univ_eq_sum_range (fun s => (((if (loss s (a s) : ℝ) = 1 then 1 else 0 : ℕ)) : ℝ))]
    refine sum_congr rfl fun t _ => ?_
    simp only [decision, ofDeterministic, StdSimplex.weights_single, Finsupp.single_apply,
      ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [show greedy t.val (fun s => loss s.val) = a t.val from rfl]
    rcases hloss t.val (a t.val) with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  -- the least total loss of a single action is the least number of losses
  have hbest : bestLoss loss T = minCount loss T := by
    obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_inf' univ_nonempty (count loss T)
    have hcum : ∀ i, cumulativeLoss (fun (s : Fin T) i => (loss s.val i : ℝ)) i = count loss T i :=
      fun i => by
        rw [cumulativeLoss, Fin.sum_univ_eq_sum_range (fun s => (loss s i : ℝ)) T]
        exact cumLoss_eq_count loss hloss T i
    rw [bestLoss]
    refine le_antisymm ((inf'_le _ (mem_univ i₀)).trans_eq ?_) (le_inf' _ _ fun i _ => ?_)
    · rw [hcum, minCount, hi₀]
    · rw [hcum]
      exact_mod_cast minCount_le loss T i
  have hinv := playCount_add_card_le loss hloss hftl T
  have hcard : 1 ≤ #(leaders' loss T) := card_pos.mpr (leaders'_nonempty loss T)
  have hnat : playCount loss a T + 1 ≤ N + N * minCount loss T := by omega
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  rw [hexp, hbest]
  have hreal : ((playCount loss a T : ℕ) : ℝ) + 1 ≤ N + N * minCount loss T := by
    exact_mod_cast hnat
  linarith

end Cslib.MachineLearning.OnlineExperts
