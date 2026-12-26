/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineExperts

/-!
# A loss sequence against a deterministic experts algorithm

In the experts setting with `N` actions, every deterministic online algorithm `D` has, for every
horizon `T`, a sequence of losses in `{0, 1}` on which `D` loses `1` in every round while the best
single action loses `⌊T / N⌋` in total, so the external regret of `D` is `T - ⌊T / N⌋`.

## Main results

* `exists_loss_expectedLoss_eq_and_bestLoss_eq`: the loss sequence, with the total loss of `D`,
  the least total loss of a single action and the external regret of `D`.

The other declarations are private.

## Implementation notes

The adversary gives loss `1` to the action `x_t` that `D` plays in round `t`, which the losses of
the earlier rounds determine. It also gives loss `1` to every action whose number of earlier
losses plus the number of remaining rounds, the current one included, is `m = ⌊T / N⌋`, and loss
`0` to the others. For each action `i` the quantity `q_t(i)`, its number of losses before round
`t` plus `T - t`, starts at `T ≥ m`, falls by at most `1` per round and stays at `m` once it gets
there, so every action loses at least `m` in total. If no action ends with exactly `m`, no action
ever reaches `m` before `T`, the losses of each round are those of `D`'s action alone, and the `N`
actions share `T` losses with more than `m` each, which is impossible.

The losses of round `t` are defined from those of the rounds before it by recursion on `t`,
through the sequences of the losses of the first `t` rounds.

## References

* A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan,
  T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
  University Press (2007), Chapter 4, 79–102, doi:10.1017/CBO9780511800481.006 (published version,
  not read); read as posted by A. Blum, with its numbering: Section 4.3, Theorem 4.3.
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineExperts

open Convexity MathlibExt.GameTheory.Regret Finset

variable {X : Type*} [Fintype X]

open scoped Classical in
-- The adversary's losses in round `t` of horizon `T`, given the losses `h` of the earlier rounds:
-- `1` for the action `choose t h` and for every action whose number of earlier losses plus `T - t`
-- is `⌊T / N⌋`, and `0` for the others.
private noncomputable def roundLoss (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X)
    (T t : ℕ) (h : Fin t → X → Set.Icc (0 : ℝ) 1) (i : X) : Set.Icc (0 : ℝ) 1 :=
  if i = choose t h ∨
      (∑ s : Fin t, if (h s i : ℝ) = 1 then 1 else 0) + (T - t) = T / Fintype.card X then
    ⟨1, by norm_num⟩
  else ⟨0, by norm_num⟩

-- The adversary's losses of the rounds before `t`, and `0` from round `t` on.
private noncomputable def lossUpTo (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X)
    (T : ℕ) : ℕ → ℕ → X → Set.Icc (0 : ℝ) 1
  | 0 => fun _ _ => ⟨0, by norm_num⟩
  | t + 1 => Function.update (lossUpTo choose T t) t
      (roundLoss choose T t fun s => lossUpTo choose T t s)

-- The adversary's losses.
private noncomputable def advLoss (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X)
    (T t : ℕ) : X → Set.Icc (0 : ℝ) 1 :=
  lossUpTo choose T (t + 1) t

private theorem lossUpTo_eq (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X) (T : ℕ) :
    ∀ t s, s < t → lossUpTo choose T t s = advLoss choose T s
  | 0, s, h => absurd h (Nat.not_lt_zero s)
  | t + 1, s, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
    · rw [lossUpTo, Function.update_of_ne (Nat.ne_of_lt h'), lossUpTo_eq choose T t s h']
    · rfl

-- The losses of round `t` are those the adversary gives after the losses of the earlier rounds.
private theorem advLoss_eq (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X) (T t : ℕ) :
    advLoss choose T t = roundLoss choose T t (fun s => advLoss choose T s) := by
  rw [advLoss, lossUpTo, Function.update_self]
  congr 1
  funext s
  exact lossUpTo_eq choose T t s s.isLt

-- The number of losses of the action `i` before round `t`.
private noncomputable def lossCount (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X)
    (T t : ℕ) (i : X) : ℕ :=
  ∑ s ∈ range t, if (advLoss choose T s i : ℝ) = 1 then 1 else 0

private theorem lossCount_succ (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X)
    (T t : ℕ) (i : X) : lossCount choose T (t + 1) i =
      lossCount choose T t i + if (advLoss choose T t i : ℝ) = 1 then 1 else 0 := by
  simp only [lossCount, sum_range_succ]

-- The adversary's loss of `i` in round `t` is `1` exactly when `i` is the action that the
-- algorithm plays or `i` is forced, and `0` otherwise.
private theorem advLoss_eq_one_iff (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X)
    (T t : ℕ) (i : X) : (advLoss choose T t i : ℝ) = 1 ↔
      i = choose t (fun s => advLoss choose T s) ∨
        lossCount choose T t i + (T - t) = T / Fintype.card X := by
  have hc : (∑ s : Fin t, if (advLoss choose T s i : ℝ) = 1 then 1 else 0) =
      lossCount choose T t i :=
    Fin.sum_univ_eq_sum_range (fun s => if (advLoss choose T s i : ℝ) = 1 then 1 else 0) t
  rw [advLoss_eq, roundLoss]
  split_ifs with h
  · simp only [true_iff]
    rw [← hc]
    exact h
  · simp only [zero_ne_one, false_iff]
    rw [← hc]
    exact h

private theorem advLoss_eq_zero_or_one (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X)
    (T t : ℕ) (i : X) : (advLoss choose T t i : ℝ) = 0 ∨ (advLoss choose T t i : ℝ) = 1 := by
  rw [advLoss_eq, roundLoss]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

-- A forced action stays forced: its number of losses plus the remaining rounds stays at `⌊T / N⌋`.
private theorem forced_succ (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X)
    {T t : ℕ} (ht : t < T) {i : X}
    (h : lossCount choose T t i + (T - t) = T / Fintype.card X) :
    lossCount choose T (t + 1) i + (T - (t + 1)) = T / Fintype.card X := by
  have h1 : (advLoss choose T t i : ℝ) = 1 := (advLoss_eq_one_iff choose T t i).mpr (Or.inr h)
  simp only [lossCount_succ, h1, ↓reduceIte]
  omega

-- Every action's number of losses plus the remaining rounds stays at least `⌊T / N⌋`.
private theorem le_lossCount_add (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X)
    (T : ℕ) (i : X) : ∀ t, t ≤ T → T / Fintype.card X ≤ lossCount choose T t i + (T - t)
  | 0, _ => by
    simp only [lossCount, range_zero, sum_empty, zero_add, Nat.sub_zero]
    exact Nat.div_le_self T _
  | t + 1, ht => by
    have ih := le_lossCount_add choose T i t (Nat.le_of_succ_le ht)
    by_cases h : lossCount choose T t i + (T - t) = T / Fintype.card X
    · exact (forced_succ choose (Nat.lt_of_succ_le ht) h).ge
    · rw [lossCount_succ]
      split_ifs <;> omega

-- A forced action ends with exactly `⌊T / N⌋` losses: here `k = T - t` rounds remain.
private theorem lossCount_eq_of_forced (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X)
    {T : ℕ} {i : X} : ∀ k t, t + k = T →
      lossCount choose T t i + (T - t) = T / Fintype.card X →
        lossCount choose T T i = T / Fintype.card X
  | 0, t, hk, h => by
    have ht : t = T := by omega
    rw [ht, Nat.sub_self, add_zero] at h
    exact h
  | k + 1, t, hk, h =>
    lossCount_eq_of_forced choose k (t + 1) (by omega) (forced_succ choose (by omega) h)

-- Some action ends with exactly `⌊T / N⌋` losses.
private theorem exists_lossCount_eq [Nonempty X]
    (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X) (T : ℕ) :
    ∃ i, lossCount choose T T i = T / Fintype.card X := by
  classical
  by_contra hne
  push Not at hne
  set m := T / Fintype.card X with hm
  -- no action is ever forced, so the losses of each round are those of the played action alone
  have hnf : ∀ t < T, ∀ i, lossCount choose T t i + (T - t) ≠ m := fun t ht i h =>
    hne i (lossCount_eq_of_forced choose (T - t) t (by omega) h)
  have hround : ∀ t < T, ∀ i, (advLoss choose T t i : ℝ) = 1 ↔
      i = choose t (fun s => advLoss choose T s) := fun t ht i => by
    rw [advLoss_eq_one_iff]
    exact or_iff_left (hnf t ht i)
  have hrow : ∀ s ∈ range T, ∑ i, (if (advLoss choose T s i : ℝ) = 1 then 1 else 0) = 1 := by
    intro s hs
    rw [sum_congr rfl fun i _ => if_congr (hround s (mem_range.mp hs) i) rfl rfl, sum_ite_eq']
    simp
  have hsum : ∑ i, lossCount choose T T i = T := by
    simp only [lossCount]
    rw [sum_comm, sum_congr rfl hrow]
    simp
  have hgt : ∀ i, m + 1 ≤ lossCount choose T T i := fun i => by
    have h1 := le_lossCount_add choose T i T le_rfl
    have h2 := hne i
    simp only [Nat.sub_self, add_zero] at h1
    omega
  have hle : Fintype.card X * (m + 1) ≤ T := by
    calc Fintype.card X * (m + 1) = ∑ _i : X, (m + 1) := by simp
      _ ≤ ∑ i, lossCount choose T T i := sum_le_sum fun i _ => hgt i
      _ = T := hsum
  have hlt : T < Fintype.card X * (m + 1) := Nat.lt_mul_div_succ T Fintype.card_pos
  omega

-- The total loss of an action over the horizon is its number of losses.
private theorem cumulativeLoss_eq (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X)
    (T : ℕ) (i : X) :
    cumulativeLoss (fun (s : Fin T) a => (advLoss choose T s.val a : ℝ)) i =
      lossCount choose T T i := by
  rw [cumulativeLoss, lossCount, Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun s => (advLoss choose T s i : ℝ)) T]
  refine sum_congr rfl fun s _ => ?_
  rcases advLoss_eq_zero_or_one choose T s i with h | h <;> simp [h]

/-- **Deterministic experts algorithms suffer loss $T$ while the best expert has
$\lfloor T/N \rfloor$.** In the experts setting with a finite set $X$ of $N \ge 1$ actions, let $D$
be a deterministic online algorithm, which plays in each round $t$ an action $x_t \in X$ determined
by the loss vectors $\ell_0, \dots, \ell_{t-1} \in [0, 1]^X$ of the earlier rounds. For every
horizon $T$ there is a sequence of loss vectors $\ell_0, \ell_1, \ldots \in \{0, 1\}^X$ on which the
total loss $\sum_{t < T} \ell_t(x_t)$ of $D$ is $T$, the least total loss
$\min_{i \in X} \sum_{t < T} \ell_t(i)$ of a single action is $\lfloor T/N \rfloor$, and the
external regret of $D$, the difference of these two losses, is $T - \lfloor T/N \rfloor$.

Here $D$ is the online algorithm that puts all of its probability on $x_t$ in round $t$, so that
its total loss is its expected loss.

Source: Theorem 4.3 of A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", in
N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
Cambridge University Press (2007), Chapter 4, 79–102, doi:10.1017/CBO9780511800481.006 (published
version, not read), Section 4.3 (read as posted by A. Blum, with its numbering), which states, in
its warm-up where all losses are $0$ or $1$, the total losses $T$ of $D$ and $\lfloor T/N \rfloor$
of the best action on a loss sequence; the external regret is derived here. -/
theorem exists_loss_expectedLoss_eq_and_bestLoss_eq [Nonempty X]
    (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X) (T : ℕ) :
    ∃ loss : ℕ → X → Set.Icc (0 : ℝ) 1, (∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1) ∧
      expectedLoss (fun (t : Fin T) i => (decision (ofDeterministic choose) loss t.val).weights i)
        (fun t i => (loss t.val i : ℝ)) = T ∧
      bestLoss loss T = (T / Fintype.card X : ℕ) ∧
      externalRegret (fun (t : Fin T) i => (decision (ofDeterministic choose) loss t.val).weights i)
        (fun t i => (loss t.val i : ℝ)) = T - (T / Fintype.card X : ℕ) := by
  classical
  set loss := advLoss choose T with hloss
  -- the algorithm loses `1` in every round
  have hplay : ∀ t : ℕ, (loss t (choose t fun s => loss s) : ℝ) = 1 := fun t =>
    (advLoss_eq_one_iff choose T t _).mpr (Or.inl rfl)
  have hexp : expectedLoss
      (fun (t : Fin T) i => (decision (ofDeterministic choose) loss t.val).weights i)
      (fun t i => (loss t.val i : ℝ)) = T := by
    rw [expectedLoss]
    calc ∑ t : Fin T, ∑ i, (decision (ofDeterministic choose) loss t.val).weights i *
          (loss t.val i : ℝ)
        = ∑ _t : Fin T, (1 : ℝ) := sum_congr rfl fun t _ => by
          simp only [decision, ofDeterministic, StdSimplex.weights_single, Finsupp.single_apply,
            ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
          exact hplay t.val
      _ = T := by simp
  -- the best single action loses `⌊T / N⌋`
  have hbest : bestLoss loss T = (T / Fintype.card X : ℕ) := by
    obtain ⟨i₀, hi₀⟩ := exists_lossCount_eq choose T
    rw [bestLoss]
    refine le_antisymm ?_ ?_
    · refine (inf'_le _ (mem_univ i₀)).trans_eq ?_
      rw [cumulativeLoss_eq, hi₀]
    · refine le_inf' _ _ fun i _ => ?_
      rw [cumulativeLoss_eq]
      have h1 := le_lossCount_add choose T i T le_rfl
      simp only [Nat.sub_self, add_zero] at h1
      exact_mod_cast h1
  refine ⟨loss, advLoss_eq_zero_or_one choose T, hexp, hbest, ?_⟩
  rw [externalRegret, hexp]
  rw [← hbest]
  rfl

end Cslib.MachineLearning.OnlineExperts
