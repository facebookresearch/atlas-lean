/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Choosing a model by the best lower bound on its reward

An agent has `J` candidate models of its environment. With each model it can run a learning
algorithm, which is guaranteed to do well only if the model is right; a wrong model may give any
rewards. One stage of the method selects a model as follows. In the exploration phase the learner
of each model runs for `τ ≥ 1` steps; `m j` is a number attached to model `j` (in the method, its
mean reward in this phase) and `b j` a width. In the exploitation phase of `N` steps the models
are played one after the other in an order, starting with the first: a run of model `j` is
tested after each of its steps once it has at least `τ` steps, and the model is dropped as soon
as the mean reward of the run falls below its lower bound `m j - 2 b j`; the next model in the
order then starts, and after the last one the first starts again.

One model `⋆` keeps a guarantee with respect to a reference reward `ρ ≥ 0`: `|m ⋆ - ρ| ≤ b ⋆`, and
every run of `⋆` has a mean reward of at least `ρ - b ⋆` over its first `s` steps for `τ ≤ s ≤ N`.
The rewards are nonnegative, `τ ≥ 1`, and every model before `⋆` in the order has a lower bound at
least that of `⋆`, as when the models are ordered by decreasing lower bound. Nothing else is
assumed on the other models. Under these conditions:

* the model `⋆` is never dropped, so every model played has a lower bound at least that of `⋆`,
  and the exploitation phase loses at most `3 b ⋆ N + J τ ρ` with respect to `ρ`;
* with the exploration, the stage of `J τ + N` steps loses at most `3 b ⋆ N + 2 J τ ρ`; if
  moreover `ρ ≤ 1` and `b ⋆ ≤ C / √τ`, at most `3 C N / √τ + 2 J τ`, and with
  `τ = ⌈(N / J)^{2/3}⌉` and `N ≥ 1`, at most `(3 C + 2) J^{1/3} N^{2/3} + 2 J`.

In the source the learner is UCRL2, the widths are its regret bounds, computed with a guess of the
diameter, the stages double in length, and the regret with high probability is of order `T^{2/3}`
after `T` steps; there the exploration has a total length of the stage length to the power `2/3`,
which gives a factor `√J`. The choice of `τ` above gives `J^{1/3}`.

## Statements

* `best_lower_bound_exploitation_loss`: one exploitation phase.
* `best_lower_bound_selection_loss`: the whole stage, and the choice of `τ`.

## References

* [O.-A. Maillard, R. Munos and D. Ryabko, *Selecting the State-Representation in Reinforcement
  Learning*, Advances in Neural Information Processing Systems 24, 2011][maillard2011selecting]
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.BestLowerBoundSelection

/-- **The exploitation phase of model selection by the best lower bound, as a process.** Let $J \ge
1$ models be numbered $0, \dots, J - 1$ in an order, with real lower bounds $L_j$, let $x_{j, s}$ be
real rewards of step $s = 0, 1, \dots$ of a run of model $j$, and let $\tau$ be a natural number.
The state after $n$ steps is a pair $(k, s)$: model $k \bmod J$ is played and its current run has
$s$ steps. The process starts at $(0, 0)$, and from $(k, s)$ it moves to $(k + 1, 0)$ if $s + 1 \ge
\tau$ and $\sum_{t \le s} x_{k \bmod J, t} < (s + 1) L_{k \bmod J}$, and to $(k, s + 1)$ otherwise.

Source: the exploitation phase of the method of [O.-A. Maillard, R. Munos and D. Ryabko, *Selecting
the State-Representation in Reinforcement Learning*, Advances in Neural Information Processing
Systems 24, 2011][maillard2011selecting], Section 3;
adapted: the rewards of the runs are given numbers. -/
noncomputable def selectionState {J : ℕ} [NeZero J] (L : Fin J → ℝ) (x : Fin J → ℕ → ℝ)
    (τ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let q := selectionState L x τ n
    if τ ≤ q.2 + 1 ∧
        ∑ t ∈ range (q.2 + 1), x (Fin.ofNat J q.1) t < (q.2 + 1) * L (Fin.ofNat J q.1) then
      (q.1 + 1, 0)
    else (q.1, q.2 + 1)

variable {J : ℕ} [NeZero J]

-- One step of the process.
private theorem selectionState_succ (L : Fin J → ℝ) (x : Fin J → ℕ → ℝ) (τ n : ℕ) :
    selectionState L x τ (n + 1) =
      if τ ≤ (selectionState L x τ n).2 + 1 ∧
          ∑ t ∈ range ((selectionState L x τ n).2 + 1),
              x (Fin.ofNat J (selectionState L x τ n).1) t <
            ((selectionState L x τ n).2 + 1) * L (Fin.ofNat J (selectionState L x τ n).1) then
        ((selectionState L x τ n).1 + 1, 0)
      else ((selectionState L x τ n).1, (selectionState L x τ n).2 + 1) := rfl

-- A position before or at that of `star` designates a model before or at `star`.
private theorem ofNat_le {k : ℕ} {star : Fin J} (hk : k ≤ star) : Fin.ofNat J k ≤ star := by
  have hlt : k < J := lt_of_le_of_lt hk star.isLt
  rw [Fin.le_def, Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
  exact hk

-- The position of `star` designates `star`.
private theorem ofNat_val (star : Fin J) : Fin.ofNat J (star : ℕ) = star :=
  Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt star.isLt])

/-- **With nonnegative rewards, $\tau \ge 1$ and a reference reward $\rho \ge 0$, playing $J \ge 1$
models in turn and dropping a model when, after at least $\tau$ steps of its run, the mean reward of
the run falls below its lower bound loses at most $3 b_\star N + J \tau \rho$ with respect to $\rho$
in $N$ steps, if a model $\star$ of width $b_\star$ keeps its guarantee and no model before it has a
smaller lower bound.** Let $J \ge 1$ models be numbered $0, \dots, J - 1$ in an order, model $j$
with numbers $m_j$ and $b_j$ and lower bound $L_j = m_j - 2 b_j$, and let $x_{j,s} \ge 0$ be the
reward of step $s = 0, 1, \dots$ of a run of model $j$. The models are played in turn from model
$0$, and model $k \bmod J$ is played at position $k$: after the $s$-th step of a run of model $j$,
if $s \ge \tau$ and $\sum_{t < s} x_{j,t} < s L_j$, the run stops and the next model starts. Let
$\tau \ge 1$, $N$ a number of steps, $\rho \ge 0$, and $\star$ a model such that every model
numbered at most $\star$ has a lower bound at least $L_\star$, $|m_\star - \rho| \le b_\star$, and
$\sum_{t < s} x_{\star,t} \ge s(\rho - b_\star)$ for $\tau \le s \le N$. Then:

1. at each of the first $N$ steps the position is at most the number of $\star$, so the model played
   has a lower bound at least $L_\star$;
2. writing $r_n$ for the reward of step $n$,
   $\sum_{n < N} (\rho - r_n) \le 3 b_\star N + J \tau \rho$.

Source: [O.-A. Maillard, R. Munos and D. Ryabko, *Selecting the State-Representation in
Reinforcement Learning*, Advances in Neural Information Processing Systems 24,
2011][maillard2011selecting], who select a model by the largest lower confidence bound on its
reward and test it while it is played, for learners of Markov decision processes (Sections 3
and 5). Derived here: the deterministic form for arbitrary learners, with explicit
constants. -/
theorem best_lower_bound_exploitation_loss {J : ℕ} [NeZero J] (m b : Fin J → ℝ)
    (x : Fin J → ℕ → ℝ) (hx : ∀ j t, 0 ≤ x j t) {τ N : ℕ} (hτ : 1 ≤ τ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (star : Fin J) (hstar : ∀ j ≤ star, m star - 2 * b star ≤ m j - 2 * b j)
    (hm : |m star - ρ| ≤ b star)
    (hgood : ∀ s : ℕ, τ ≤ s → s ≤ N → s * (ρ - b star) ≤ ∑ t ∈ range s, x star t) :
    let q := selectionState (fun j ↦ m j - 2 * b j) x τ
    (∀ n < N, (q n).1 ≤ star ∧
      m star - 2 * b star ≤ m (Fin.ofNat J (q n).1) - 2 * b (Fin.ofNat J (q n).1)) ∧
    ∑ n ∈ range N, (ρ - x (Fin.ofNat J (q n).1) (q n).2) ≤ 3 * b star * N + J * τ * ρ := by
  intro q
  set L : Fin J → ℝ := fun j ↦ m j - 2 * b j with hL
  have hb0 : 0 ≤ b star := le_trans (abs_nonneg _) hm
  have hm' := abs_le.1 hm
  -- The lower bound of `star` is between `ρ - 3 b⋆` and `ρ - b⋆`.
  have hLs1 : L star ≤ ρ - b star := by simp only [hL]; linarith
  have hLs2 : ρ - 3 * b star ≤ L star := by simp only [hL]; linarith
  have hLj : ∀ k : ℕ, k ≤ star → ρ - 3 * b star ≤ L (Fin.ofNat J k) := fun k hk ↦
    hLs2.trans (hstar _ (ofNat_le hk))
  set A : ℕ → ℕ → ℝ := fun k s ↦ ∑ t ∈ range s, x (Fin.ofNat J k) t with hA
  have hA0 : ∀ k s, 0 ≤ A k s := fun k s ↦ Finset.sum_nonneg fun t _ ↦ hx _ t
  set loss : ℕ → ℝ := fun n ↦ ∑ i ∈ range n, (ρ - x (Fin.ofNat J (q i).1) (q i).2) with hloss
  -- The invariant of the process up to time `N`.
  have hinv : ∀ n ≤ N, (q n).1 ≤ star ∧ (q n).2 ≤ n ∧
      (τ ≤ (q n).2 → (q n).2 * L (Fin.ofNat J (q n).1) ≤ A (q n).1 (q n).2) ∧
      loss n - ((q n).2 * ρ - A (q n).1 (q n).2) ≤
        3 * b star * (n - (q n).2) + (q n).1 * τ * ρ := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [q, selectionState, hloss, hA]
    | succ n ih =>
      intro hn
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (by omega)
      set k := (q n).1 with hk
      set s := (q n).2 with hs
      have hτ' : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
      have hloss_succ : loss (n + 1) = loss n + (ρ - x (Fin.ofNat J k) s) := by
        simp only [hloss, Finset.sum_range_succ]
        rfl
      have hA_succ : A k (s + 1) = A k s + x (Fin.ofNat J k) s := by
        simp only [hA, Finset.sum_range_succ]
      have hq : q (n + 1) = if τ ≤ s + 1 ∧ A k (s + 1) < (s + 1) * L (Fin.ofNat J k) then
          (k + 1, 0) else (k, s + 1) := by
        simp only [q, selectionState_succ, hA, hL]
        rfl
      by_cases hf : τ ≤ s + 1 ∧ A k (s + 1) < (s + 1) * L (Fin.ofNat J k)
      · have hq' : q (n + 1) = (k + 1, 0) := by
          rw [hq]; exact ite_eq_left_iff.2 fun h ↦ absurd hf h
        rw [hq']
        -- The model dropped is not `star`.
        have hkne : k ≠ star := by
          intro hks
          have h1 := hgood (s + 1) hf.1 (by omega)
          rw [hks, ofNat_val] at hf
          have : ((s + 1 : ℕ) : ℝ) * L star ≤ ((s + 1 : ℕ) : ℝ) * (ρ - b star) :=
            mul_le_mul_of_nonneg_left hLs1 (by positivity)
          push_cast at h1 this
          simp only [hA] at hf
          rw [ofNat_val] at hf
          linarith [hf.2]
        refine ⟨by simp only; omega, by simp, by simp [hA], ?_⟩
        simp only [CharP.cast_eq_zero, zero_mul, hA, Finset.range_zero, Finset.sum_empty,
          sub_zero]
        rw [hloss_succ]
        -- The loss of the run that ends.
        have hrun : (s : ℝ) * ρ - A k s + (ρ - x (Fin.ofNat J k) s) ≤
            3 * b star * (s + 1) + τ * ρ := by
          have hxs := hx (Fin.ofNat J k) s
          by_cases hts : τ ≤ s
          · have h3 := ih3 hts
            have h4 := hLj k ih1
            have : (s : ℝ) * (ρ - 3 * b star) ≤ s * L (Fin.ofNat J k) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
            nlinarith
          · have hs1 : ((s : ℕ) : ℝ) + 1 ≤ τ := by exact_mod_cast (by omega : s + 1 ≤ τ)
            have := hA0 k s
            nlinarith
        push_cast
        nlinarith
      · have hq' : q (n + 1) = (k, s + 1) := by
          rw [hq]; exact ite_eq_right_iff.2 fun h ↦ absurd h hf
        rw [hq']
        refine ⟨ih1, by simp only; omega, fun hts ↦ ?_, ?_⟩
        · simp only at hts ⊢
          push_cast
          exact not_lt.1 fun h ↦ hf ⟨hts, h⟩
        · simp only
          rw [hloss_succ, hA_succ]
          push_cast
          linarith
  refine ⟨fun n hn ↦ ⟨(hinv n hn.le).1, hstar _ (ofNat_le (hinv n hn.le).1)⟩, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hinv N le_rfl
  -- The loss of the current run.
  have hcur : ((q N).2 : ℝ) * ρ - A (q N).1 (q N).2 ≤ 3 * b star * (q N).2 + τ * ρ := by
    by_cases hts : τ ≤ (q N).2
    · have := mul_le_mul_of_nonneg_left (hLj _ h1) (Nat.cast_nonneg ((q N).2 : ℕ))
      nlinarith [h3 hts, mul_nonneg hρ (Nat.cast_nonneg τ : (0 : ℝ) ≤ τ)]
    · have hs1 : ((q N).2 : ℝ) ≤ τ := by exact_mod_cast (by omega : (q N).2 ≤ τ)
      nlinarith [hA0 (q N).1 (q N).2]
  have hkJ : ((q N).1 : ℝ) + 1 ≤ J := by
    exact_mod_cast (by have := star.isLt; omega : (q N).1 + 1 ≤ J)
  have : loss N ≤ 3 * b star * N + ((q N).1 + 1) * τ * ρ := by nlinarith
  have hτρ : 0 ≤ (τ : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg τ) hρ
  calc ∑ n ∈ range N, (ρ - x (Fin.ofNat J (q n).1) (q n).2) = loss N := rfl
    _ ≤ 3 * b star * N + ((q N).1 + 1) * τ * ρ := this
    _ ≤ 3 * b star * N + J * τ * ρ := by nlinarith

/-- **With nonnegative rewards, $\tau \ge 1$ and a reference reward $\rho \ge 0$, if a model $\star$
of width $b_\star$ keeps its guarantee and no model before it has a smaller lower bound, a stage of
$J \ge 1$ models with $\tau$ exploration steps each and $N$ exploitation steps loses at most $3
b_\star N + 2 J \tau \rho$ with respect to $\rho$; this is at most of order $J^{1/3} N^{2/3} + J$
for a suitable $\tau$ when $\rho \le 1$ and $b_\star$ is at most of order $1/\sqrt{\tau}$.** Let $J
\ge 1$ models be numbered $0, \dots, J - 1$ in an order, model $j$ with numbers $m_j$ and $b_j$ and
lower bound $L_j = m_j - 2 b_j$. A stage starts with an exploration phase in which each model $j$ is
run for $\tau \ge 1$ steps with rewards $y_{j,t} \ge 0$, $t < \tau$. Then comes an exploitation
phase of $N$ steps: the models are played in turn from model $0$, model $k \bmod J$ at position $k$,
with reward $x_{j,s} \ge 0$ at step $s = 0, 1, \dots$ of a run of model $j$; after the $s$-th step
of a run of model $j$, if $s \ge \tau$ and $\sum_{t < s} x_{j,t} < s L_j$, the run stops and the
next model starts. Let $\rho \ge 0$ and $\star$ a model such that every model numbered at most
$\star$ has a lower bound at least $L_\star$, $|m_\star - \rho| \le b_\star$, and $\sum_{t < s}
x_{\star,t} \ge s(\rho - b_\star)$ for $\tau \le s \le N$. Let $\mathcal{L}$ be the loss of the
stage with respect to $\rho$: the sum of $\rho - y_{j,t}$ over the exploration and of $\rho$ minus
the reward over the $N$ steps of the exploitation phase. Then:

1. $\mathcal{L} \le 3 b_\star N + 2 J \tau \rho$;
2. if $\rho \le 1$ and $b_\star \le C / \sqrt{\tau}$, then
   $\mathcal{L} \le 3 C N / \sqrt{\tau} + 2 J \tau$;
3. if moreover $N \ge 1$ and $\tau = \lceil (N / J)^{2/3} \rceil$, then
   $\mathcal{L} \le (3 C + 2) J^{1/3} N^{2/3} + 2 J$.

Source: [O.-A. Maillard, R. Munos and D. Ryabko, *Selecting the State-Representation in
Reinforcement Learning*, Advances in Neural Information Processing Systems 24,
2011][maillard2011selecting], who select a model by the largest lower confidence bound on its
reward and test it while it is played, for learners of Markov decision processes (Sections 3
and 5). Derived here: the deterministic form for arbitrary learners, with explicit
constants, and the exploration length. -/
theorem best_lower_bound_selection_loss {J : ℕ} [NeZero J] (y : Fin J → ℕ → ℝ)
    (m b : Fin J → ℝ) (x : Fin J → ℕ → ℝ) (hy : ∀ j t, 0 ≤ y j t) (hx : ∀ j t, 0 ≤ x j t)
    {τ N : ℕ} (hτ : 1 ≤ τ) {ρ : ℝ} (hρ : 0 ≤ ρ) (star : Fin J)
    (hstar : ∀ j ≤ star, m star - 2 * b star ≤ m j - 2 * b j)
    (hm : |m star - ρ| ≤ b star)
    (hgood : ∀ s : ℕ, τ ≤ s → s ≤ N → s * (ρ - b star) ≤ ∑ t ∈ range s, x star t) :
    let q := selectionState (fun j ↦ m j - 2 * b j) x τ
    let loss := (∑ j, ∑ t ∈ range τ, (ρ - y j t)) +
      ∑ n ∈ range N, (ρ - x (Fin.ofNat J (q n).1) (q n).2)
    loss ≤ 3 * b star * N + 2 * J * τ * ρ ∧
    ∀ C : ℝ, ρ ≤ 1 → b star ≤ C / Real.sqrt τ →
      loss ≤ 3 * C * N / Real.sqrt τ + 2 * J * τ ∧
      (1 ≤ N → τ = ⌈((N : ℝ) / J) ^ ((2 : ℝ) / 3)⌉₊ →
        loss ≤ (3 * C + 2) * (J : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) + 2 * J) := by
  intro q loss
  have hexploit := (best_lower_bound_exploitation_loss m b x hx hτ hρ star hstar hm hgood).2
  have hb0 : 0 ≤ b star := le_trans (abs_nonneg _) hm
  -- The exploration loses at most `J τ ρ`.
  have hexplore : ∑ j, ∑ t ∈ range τ, (ρ - y j t) ≤ J * τ * ρ := by
    calc ∑ j, ∑ t ∈ range τ, (ρ - y j t) ≤ ∑ _j : Fin J, ∑ _t ∈ range τ, ρ :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t _ ↦ by linarith [hy j t]
      _ = J * τ * ρ := by simp [Finset.sum_const, Finset.card_range]; ring
  have hloss : loss ≤ 3 * b star * N + 2 * J * τ * ρ := by
    simp only [loss]; linarith
  refine ⟨hloss, fun C hρ1 hC ↦ ?_⟩
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ0
  have hC0 : 0 ≤ C := by
    have : 0 ≤ C / Real.sqrt τ := hb0.trans hC
    exact (div_nonneg_iff.1 this).elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_le.2 hsq)
  have hloss2 : loss ≤ 3 * C * N / Real.sqrt τ + 2 * J * τ := by
    have h1 : 3 * b star * N ≤ 3 * C * N / Real.sqrt τ := by
      have e : 3 * C * N / Real.sqrt τ = 3 * N * (C / Real.sqrt τ) := by ring
      rw [e]
      have : (0 : ℝ) ≤ 3 * N := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hC this]
    have h2 : 2 * J * τ * ρ ≤ 2 * J * τ := by
      have : (0 : ℝ) ≤ 2 * J * τ := by positivity
      nlinarith
    linarith
  refine ⟨hloss2, fun hN hτdef ↦ ?_⟩
  -- With `a = J^{1/3}` and `ν = N^{1/3}`, the choice of `τ` is `⌈ν² / a²⌉`.
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set a := (J : ℝ) ^ ((1 : ℝ) / 3) with ha
  set ν := (N : ℝ) ^ ((1 : ℝ) / 3) with hν
  have ha0 : 0 < a := Real.rpow_pos_of_pos hJ0 _
  have hν0 : 0 < ν := Real.rpow_pos_of_pos hN0 _
  have hcube : ∀ z : ℝ, 0 ≤ z → (z ^ ((1 : ℝ) / 3)) ^ 3 = z := fun z hz ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
  have hsq3 : ∀ z : ℝ, 0 ≤ z → z ^ ((2 : ℝ) / 3) = (z ^ ((1 : ℝ) / 3)) ^ 2 := fun z hz ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
  have hJa : (J : ℝ) = a ^ 3 := (hcube _ hJ0.le).symm
  have hNν : (N : ℝ) = ν ^ 3 := (hcube _ hN0.le).symm
  have hN23 : (N : ℝ) ^ ((2 : ℝ) / 3) = ν ^ 2 := hsq3 _ hN0.le
  have hratio : ((N : ℝ) / J) ^ ((2 : ℝ) / 3) = ν ^ 2 / a ^ 2 := by
    rw [Real.div_rpow hN0.le hJ0.le, hN23, hsq3 _ hJ0.le]
  have hτ1 : ν ^ 2 / a ^ 2 ≤ τ := by
    rw [← hratio, hτdef]; exact Nat.le_ceil _
  have hτ2 : (τ : ℝ) < ν ^ 2 / a ^ 2 + 1 := by
    rw [← hratio, hτdef]; exact Nat.ceil_lt_add_one (by positivity)
  have hsqτ : ν / a ≤ Real.sqrt τ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow]; exact hτ1
  have h1 : 3 * C * N / Real.sqrt τ ≤ 3 * C * ν ^ 2 * a := by
    have hpos : 0 < ν / a := div_pos hν0 ha0
    calc 3 * C * N / Real.sqrt τ ≤ 3 * C * N / (ν / a) :=
          div_le_div_of_nonneg_left (by positivity) hpos hsqτ
      _ = 3 * C * ν ^ 2 * a := by rw [hNν]; field_simp
  have h2 : 2 * (J : ℝ) * τ ≤ 2 * a * ν ^ 2 + 2 * J := by
    have : 2 * (J : ℝ) * τ ≤ 2 * J * (ν ^ 2 / a ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left hτ2.le (by positivity)
    have e : 2 * (J : ℝ) * (ν ^ 2 / a ^ 2 + 1) = 2 * a * ν ^ 2 + 2 * J := by
      rw [hJa]; field_simp
    linarith
  rw [hN23]
  nlinarith

end Cslib.MachineLearning.BestLowerBoundSelection
