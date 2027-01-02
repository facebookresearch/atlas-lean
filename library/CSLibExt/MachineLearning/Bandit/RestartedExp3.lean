/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.Exp3Regret

/-!
# Exp3 restarted in blocks, for rewards that change

In a $k$-armed oblivious adversarial bandit the rewards $x_{t,i} \in [0, 1]$ may change from round
to round. The dynamic regret compares a strategy with the best arm of every round; the bounds here
are small when the total variation $V = \sum_t \max_i |x_{t+1,i} - x_{t,i}|$ of the rewards is
small. For $H \ge 1$, Exp3, restarted every $H$ rounds with a learning rate tuned for $H$ rounds,
has dynamic regret at most $2 H V + (n / H + 1) \cdot 2 \sqrt{H k \log k}$ over $n$ rounds, and a
block length that depends on $n$, $k$ and $V$ gives a bound of order $(k \log k)^{1/3} V^{1/3}
n^{2/3} + \sqrt{n k \log k}$. When the rewards change little, a long block lets Exp3 learn the best
arm of the block; when they change much, short blocks let the strategy forget the past.

## Results

* `restartedExp3_dynamic_regret`: the bound for every block length, and the bound for a chosen block
  length.

## Implementation notes

The restarted strategy is a policy of the oblivious adversarial model (`Policy`): `restartPolicy π
H` plays, in round $t$, the policy `π` on the history of the rounds since the last multiple of $H$,
and `restartedExp3 H` restarts `exp3Hedge` with the learning rate tuned for $H$ rounds. The total
variation of a table is `variation`.

* A policy that, from round $m$ on, plays another policy on the history since round $m$ has, on a
  table of $m + N$ rounds, an action law under which the expected sum of a function of the first $m$
  arms and a function of the last $N$ arms is the sum of the two expectations, under the action laws
  of the two policies on the two parts of the table. This is proved by induction on $N$ from the
  recursive definition of the action law. The restarted policy satisfies it with $m = H$ and itself,
  so its dynamic regret is the sum of its dynamic regrets on the blocks.
* In the first block the restarted policy is `π`. On a block, the gain of the best arm of every
  round over the best fixed arm is at most twice the length of the block times its variation: the
  arm that is best in the first round of the block loses at most $2 V_B$ against the best arm of any
  later round. The regret of Exp3 against the best fixed arm of a block of at most $H$ rounds is at
  most $2 \sqrt{H k \log k}$, by its bound for every learning rate. The variations of the blocks add
  up to at most $V$.
* For the choice of $H$, let $q = (k \log k \cdot V n^2)^{1/3}$. If $q \ge n V$ one block suffices;
  if $q \le V$ and $k \ge 2$, then $n \le q$ and the dynamic regret is at most $n$, and with one arm
  it is $0$; otherwise $H = \lceil q / V \rceil$ makes $2 H V$ and $(n / H) \cdot 2 \sqrt{H k \log
  k}$ both at most a multiple of $q$.

## References

* O. Besbes, Y. Gur and A. Zeevi, *Stochastic Multi-Armed-Bandit Problem with Non-stationary
  Rewards*, Advances in Neural Information Processing Systems 27 (2014) (not read; unverified), for
  Exp3 restarted in blocks and the variation of the mean rewards.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {k : ℕ}

/-! ### The restarted policy -/

section Restart

/-- **A bandit policy restarted every H rounds.** Let $k$ be a number of arms, and let a policy
choose in every round $t = 0, 1, \dots$ a law on the arms from the arms chosen and the rewards
observed in the earlier rounds. For a policy $\pi$ and a block length $H$, the restarted policy
plays in round $t$ the law that $\pi$ gives in round $t \bmod H$ on the history of the rounds $t -
(t \bmod H), \dots, t - 1$, those since the last multiple of $H$. With $t \bmod 0 = t$, the policy
restarted with $H = 0$ is $\pi$.

Source: introduced here. -/
def restartPolicy (π : Policy k) (H : ℕ) : Policy k := fun t h =>
  π (t % H) (fun s => h ⟨t - t % H + s, by have := Nat.mod_le t H; have := s.2; omega⟩)

-- A policy at equal rounds and equal histories.
private theorem policy_congr (π : Policy k) {u v : ℕ} (huv : u = v) {h₁ : Fin u → Fin k × ℝ}
    {h₂ : Fin v → Fin k × ℝ} (hh : ∀ s : Fin u, h₁ s = h₂ (Fin.cast huv s)) : π u h₁ = π v h₂ := by
  subst huv
  congr 1
  funext s
  simpa using hh s

-- After `H` rounds the restarted policy starts again.
private theorem restartPolicy_add (π : Policy k) (H t : ℕ) (h : Fin (H + t) → Fin k × ℝ) :
    restartPolicy π H (H + t) h =
      restartPolicy π H t (fun s => h ⟨H + s, by have := s.2; omega⟩) := by
  unfold restartPolicy
  refine policy_congr π (Nat.add_mod_left H t) fun s => ?_
  congr 1
  ext
  simp only [Fin.val_cast]
  have := Nat.mod_le t H
  have h1 := Nat.add_mod_left H t
  omega

-- In the first `H` rounds the restarted policy is `π`.
private theorem restartPolicy_of_lt (π : Policy k) {H t : ℕ} (ht : t < H)
    (h : Fin t → Fin k × ℝ) : restartPolicy π H t h = π t h := by
  unfold restartPolicy
  refine policy_congr π (Nat.mod_eq_of_lt ht) fun s => ?_
  congr 1
  ext
  simp only [Fin.val_cast]
  have := Nat.mod_eq_of_lt ht
  omega

-- Two policies that agree in the first `n` rounds have the same action law over `n` rounds.
private theorem actionLaw_congr {π σ : Policy k} :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ), (∀ t, t < n → ∀ h, π t h = σ t h) →
      actionLaw π x = actionLaw σ x
  | 0, _, _ => rfl
  | n + 1, x, hπσ => by
      rw [actionLaw_succ, actionLaw_succ,
        actionLaw_congr (Fin.init x) fun t ht h => hπσ t (by omega) h]
      congr 1
      funext a
      rw [hπσ n (by omega)]

-- Appending an arm commutes with the shift of the rounds.
private theorem snoc_natAdd {m N : ℕ} (a : Fin (m + N) → Fin k) (i : Fin k) :
    (fun s : Fin (N + 1) => (Fin.snoc a i : Fin (m + N + 1) → Fin k) (Fin.natAdd m s)) =
      Fin.snoc (fun s : Fin N => a (Fin.natAdd m s)) i := by
  funext s
  refine Fin.lastCases ?_ (fun s => ?_) s
  · have : (Fin.natAdd m (Fin.last N) : Fin (m + N + 1)) = Fin.last (m + N) := by
      ext
      simp
    rw [this, Fin.snoc_last, Fin.snoc_last]
  · have : (Fin.natAdd m s.castSucc : Fin (m + N + 1)) = (Fin.natAdd m s).castSucc := by
      ext
      simp
    rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc]

-- If from round `m` on the policy `ρ` plays `σ` on the history since round `m`, the expectation of
-- `f` of the first `m` arms plus `g` of the later arms splits.
private theorem expect_split (ρ σ : Policy k) (m : ℕ)
    (hρ : ∀ t h, ρ (m + t) h = σ t (fun s => h ⟨m + s, by have := s.2; omega⟩)) :
    ∀ (N : ℕ) (x : Fin (m + N) → Fin k → ℝ) (f : (Fin m → Fin k) → ℝ)
      (g : (Fin N → Fin k) → ℝ),
      (actionLaw ρ x).expect (fun a => f (fun s => a (Fin.castAdd N s)) +
          g (fun s => a (Fin.natAdd m s))) =
        (actionLaw ρ (fun s => x (Fin.castAdd N s))).expect f +
          (actionLaw σ (fun s => x (Fin.natAdd m s))).expect g
  | 0, x, f, g => by
      have hg : ∀ b : Fin 0 → Fin k, g b = g default := fun b => congrArg g (Subsingleton.elim _ _)
      simp only [hg, actionLaw_zero]
      rw [show (fun a : Fin (m + 0) → Fin k => f (fun s => a (Fin.castAdd 0 s)) + g default) =
        (fun a => f (fun s => a (Fin.castAdd 0 s))) + fun _ => g default from rfl,
        PMF.expect_add, PMF.expect_const, show g = fun _ => g default from funext hg,
        PMF.expect_const]
      rfl
  | N + 1, x, f, g => by
      set x' : Fin (N + 1) → Fin k → ℝ := fun s => x (Fin.natAdd m s) with hx'
      set g' : (Fin N → Fin k) → ℝ :=
        fun b => (σ N (history (Fin.init x') b)).expect fun i => g (Fin.snoc b i) with hg'
      rw [expect_actionLaw_succ ρ x]
      have key : ∀ a : Fin (m + N) → Fin k,
          (ρ (m + N) (history (Fin.init x) a)).expect (fun i =>
            f (fun s => (Fin.snoc a i : Fin (m + N + 1) → Fin k) (Fin.castAdd (N + 1) s)) +
              g (fun s => (Fin.snoc a i : Fin (m + N + 1) → Fin k) (Fin.natAdd m s))) =
            f (fun s => a (Fin.castAdd N s)) + g' (fun s => a (Fin.natAdd m s)) := by
        intro a
        have hi : ∀ i,
            f (fun s => (Fin.snoc a i : Fin (m + N + 1) → Fin k) (Fin.castAdd (N + 1) s)) +
              g (fun s => (Fin.snoc a i : Fin (m + N + 1) → Fin k) (Fin.natAdd m s)) =
            f (fun s => a (Fin.castAdd N s)) + g (Fin.snoc (fun s => a (Fin.natAdd m s)) i) := by
          intro i
          congr 2
          · funext s
            have hs : (Fin.castAdd (N + 1) s : Fin (m + N + 1)) = (Fin.castAdd N s).castSucc :=
              Fin.ext rfl
            rw [hs, Fin.snoc_castSucc]
          · exact snoc_natAdd a i
        rw [hρ]
        change (σ N (history (Fin.init x') (fun s => a (Fin.natAdd m s)))).expect _ = _
        calc (σ N _).expect _ = (σ N _).expect (fun i =>
              f (fun s => a (Fin.castAdd N s)) + g (Fin.snoc (fun s => a (Fin.natAdd m s)) i)) :=
              congrArg _ (funext hi)
          _ = f (fun s => a (Fin.castAdd N s)) + (σ N _).expect (fun i =>
              g (Fin.snoc (fun s => a (Fin.natAdd m s)) i)) := by
              rw [show (fun i => f (fun s => a (Fin.castAdd N s)) +
                g (Fin.snoc (fun s => a (Fin.natAdd m s)) i)) =
                (fun _ => f (fun s => a (Fin.castAdd N s))) +
                  fun i => g (Fin.snoc (fun s => a (Fin.natAdd m s)) i) from rfl,
                PMF.expect_add, PMF.expect_const]
          _ = _ := rfl
      refine (congrArg _ (funext key)).trans ((expect_split ρ σ m hρ N (Fin.init x) f g').trans ?_)
      rw [expect_actionLaw_succ σ x']
      rfl


/-- **Exp3 restarted every H rounds.** Let $k$ be a number of arms, and let a policy choose in every
round $t = 0, 1, \dots$ a law on the arms from the arms chosen and the rewards observed in the
earlier rounds. For $k \ge 1$ arms and a block length $H$, the policy restarts Exp3, exponential
weights on importance-weighted estimates of the rewards, at the rounds that are multiples of $H$,
and plays it in each block on the history of the block only, with the learning rate $\sqrt{\log k /
(H k)}$, tuned for $H$ rounds. With $x / 0 = 0$, for $H = 0$ it is Exp3 with learning rate $0$,
never restarted.

Source: Exp3 restarted in blocks of a fixed length, with a learning rate tuned for one block, is the
strategy of O. Besbes, Y. Gur and A. Zeevi, *Stochastic Multi-Armed-Bandit Problem with
Non-stationary Rewards*, Advances in Neural Information Processing Systems 27 (2014) (not read;
unverified). -/
noncomputable def restartedExp3 [NeZero k] (H : ℕ) : Policy k :=
  restartPolicy (exp3Hedge (√(Real.log k / (H * k)))) H

end Restart

/-! ### The total variation of the rewards -/

section Variation

variable [NeZero k]

-- The largest change of a reward from round `t` to round `t + 1`, and `0` in the last round.
private noncomputable def vterm {n : ℕ} (x : Fin n → Fin k → ℝ) (t : Fin n) : ℝ :=
  if h : (t : ℕ) + 1 < n then univ.sup' univ_nonempty (fun i => |x ⟨t + 1, h⟩ i - x t i|) else 0

/-- **Total variation of a table of rewards.** For $n$ rounds, $k \ge 1$ arms and real rewards
$x_{t,i}$, the reward of arm $i$ in round $t$, $$V(x) = \sum_{t=1}^{n-1} \max_i |x_{t+1,i} -
x_{t,i}|,$$ an empty sum being $0$.

Source: the variation of the mean rewards, of this form, is the budget of O. Besbes, Y. Gur and A.
Zeevi, *Stochastic Multi-Armed-Bandit Problem with Non-stationary Rewards*, Advances in Neural
Information Processing Systems 27 (2014) (not read; unverified); here for a table of rewards. -/
noncomputable def variation {n : ℕ} (x : Fin n → Fin k → ℝ) : ℝ :=
  ∑ t : Fin n, if h : (t : ℕ) + 1 < n then
    univ.sup' univ_nonempty (fun i => |x ⟨t + 1, h⟩ i - x t i|) else 0

private theorem vterm_nonneg {n : ℕ} (x : Fin n → Fin k → ℝ) (t : Fin n) : 0 ≤ vterm x t := by
  unfold vterm
  split_ifs with h
  · exact (abs_nonneg _).trans (le_sup' (fun i => |x ⟨t + 1, h⟩ i - x t i|) (mem_univ 0))
  · exact le_rfl

private theorem variation_eq {n : ℕ} (x : Fin n → Fin k → ℝ) :
    variation x = ∑ t, vterm x t := rfl

private theorem variation_nonneg {n : ℕ} (x : Fin n → Fin k → ℝ) : 0 ≤ variation x :=
  sum_nonneg fun t _ => vterm_nonneg x t

-- A reward differs from its value in the first round by at most the total variation.
private theorem abs_sub_first_le {n : ℕ} (x : Fin n → Fin k → ℝ) (h0 : 0 < n) (i : Fin k) :
    ∀ (u : ℕ) (hu : u < n), |x ⟨u, hu⟩ i - x ⟨0, h0⟩ i| ≤
      ∑ t : Fin n, if (t : ℕ) < u then vterm x t else 0
  | 0, _ => by
      simp only [sub_self, abs_zero, Nat.not_lt_zero, ite_false, sum_const_zero, le_refl]
  | u + 1, hu => by
      have ih := abs_sub_first_le x h0 i u (by omega)
      have hstep : |x ⟨u + 1, hu⟩ i - x ⟨u, by omega⟩ i| ≤ vterm x ⟨u, by omega⟩ := by
        unfold vterm
        rw [dite_eq_left hu]
        exact le_sup' (fun j => |x ⟨u + 1, hu⟩ j - x ⟨u, by omega⟩ j|) (mem_univ i)
      have hsum : (∑ t : Fin n, if (t : ℕ) < u + 1 then vterm x t else 0) =
          (∑ t : Fin n, if (t : ℕ) < u then vterm x t else 0) + vterm x ⟨u, by omega⟩ := by
        have hpt : ∀ t : Fin n, (if (t : ℕ) < u + 1 then vterm x t else 0) =
            (if (t : ℕ) < u then vterm x t else 0) +
              if t = ⟨u, by omega⟩ then vterm x t else 0 := by
          intro t
          by_cases h1 : (t : ℕ) < u
          · have : t ≠ ⟨u, by omega⟩ := fun h => by rw [h] at h1; exact lt_irrefl u h1
            rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right this, add_zero]
          · by_cases h2 : (t : ℕ) = u
            · have : t = ⟨u, by omega⟩ := Fin.ext h2
              rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left this, zero_add, this]
            · have : t ≠ ⟨u, by omega⟩ := fun h => h2 (by rw [h])
              rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right this, add_zero]
        rw [sum_congr rfl fun t _ => hpt t, sum_add_distrib, sum_ite_eq' univ,
          ite_eq_left (mem_univ _)]
      rw [hsum]
      calc |x ⟨u + 1, hu⟩ i - x ⟨0, h0⟩ i|
          ≤ |x ⟨u + 1, hu⟩ i - x ⟨u, by omega⟩ i| + |x ⟨u, by omega⟩ i - x ⟨0, h0⟩ i| :=
            abs_sub_le _ _ _
        _ ≤ _ := by linarith

private theorem abs_sub_first_le_variation {n : ℕ} (x : Fin n → Fin k → ℝ) (h0 : 0 < n)
    (t : Fin n) (i : Fin k) : |x t i - x ⟨0, h0⟩ i| ≤ variation x := by
  refine (abs_sub_first_le x h0 i t t.2).trans ?_
  rw [variation_eq]
  exact sum_le_sum fun s _ => by
    split_ifs
    · exact le_rfl
    · exact vterm_nonneg x s

-- Following the best arm of every round gains at most `2 n V` over the best fixed arm.
private theorem sum_sup_sub_le {n : ℕ} (x : Fin n → Fin k → ℝ) :
    ∑ t, univ.sup' univ_nonempty (fun i => x t i) -
      univ.sup' univ_nonempty (fun i => ∑ t, x t i) ≤ 2 * n * variation x := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · simp
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_sup' univ_nonempty (fun i => x ⟨0, h0⟩ i)
  have hV := variation_nonneg x
  have ht : ∀ t, univ.sup' univ_nonempty (fun i => x t i) ≤ x t i₀ + 2 * variation x := by
    intro t
    refine sup'_le _ _ fun i _ => ?_
    have h1 := abs_le.mp (abs_sub_first_le_variation x h0 t i)
    have h2 := abs_le.mp (abs_sub_first_le_variation x h0 t i₀)
    have h3 : x ⟨0, h0⟩ i ≤ x ⟨0, h0⟩ i₀ := by
      rw [← hi₀]
      exact le_sup' (fun i => x ⟨0, h0⟩ i) (mem_univ i)
    linarith [h1.2, h2.1]
  have hsum := sum_le_sum fun t (_ : t ∈ univ) => ht t
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hbest : ∑ t, x t i₀ ≤ univ.sup' univ_nonempty (fun i => ∑ t, x t i) :=
    le_sup' (fun i => ∑ t, x t i) (mem_univ i₀)
  nlinarith

-- The variations of the two parts of a table are at most its variation.
private theorem variation_split {H N : ℕ} (x : Fin (H + N) → Fin k → ℝ) :
    variation (fun s => x (Fin.castAdd N s)) + variation (fun s => x (Fin.natAdd H s)) ≤
      variation x := by
  rw [variation_eq, variation_eq, variation_eq, Fin.sum_univ_add]
  refine add_le_add (sum_le_sum fun s _ => ?_) (sum_le_sum fun s _ => ?_)
  · unfold vterm
    by_cases h : (s : ℕ) + 1 < H
    · rw [dite_eq_left h, dite_eq_left (by simp; omega)]
      rfl
    · rw [dite_eq_right h]
      exact vterm_nonneg x _
  · unfold vterm
    by_cases h : (s : ℕ) + 1 < N
    · rw [dite_eq_left h, dite_eq_left (by simp; omega)]
      apply le_of_eq
      congr 1
    · rw [dite_eq_right h]
      exact vterm_nonneg x _

end Variation

/-! ### Blocks of rounds -/

section Blocks

variable [NeZero k]

-- The dynamic regret of a policy on a table: the rewards of the best arm of every round, minus the
-- expected rewards collected.
private noncomputable def dyn (ρ : Policy k) {n : ℕ} (x : Fin n → Fin k → ℝ) : ℝ :=
  ∑ t, univ.sup' univ_nonempty (fun i => x t i) - (actionLaw ρ x).expect fun a => ∑ t, x t (a t)

-- With one arm the dynamic regret is `0`.
private theorem dyn_eq_zero (hk : 1 = k) (ρ : Policy k) {n : ℕ} (x : Fin n → Fin k → ℝ) :
    dyn ρ x = 0 := by
  subst hk
  have h : (fun a : Fin n → Fin 1 => ∑ t, x t (a t)) = fun _ => ∑ t, x t 0 := by
    funext a
    exact sum_congr rfl fun t _ => by rw [Subsingleton.elim (a t) 0]
  unfold dyn
  rw [h, PMF.expect_const]
  simp

-- The dynamic regret of a restarted policy splits at the end of the first block.
private theorem dyn_split (π : Policy k) {H N : ℕ} (x : Fin (H + N) → Fin k → ℝ) :
    dyn (restartPolicy π H) x = dyn (restartPolicy π H) (fun s => x (Fin.castAdd N s)) +
      dyn (restartPolicy π H) (fun s => x (Fin.natAdd H s)) := by
  have hsplit := expect_split (restartPolicy π H) (restartPolicy π H) H (restartPolicy_add π H) N x
    (fun b => ∑ s, x (Fin.castAdd N s) (b s)) (fun b => ∑ s, x (Fin.natAdd H s) (b s))
  have hfun : (fun a : Fin (H + N) → Fin k => ∑ t, x t (a t)) = fun a =>
      (∑ s, x (Fin.castAdd N s) (a (Fin.castAdd N s))) +
        ∑ s, x (Fin.natAdd H s) (a (Fin.natAdd H s)) := by
    funext a
    exact Fin.sum_univ_add _
  unfold dyn
  rw [hfun, hsplit, Fin.sum_univ_add]
  ring

-- In the first block the restarted policy is `π`, so its dynamic regret is the gain of following
-- the best arm of every round over the best fixed arm, plus the regret of `π`.
private theorem dyn_of_le (π : Policy k) {H n : ℕ} (hn : n ≤ H) (x : Fin n → Fin k → ℝ) :
    dyn (restartPolicy π H) x = (∑ t, univ.sup' univ_nonempty (fun i => x t i) -
      univ.sup' univ_nonempty (fun i => ∑ t, x t i)) + regret π x := by
  unfold dyn regret
  rw [actionLaw_congr x fun t ht h => restartPolicy_of_lt π (by omega) h]
  ring

-- Exp3 tuned for `H` rounds has regret at most `2 √(H k log k)` on every block of at most `H`
-- rounds.
private theorem regret_block (hk : 2 ≤ k) {H L : ℕ} (hH : 1 ≤ H) (hL : L ≤ H)
    (y : Fin L → Fin k → ℝ) (hy : ∀ t i, y t i ∈ Set.Icc (0 : ℝ) 1) :
    regret (exp3Hedge (√(Real.log k / (H * k)))) y ≤ 2 * √(H * k * Real.log k) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hL' : (L : ℝ) ≤ H := by exact_mod_cast hL
  have hlog : 0 < Real.log k := Real.log_pos (by linarith)
  have hN : (0 : ℝ) < H * k := by positivity
  set s := √(H * k * Real.log k) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s ^ 2 = H * k * Real.log k := Real.sq_sqrt (by positivity)
  have hη : √(Real.log k / (H * k)) = s / (H * k) := by
    rw [show Real.log k / (H * k) = (s / (H * k)) ^ 2 by rw [div_pow, hss]; field_simp]
    exact Real.sqrt_sq (by positivity)
  have hη0 : 0 < s / (H * k) := div_pos hs0 hN
  have hM : ∑ t, ∑ j, (1 - y t j) ^ 2 ≤ (H : ℝ) * k := by
    calc ∑ t, ∑ j, (1 - y t j) ^ 2 ≤ ∑ _t : Fin L, ∑ _j : Fin k, (1 : ℝ) :=
          sum_le_sum fun t _ => sum_le_sum fun j _ => by nlinarith [(hy t j).1, (hy t j).2]
      _ = L * k := by simp
      _ ≤ H * k := by gcongr
  obtain ⟨h1, -⟩ := regret_exp3Hedge_le_of_pos (hη ▸ hη0) y hy
  rw [hη] at h1 ⊢
  have hLη : Real.log k / (s / (H * k)) = s := by
    rw [div_div_eq_mul_div, div_eq_iff hs0.ne']
    nlinarith [hss]
  have hηN : s / (H * k) * (H * k) = s := div_mul_cancel₀ _ hN.ne'
  nlinarith [mul_le_mul_of_nonneg_left hM hη0.le]

-- The bound on one block.
private theorem dyn_le_of_le (hk : 2 ≤ k) {H n : ℕ} (hH : 1 ≤ H) (hn : n ≤ H)
    (x : Fin n → Fin k → ℝ) (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    dyn (restartedExp3 H) x ≤ 2 * H * variation x + 2 * √(H * k * Real.log k) := by
  unfold restartedExp3
  rw [dyn_of_le _ hn]
  have h1 := sum_sup_sub_le x
  have h2 := regret_block hk hH hn x hx
  have hV := variation_nonneg x
  have hnH : (n : ℝ) ≤ H := by exact_mod_cast hn
  nlinarith

-- Item 1, by induction on the horizon.
private theorem dyn_le (hk : 2 ≤ k) {H : ℕ} (hH : 1 ≤ H) :
    ∀ (n : ℕ) (x : Fin n → Fin k → ℝ), (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) →
      dyn (restartedExp3 H) x ≤
        2 * H * variation x + (n / H + 1) * (2 * √(H * k * Real.log k)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    have hR : 0 ≤ 2 * √(H * k * Real.log k) := by positivity
    have hH' : (0 : ℝ) < H := by exact_mod_cast hH
    by_cases hn : n ≤ H
    · have h := dyn_le_of_le hk hH hn x hx
      have : (0 : ℝ) ≤ n / H := by positivity
      nlinarith
    · obtain ⟨N, rfl⟩ : ∃ N, n = H + N := ⟨n - H, by omega⟩
      have h1 := dyn_le_of_le hk hH le_rfl (fun s => x (Fin.castAdd N s)) fun t i => hx _ i
      have h2 := ih N (by omega) (fun s => x (Fin.natAdd H s)) fun t i => hx _ i
      have hv := variation_split x
      unfold restartedExp3 at h1 h2 ⊢
      rw [dyn_split]
      have he : ((H + N : ℕ) : ℝ) / H = 1 + N / H := by
        push_cast
        field_simp
      rw [he]
      nlinarith

end Blocks

/-! ### The choice of the block length -/

section Choice

variable [NeZero k]

-- With rewards in `[0, 1]`, the dynamic regret is at most the number of rounds.
private theorem dyn_le_horizon (ρ : Policy k) {n : ℕ} (x : Fin n → Fin k → ℝ)
    (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) : dyn ρ x ≤ n := by
  have h1 : ∑ t, univ.sup' univ_nonempty (fun i => x t i) ≤ n := by
    calc ∑ t, univ.sup' univ_nonempty (fun i => x t i) ≤ ∑ _t : Fin n, (1 : ℝ) :=
          sum_le_sum fun t _ => sup'_le _ _ fun i _ => (hx t i).2
      _ = n := by simp
  have h2 : 0 ≤ (actionLaw ρ x).expect fun a => ∑ t, x t (a t) :=
    PMF.expect_nonneg fun a => sum_nonneg fun t _ => (hx t (a t)).1
  unfold dyn
  linarith

-- Item 2: a block length depending only on `n`, `k` and `V`.
private theorem exists_block (hk : 2 ≤ k) (n : ℕ) {V : ℝ} (hV : 0 ≤ V) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ x : Fin n → Fin k → ℝ, (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) →
      variation x ≤ V →
        dyn (restartedExp3 H) x ≤
          7 * (k * Real.log k * V * n ^ 2) ^ (1 / 3 : ℝ) + 4 * √(n * k * Real.log k) := by
  set L := Real.log k with hLdef
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 1 / 2 ≤ L := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (k : ℝ)) (by linarith)
    have : (k : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hkL : 1 ≤ k * L := by nlinarith
  set q := (k * L * V * n ^ 2) ^ (1 / 3 : ℝ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by positivity) _
  have hq3 : q ^ 3 = k * L * V * n ^ 2 := by
    rw [hq, one_div, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]
  have hc0 : 0 ≤ √(n * k * L) := Real.sqrt_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, le_rfl, fun x _ _ => ?_⟩
    have h0 : dyn (restartedExp3 1) x = 0 := by simp [dyn, PMF.expect_const]
    rw [h0]
    positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases h1 : n * V ≤ q
  · refine ⟨n, hn, fun x hx hxV => ?_⟩
    have h := dyn_le hk hn n x hx
    rw [div_self (by positivity : (n : ℝ) ≠ 0)] at h
    nlinarith [variation_nonneg x]
  have hVpos : 0 < V := by
    by_contra hV0
    have : V = 0 := le_antisymm (not_lt.mp hV0) hV
    rw [this, mul_zero] at h1
    exact h1 hq0
  by_cases h2 : q ≤ V
  · refine ⟨1, le_rfl, fun x hx _ => ?_⟩
    have hd := dyn_le_horizon (restartedExp3 1) x hx
    have h3 : q ^ 3 ≤ V ^ 3 := pow_le_pow_left₀ hq0 h2 3
    have h4 : k * L * n ^ 2 ≤ V ^ 2 := by
      rw [hq3] at h3
      have : V * (k * L * n ^ 2) ≤ V * V ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left this hVpos
    have h5 : (n : ℝ) ≤ V := by nlinarith
    have h6 : (n : ℝ) ^ 3 ≤ q ^ 3 := by
      have hm : 1 * (n : ℝ) ≤ k * L * V := mul_le_mul hkL h5 (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_right hm (sq_nonneg (n : ℝ))
      rw [hq3]
      nlinarith
    have h7 : (n : ℝ) ≤ q := le_of_pow_le_pow_left₀ (by norm_num) hq0 h6
    linarith
  have h1' : q < n * V := lt_of_not_ge h1
  have h2' : V < q := lt_of_not_ge h2
  set H := ⌈q / V⌉₊ with hHdef
  have hqV1 : 1 < q / V := (one_lt_div hVpos).2 h2'
  have hH1 : q / V ≤ H := Nat.le_ceil _
  have hH2 : (H : ℝ) < q / V + 1 := Nat.ceil_lt_add_one (by positivity)
  have hHpos : 1 ≤ H := by
    have : (1 : ℝ) < H := lt_of_lt_of_le hqV1 hH1
    exact_mod_cast this.le
  refine ⟨H, hHpos, fun x hx hxV => ?_⟩
  have h := dyn_le hk hHpos n x hx
  have hh0 : (0 : ℝ) < H := by exact_mod_cast hHpos
  set c := √(k * L) with hc
  have hc0' : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = k * L := Real.sq_sqrt (by positivity)
  have hsq : √((H : ℝ) * k * L) = √(H : ℝ) * c := by
    rw [mul_assoc, Real.sqrt_mul hh0.le]
  have hcn : √((n : ℝ) * k * L) = √(n : ℝ) * c := by
    rw [mul_assoc, Real.sqrt_mul (by positivity)]
  set r := √(H : ℝ) with hr
  have hr2 : r ^ 2 = H := Real.sq_sqrt hh0.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hh0
  -- the rounds of the later blocks
  have hT1 : (n : ℝ) / H * (r * c) ≤ q := by
    have he : (n : ℝ) / H * (r * c) = n * c / r := by
      rw [← hr2]
      field_simp
    rw [he, div_le_iff₀ hr0]
    have hqr : (n * c) ^ 2 ≤ (q * r) ^ 2 := by
      rw [mul_pow, mul_pow, hc2, hr2]
      have hqq : q ^ 2 * (q / V) = k * L * n ^ 2 := by
        rw [show q ^ 2 * (q / V) = q ^ 3 / V by ring, hq3]
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left hH1 (sq_nonneg q)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hqr
  -- one more block
  have hT2 : r ≤ 3 / 2 * √(n : ℝ) := by
    have hHn : (H : ℝ) ≤ 2 * n := by
      have : q / V < n := by rw [div_lt_iff₀ hVpos]; linarith
      linarith
    have hsn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
    have : r ^ 2 ≤ (3 / 2 * √(n : ℝ)) ^ 2 := by rw [hr2, mul_pow, hsn]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this
  -- the variation within the blocks
  have hT0 : (H : ℝ) * variation x ≤ 2 * q := by
    have hHV : (H : ℝ) * V ≤ 2 * q := by
      have : (H : ℝ) ≤ 2 * (q / V) := by linarith
      calc (H : ℝ) * V ≤ 2 * (q / V) * V := by gcongr
        _ = 2 * q := by field_simp
    nlinarith [variation_nonneg x]
  rw [hsq] at h
  rw [hcn]
  have h3 : r * c ≤ 3 / 2 * √(n : ℝ) * c := mul_le_mul_of_nonneg_right hT2 hc0'
  have h4 : 0 ≤ √(n : ℝ) * c := by positivity
  nlinarith

end Choice

/-! ### The theorem -/

/-- **For $k \ge 1$ arms, rewards in $[0, 1]$ fixed in advance and $H \ge 1$, Exp3 restarted every
$H$ rounds has dynamic regret at most $2 H V(x) + (n / H + 1) \cdot 2 \sqrt{H k \log k}$ over $n$
rounds, and at most $7 (k \log k \cdot V n^2)^{1/3} + 4 \sqrt{n k \log k}$ on the tables with $V(x)
\le V$ for a block length chosen from $n$, $k$ and $V$.** Let $k \ge 1$ be a number of arms and $n$
a number of rounds, and let a table of rewards $x_{t,i} \in [0, 1]$, the reward of arm $i$ in round
$t$, be fixed in advance. A strategy chooses in each round an arm at random, from the arms it chose
and the rewards it observed in the earlier rounds; it observes only the reward of the arm it
chooses. Its dynamic regret compares it with the best arm of every round: $$\sum_{t=1}^{n} \max_i
x_{t,i} - E\Bigl[\sum_{t=1}^{n} x_{t,A_t}\Bigr],$$ where $A_t$ is the arm chosen in round $t$. The
total variation of the rewards is $$V(x) = \sum_{t=1}^{n-1} \max_i |x_{t+1,i} - x_{t,i}|.$$ For a
block length $H \ge 1$, the strategy restarts Exp3 at the rounds $1, H + 1, 2H + 1, \dots$: in each
block of $H$ consecutive rounds (the last one may be shorter) it plays Exp3 with the learning rate
$\sqrt{\log k / (H k)}$, which is tuned for $H$ rounds, on the history of the block only. Then:

1. for every $H \ge 1$ and every table, the dynamic regret is at most
   $2 H V(x) + (n / H + 1) \cdot 2 \sqrt{H k \log k}$;
2. for every $n$ and every $V \ge 0$ there is a block length $H \ge 1$, which depends only on $n$,
   $k$ and $V$, such that on every table with $V(x) \le V$ the dynamic regret is at most $7 (k \log
   k \cdot V n^2)^{1/3} + 4 \sqrt{n k \log k}$.

The strategy of item 1 does not depend on $n$: for a given $H$ it runs for every number of rounds.
In item 2 the block length depends on $n$, $k$ and $V$, so the strategy must know a bound on the
variation of the rewards.

Source: the strategy, Exp3 restarted in blocks of a fixed length, and a dynamic regret of order $(k
\log k \cdot V)^{1/3} n^{2/3}$ for a block length tuned to $n$, $k$ and a bound $V$ on the variation
of the mean rewards are from O. Besbes, Y. Gur and A. Zeevi, *Stochastic Multi-Armed-Bandit Problem
with Non-stationary Rewards*, Advances in Neural Information Processing Systems 27 (2014) (not read;
unverified), there for rewards drawn at random with means of bounded variation. Derived here: the
bound of item 1 for every block length on every table fixed in advance, and the constants of item 2
with the term $\sqrt{n k \log k}$, with their proofs. -/
theorem restartedExp3_dynamic_regret [NeZero k] :
    (∀ H : ℕ, 1 ≤ H → ∀ {n : ℕ} (x : Fin n → Fin k → ℝ),
      (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) →
      ∑ t, univ.sup' univ_nonempty (fun i => x t i) -
          (actionLaw (restartedExp3 H) x).expect (fun a => ∑ t, x t (a t)) ≤
        2 * H * variation x + (n / H + 1) * (2 * √(H * k * Real.log k))) ∧
    ∀ (n : ℕ) (V : ℝ), 0 ≤ V → ∃ H : ℕ, 1 ≤ H ∧ ∀ x : Fin n → Fin k → ℝ,
      (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) → variation x ≤ V →
      ∑ t, univ.sup' univ_nonempty (fun i => x t i) -
          (actionLaw (restartedExp3 H) x).expect (fun a => ∑ t, x t (a t)) ≤
        7 * (k * Real.log k * V * n ^ 2) ^ (1 / 3 : ℝ) + 4 * √(n * k * Real.log k) := by
  rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne k)).eq_or_lt with hk | hk
  · -- with one arm the dynamic regret is `0`
    refine ⟨fun H _ {n} x _ => ?_, fun n V hV => ⟨1, le_rfl, fun x _ _ => ?_⟩⟩
    · refine (dyn_eq_zero hk (restartedExp3 H) x).le.trans ?_
      have := variation_nonneg x
      positivity
    · refine (dyn_eq_zero hk (restartedExp3 1) x).le.trans ?_
      have := Real.log_natCast_nonneg k
      positivity
  · exact ⟨fun _ hH {n} x hx => dyn_le hk hH n x hx, fun n _ hV => exists_block hk n hV⟩

end Cslib.MachineLearning.Bandit.Adversarial
