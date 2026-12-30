/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.SortingNetworks.Bitonic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-!
# Exploring a combination lock

In a chain where one wrong action sends you back to the start, how long does exploring with random
actions take to reach the end? And how few steps does a learner need if it remembers which action
failed? Within $t \ge H$ steps random exploration has opened a lock of length $H$ with probability
at most $q^H(1 + (t - H)(1 - q))$; $H(H + 3)/2$ steps are enough for a learner that remembers, and
no deterministic learner opens every lock in fewer steps.

**Setting.** A lock of length $H$ has the states $0, \dots, H$, the start $0$ and the goal $H$. At a
state $i < H$ one secret action $c(i) \in \{\mathrm{false}, \mathrm{true}\}$ advances to $i + 1$ and
the other action resets to $0$; the goal is kept once reached. While the lock is closed, random
exploration advances at every step with probability $q$, independently of the past; for uniformly
random actions $q = 1/2$, whatever the secret. A deterministic learner chooses each action from all
past states and actions and the current state; the lock is chosen after the learner. Division by $2$
in $H(H + 3)/2$ is natural-number division.

* `lockStep`, `lockState`: the step of a lock and the state after $k$ actions.
* `openMass`: a weighted sum over the action sequences of length $t$; for $0 \le q \le 1$ it stands
  for the probability that random exploration has opened the lock within $t$ steps when each step
  before the goal advances with probability $q$, independently of the past.
* `random_exploration`: for $0 \le q \le 1$ this probability is $0$ for $t < H$ and at most $q^H(1 +
  (t - H)(1 - q))$ for $t \ge H$, and uniformly random actions open a lock with any secret with the
  probability for $q = 1/2$.
* `Learner`, `run`, `memoryLearner`: deterministic learners, their runs, and the learner that
  remembers which action failed.
* `memory_steps`: the learner that remembers opens the lock with secret $c$ after exactly $H +
  \sum_{i < H,\, c(i) = \mathrm{true}} (i + 1) \le H(H + 3)/2$ steps, with equality when every
  secret action is $\mathrm{true}$.
* `exists_lock_not_opened`: against every deterministic learner some lock of length $H$ is not
  opened within fewer than $H(H + 3)/2$ steps.
* `isLeast_worst_steps`: $H(H + 3)/2$ is the least number of steps after which a deterministic
  learner has opened every lock of length $H$.

**Reading.** For a lock of length $20$ and uniformly random actions, random exploration has opened
the lock within $100\,000$ steps with probability less than $0.0477$, while the learner that
remembers opens every lock of length $20$ within $230$ steps (see the tests). The learner that
remembers needs at most $H(H + 3)/2$ steps on every lock of length $H$, and no deterministic learner
needs fewer on every lock.

## References

* S. D. Whitehead, *Complexity and cooperation in Q-learning*, Proceedings of the Eighth
  International Workshop on Machine Learning (ML 1991), 1991.
* S. B. Thrun, *Efficient exploration in reinforcement learning*, Technical Report CMU-CS-92-102,
  Carnegie Mellon University, 1992.
* S. Koenig and R. G. Simmons, *The effect of representation and knowledge on goal-directed
  exploration with reinforcement-learning algorithms*, Machine Learning 22 (1996).
-/

@[expose] public section

open Finset
open Cslib.Algorithms.Lean.SortingNetworks.Bitonic (extendFalse)

namespace Cslib.Algorithms.Lean.MDP.CombinationLock

/-- **One step of a combination lock.** For a length $H$, a secret $c : \mathbb{N} \to
\{\mathrm{false}, \mathrm{true}\}$, a state $s \in \mathbb{N}$ and an action $a$: if $s \ge H$ the
state stays $s$; otherwise the action $c(s)$ advances to $s + 1$ and the other action resets to $0$.
Only the values $c(0), \dots, c(H - 1)$ matter.

Source: in substance, the chains in which a wrong action leads back to the start of S. D. Whitehead,
*Complexity and cooperation in Q-learning*, Proceedings of the Eighth International Workshop on
Machine Learning (ML 1991), 1991 and S. Koenig and R. G. Simmons, *The effect of representation and
knowledge on goal-directed exploration with reinforcement-learning algorithms*, Machine Learning 22
(1996); written here with one secret action per state. -/
def lockStep (H : ℕ) (c : ℕ → Bool) (s : ℕ) (a : Bool) : ℕ :=
  if H ≤ s then s else if a = c s then s + 1 else 0

/-- **State of a lock after $k$ actions.** For a length $H$, a secret $c$ and actions $a(0), a(1),
\dots$, the state after the first $k$ actions, starting from $0$ and applying the step of the lock
to each action in turn: at a state $s < H$ the action $c(s)$ advances to $s + 1$ and the other one
resets to $0$, and a state $s \ge H$ stays.

Source: introduced here as notation. -/
def lockState (H : ℕ) (c : ℕ → Bool) (a : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => lockStep H c (lockState H c a k) (a k)

/-- **Weighted sum for opening a lock within $t$ steps.** For a length $H$, a number $t$ of steps
and a real $q$, the sum, over the sequences $\omega \in \{\mathrm{false}, \mathrm{true}\}^t$, of
$\prod_k q^{[\omega_k]}(1 - q)^{1 - [\omega_k]}$ times $1$ if the lock whose secret action is always
$\mathrm{true}$ is at its goal $H$ after the actions $\omega$, and $0$ otherwise. For $0 \le q \le
1$ it stands for the probability that random exploration has opened a lock of length $H$ within $t$
steps when each step before the goal advances with probability $q$, independently of the past. The
goal is kept once reached, so the lock is at its goal after $t$ steps exactly when it has been
opened within $t$ steps.

Source: introduced here as notation. -/
noncomputable def openMass (H t : ℕ) (q : ℝ) : ℝ :=
  ∑ ω : Fin t → Bool, (∏ k, if ω k then q else 1 - q) *
    if lockState H (fun _ ↦ true) (extendFalse ω) t = H then 1 else 0

/-! ### The states of the lock -/

-- A step goes up by at most one.
private theorem lockStep_le (H : ℕ) (c : ℕ → Bool) (s : ℕ) (a : Bool) :
    lockStep H c s a ≤ s + 1 := by
  unfold lockStep
  split_ifs <;> omega

-- Below the goal a step advances on the secret action and resets otherwise.
private theorem lockStep_of_lt {H : ℕ} {c : ℕ → Bool} {s : ℕ} (a : Bool) (hs : s < H) :
    lockStep H c s a = if a = c s then s + 1 else 0 := by
  simp [lockStep, not_le.mpr hs]

-- The state after `k` steps is at most `k`.
private theorem lockState_le_self (H : ℕ) (c a : ℕ → Bool) : ∀ k, lockState H c a k ≤ k
  | 0 => le_rfl
  | k + 1 => (lockStep_le H c _ _).trans (by have := lockState_le_self H c a k; omega)

-- The state never exceeds the goal.
private theorem lockState_le (H : ℕ) (c a : ℕ → Bool) : ∀ k, lockState H c a k ≤ H
  | 0 => Nat.zero_le _
  | k + 1 => by
    have ih := lockState_le H c a k
    change lockStep H c _ _ ≤ H
    unfold lockStep
    split_ifs <;> omega

-- If the lock with the secret "always true" is open at time `k`, the `H` actions before the
-- first opening are `true` and the action before them, if there is one, is `false`.
private theorem exists_window {H : ℕ} {a : ℕ → Bool} {k : ℕ}
    (hk : lockState H (fun _ ↦ true) a k = H) :
    ∃ j, j + H ≤ k ∧ (∀ i < H, a (j + i) = true) ∧ (0 < j → a (j - 1) = false) := by
  classical
  have hex : ∃ k, lockState H (fun _ ↦ true) a k = H := ⟨k, hk⟩
  have hk₀ : lockState H (fun _ ↦ true) a (Nat.find hex) = H := Nat.find_spec hex
  have hle : Nat.find hex ≤ k := Nat.find_min' hex hk
  have hlt : ∀ m < Nat.find hex, lockState H (fun _ ↦ true) a m < H := fun m hm ↦
    lt_of_le_of_ne (lockState_le H _ a m) (Nat.find_min hex hm)
  set k₀ := Nat.find hex
  have key : ∀ i ≤ H, i ≤ k₀ ∧ lockState H (fun _ ↦ true) a (k₀ - i) = H - i ∧
      ∀ l < i, a (k₀ - 1 - l) = true := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨Nat.zero_le _, by simpa using hk₀, fun l hl ↦ absurd hl (Nat.not_lt_zero _)⟩
    | succ i ih =>
      intro hi
      obtain ⟨hik, hs, ha⟩ := ih (by omega)
      have hpos : 0 < k₀ - i := by
        by_contra h0
        have h0' : k₀ - i = 0 := by omega
        rw [h0'] at hs
        simp only [lockState] at hs
        omega
      have hm : k₀ - i - 1 + 1 = k₀ - i := by omega
      have hlt' := hlt (k₀ - i - 1) (by omega)
      have hstep : lockState H (fun _ ↦ true) a (k₀ - i - 1 + 1) =
          lockStep H (fun _ ↦ true) (lockState H (fun _ ↦ true) a (k₀ - i - 1))
            (a (k₀ - i - 1)) := rfl
      rw [hm, hs, lockStep_of_lt _ hlt'] at hstep
      split_ifs at hstep with ham
      · refine ⟨by omega, ?_, fun l hl ↦ ?_⟩
        · rw [show k₀ - (i + 1) = k₀ - i - 1 by omega]
          omega
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
          · exact ha l hl
          · rw [show k₀ - 1 - l = k₀ - l - 1 by omega]
            exact ham
      · omega
  obtain ⟨hHk, hs0, ha⟩ := key H le_rfl
  refine ⟨k₀ - H, by omega, fun i hi ↦ ?_, fun hj ↦ ?_⟩
  · have := ha (H - 1 - i) (by omega)
    rwa [show k₀ - 1 - (H - 1 - i) = k₀ - H + i by omega] at this
  · have hm : k₀ - H - 1 + 1 = k₀ - H := by omega
    have hlt' := hlt (k₀ - H - 1) (by omega)
    have hstep : lockState H (fun _ ↦ true) a (k₀ - H - 1 + 1) =
        lockStep H (fun _ ↦ true) (lockState H (fun _ ↦ true) a (k₀ - H - 1))
          (a (k₀ - H - 1)) := rfl
    rw [hm, hs0, Nat.sub_self, lockStep_of_lt _ hlt'] at hstep
    by_contra hne
    have htrue : a (k₀ - H - 1) = true := by simpa using hne
    simp only [htrue, ↓reduceIte] at hstep
    omega

/-! ### Random exploration -/

-- Sums of products over the action sequences.
private theorem sum_prod_eq {t : ℕ} (F : Fin t → Bool → ℝ) :
    ∑ ω : Fin t → Bool, ∏ k, F k (ω k) = ∏ k, (F k true + F k false) := by
  rw [← Fintype.prod_sum]
  simp

-- The indicator that the `H` actions from `j` on are `true` and the action before them, if there is
-- one, is `false`, as a product.
private noncomputable def windowFactor (H j : ℕ) (k : ℕ) (b : Bool) : ℝ :=
  if j ≤ k ∧ k < j + H then (if b then 1 else 0)
  else if k + 1 = j then (if b then 0 else 1) else 1

-- The mass of the event that the `H` actions from `j` on are `true` and the action before them, if
-- there is one, is `false`.
private theorem sum_mass_window {H t j : ℕ} (q : ℝ) (hj : j + H ≤ t) :
    ∑ ω : Fin t → Bool, (∏ k, if ω k then q else 1 - q) * ∏ k : Fin t, windowFactor H j k (ω k) =
      q ^ H * (if 0 < j then 1 - q else 1) := by
  simp_rw [← prod_mul_distrib]
  have hs := sum_prod_eq (t := t) (fun k b ↦ (if b then q else 1 - q) * windowFactor H j k b)
  simp only at hs
  rw [hs]
  have h : ∀ k : Fin t, ((if True then q else 1 - q) * windowFactor H j k true +
      (if false = true then q else 1 - q) * windowFactor H j k false) =
      if j ≤ (k : ℕ) ∧ (k : ℕ) < j + H then q else if (k : ℕ) + 1 = j then 1 - q else 1 := by
    intro k
    unfold windowFactor
    by_cases h1 : j ≤ (k : ℕ) ∧ (k : ℕ) < j + H
    · simp [h1]
    · by_cases h2 : (k : ℕ) + 1 = j <;> simp [h1, h2]
  simp_rw [h]
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ if j ≤ k ∧ k < j + H then q
    else if k + 1 = j then 1 - q else 1) t, prod_ite, prod_const, prod_ite, prod_const,
    prod_const_one, mul_one]
  have h1 : #{k ∈ range t | j ≤ k ∧ k < j + H} = H := by
    rw [show (range t).filter (fun k ↦ j ≤ k ∧ k < j + H) = Ico j (j + H) by
      ext k; simp only [mem_filter, mem_range, mem_Ico]; omega]
    simp
  rw [h1]
  congr 1
  split_ifs with hj0
  · rw [show ((range t).filter (fun k ↦ ¬(j ≤ k ∧ k < j + H))).filter (fun k ↦ k + 1 = j) =
        {j - 1} by ext k; simp only [mem_filter, mem_range, mem_singleton]; omega]
    simp
  · rw [show ((range t).filter (fun k ↦ ¬(j ≤ k ∧ k < j + H))).filter (fun k ↦ k + 1 = j) =
        ∅ by ext k; simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false]; omega]
    simp

-- The indicators that the actions of a sequence match the secret `c` at the states of the lock.
private def toAdvances (H : ℕ) (c : ℕ → Bool) {t : ℕ} (ω : Fin t → Bool) : Fin t → Bool :=
  fun k ↦ (ω k == c (lockState H c (extendFalse ω) k))

-- The lock with the secret "always true" driven by these indicators goes through the same states.
private theorem lockState_toAdvances (H : ℕ) (c : ℕ → Bool) {t : ℕ} (ω : Fin t → Bool) :
    ∀ k ≤ t, lockState H (fun _ ↦ true) (extendFalse (toAdvances H c ω)) k =
      lockState H c (extendFalse ω) k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := lockState_toAdvances H c ω k (by omega)
    have hkt : k < t := by omega
    change lockStep H _ (lockState H (fun _ ↦ true) (extendFalse (toAdvances H c ω)) k) _ =
      lockStep H c (lockState H c (extendFalse ω) k) _
    rw [ih]
    simp only [extendFalse, hkt, ↓reduceDIte, toAdvances, lockStep]
    split_ifs with h1 h2 h3 h3 <;> simp_all

-- Turning the actions into these indicators is injective.
private theorem toAdvances_injective (H : ℕ) (c : ℕ → Bool) (t : ℕ) :
    Function.Injective (toAdvances H c (t := t)) := by
  intro ω ω' h
  funext k
  have h1 := congrFun h k
  have e1 := lockState_toAdvances H c ω k k.isLt.le
  have e2 := lockState_toAdvances H c ω' k k.isLt.le
  rw [h] at e1
  rw [e1] at e2
  simp only [toAdvances] at h1
  rw [← e2] at h1
  revert h1
  cases ω k <;> cases ω' k <;> cases c (lockState H c (extendFalse ω') k) <;> simp

/-- **For a lock of length $H$, random exploration that advances with probability $q \in [0, 1]$ at
each step before the goal, independently of the past, has opened it within $t$ steps with
probability $0$ if $t < H$ and at most $q^H(1 + (t - H)(1 - q))$ if $t \ge H$; uniformly random
actions open a lock with any secret with the probability for $q = 1/2$.**

A lock of length $H$ has the states $0, \dots, H$, the start $0$ and the goal $H$: at a state $i <
H$ the secret action $c(i) \in \{\mathrm{false}, \mathrm{true}\}$ advances to $i + 1$, the other
action resets to $0$, and the goal is kept once reached. Let $t \in \mathbb{N}$, $0 \le q \le 1$,
and let $P_q(t)$ be the probability that random exploration has opened the lock within $t$ steps
when each step before the goal advances with probability $q$, independently of the past. Then

1. $P_q(t) = 0$ if $t < H$;
2. $P_q(t) \le q^H(1 + (t - H)(1 - q))$ if $t \ge H$;
3. for every secret $c$, uniformly random actions, which give each of the $2^t$ action sequences of
   length $t$ the probability $2^{-t}$, open the lock with secret $c$ within $t$ steps with
   probability $P_{1/2}(t)$.

Source: in substance, that random exploration needs a number of steps exponential in the length of
such chains is in S. D. Whitehead, *Complexity and cooperation in Q-learning*, Proceedings of the
Eighth International Workshop on Machine Learning (ML 1991), 1991; S. B. Thrun, *Efficient
exploration in reinforcement learning*, Technical Report CMU-CS-92-102, Carnegie Mellon University,
1992; and S. Koenig and R. G. Simmons, *The effect of representation and knowledge on goal-directed
exploration with reinforcement-learning algorithms*, Machine Learning 22 (1996). Derived here: items
1 to 3 with these constants, with their proofs. -/
theorem random_exploration (H t : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (t < H → openMass H t q = 0) ∧
    (H ≤ t → openMass H t q ≤ q ^ H * (1 + ((t - H : ℕ) : ℝ) * (1 - q))) ∧
    ∀ c : ℕ → Bool,
      (#{ω : Fin t → Bool | lockState H c (extendFalse ω) t = H} : ℝ) / 2 ^ t =
        openMass H t (1 / 2) := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_, fun c ↦ ?_⟩
  · refine sum_eq_zero fun ω _ ↦ ?_
    have := lockState_le_self H (fun _ ↦ true) (extendFalse ω) t
    have hne : lockState H (fun _ ↦ true) (extendFalse ω) t ≠ H := by omega
    simp only [hne, ↓reduceIte, mul_zero]
  · have hmass : ∀ ω : Fin t → Bool, 0 ≤ ∏ k, if ω k then q else 1 - q := fun ω ↦
      prod_nonneg fun k _ ↦ by split_ifs <;> linarith
    have hind : ∀ ω : Fin t → Bool,
        (if lockState H (fun _ ↦ true) (extendFalse ω) t = H then (1 : ℝ) else 0) ≤
          ∑ j ∈ range (t - H + 1), ∏ k : Fin t, windowFactor H j k (ω k) := by
      intro ω
      have hW : ∀ j k b, 0 ≤ windowFactor H j k b := fun j k b ↦ by
        unfold windowFactor; split_ifs <;> norm_num
      split_ifs with hop
      · obtain ⟨j, hjt, hwin, hprev⟩ := exists_window hop
        have hone : ∏ k : Fin t, windowFactor H j k (ω k) = 1 := by
          refine prod_eq_one fun k _ ↦ ?_
          unfold windowFactor
          by_cases h1 : j ≤ (k : ℕ) ∧ (k : ℕ) < j + H
          · have := hwin (k - j) (by omega)
            rw [show j + (k - j) = k by omega] at this
            simp only [extendFalse, k.isLt, ↓reduceDIte] at this
            simp [h1, this]
          · by_cases h2 : (k : ℕ) + 1 = j
            · have := hprev (by omega)
              rw [show j - 1 = (k : ℕ) by omega] at this
              simp only [extendFalse, k.isLt, ↓reduceDIte] at this
              simp [h1, h2, this]
            · simp [h1, h2]
        calc (1 : ℝ) = ∏ k : Fin t, windowFactor H j k (ω k) := hone.symm
          _ ≤ _ := single_le_sum (f := fun j ↦ ∏ k : Fin t, windowFactor H j k (ω k))
              (fun j _ ↦ prod_nonneg fun k _ ↦ hW _ _ _) (mem_range.mpr (by omega))
      · exact sum_nonneg fun j _ ↦ prod_nonneg fun k _ ↦ hW _ _ _
    calc openMass H t q ≤ ∑ ω : Fin t → Bool, (∏ k, if ω k then q else 1 - q) *
          ∑ j ∈ range (t - H + 1), ∏ k : Fin t, windowFactor H j k (ω k) :=
          sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hind ω) (hmass ω)
      _ = ∑ j ∈ range (t - H + 1), q ^ H * (if 0 < j then 1 - q else 1) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun j hj ↦ sum_mass_window q (by simp at hj; omega)
      _ = q ^ H * (1 + ((t - H : ℕ) : ℝ) * (1 - q)) := by
          rw [sum_range_succ']
          simp only [Nat.succ_pos, ↓reduceIte, lt_irrefl, sum_const, card_range, nsmul_eq_mul]
          ring
  · -- uniformly random actions: the indicators that they match the secret are uniformly random
    have hcard : #{ω : Fin t → Bool | lockState H c (extendFalse ω) t = H} =
        #{ω : Fin t → Bool | lockState H (fun _ ↦ true) (extendFalse ω) t = H} := by
      rw [← card_image_of_injective _ (toAdvances_injective H c t)]
      congr 1
      ext b
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨ω, hω, rfl⟩
        rw [lockState_toAdvances H c ω t le_rfl, hω]
      · intro hb
        obtain ⟨ω, rfl⟩ := (Finite.injective_iff_surjective.mp
          (toAdvances_injective H c t)) b
        exact ⟨ω, by rw [← lockState_toAdvances H c ω t le_rfl, hb], rfl⟩
    have hhalf : ∀ ω : Fin t → Bool, (∏ k, if ω k then (1 / 2 : ℝ) else 1 - 1 / 2) =
        (1 / 2) ^ t := fun ω ↦ by
      rw [show (fun k ↦ if ω k then (1 / 2 : ℝ) else 1 - 1 / 2) = fun _ ↦ 1 / 2 by
        funext k; split_ifs <;> norm_num]
      simp
    simp only [openMass, hhalf, ← mul_sum, sum_boole, hcard]
    rw [div_eq_mul_inv, mul_comm, one_div, inv_pow]

/-! ### Learners -/

/-- **Deterministic learner on a lock.** A rule that maps the history of the past steps, each a
triple (state, action, next state), and the current state to the next action, $\mathrm{false}$ or
$\mathrm{true}$.

Source: introduced here as notation. -/
abbrev Learner : Type := List (ℕ × Bool × ℕ) → ℕ → Bool

/-- **Run of a deterministic learner on a lock.** For a length $H$, a deterministic learner $L$ and
a secret $c$, the history and the state after $k$ steps: starting from the empty history and the
state $0$, at each step the learner chooses an action from the history and the current state, the
lock moves by its step, and the triple (state, action, next state) is appended to the history.

Source: introduced here as notation. -/
def run (H : ℕ) (L : Learner) (c : ℕ → Bool) : ℕ → List (ℕ × Bool × ℕ) × ℕ
  | 0 => ([], 0)
  | k + 1 =>
    let h := (run H L c k).1
    let s := (run H L c k).2
    (h ++ [(s, L h s, lockStep H c s (L h s))], lockStep H c s (L h s))

/-- **The learner that remembers which action failed.** At a state from which it has stepped before,
it plays the action of its first step from that state if that step advanced to the next state, and
the other action otherwise; at a new state it plays $\mathrm{false}$.

Source: introduced here as notation. -/
def memoryLearner : Learner := fun h s ↦
  match h.find? (fun e ↦ e.1 == s) with
  | some e => if e.2.2 = s + 1 then e.2.1 else !e.2.1
  | none => false

-- One step of a run: the state.
private theorem run_succ_snd (H : ℕ) (L : Learner) (c : ℕ → Bool) (k : ℕ) :
    (run H L c (k + 1)).2 =
      lockStep H c (run H L c k).2 (L (run H L c k).1 (run H L c k).2) := rfl

-- One step of a run: the history.
private theorem run_succ_fst (H : ℕ) (L : Learner) (c : ℕ → Bool) (k : ℕ) :
    (run H L c (k + 1)).1 = (run H L c k).1 ++ [((run H L c k).2,
      L (run H L c k).1 (run H L c k).2,
      lockStep H c (run H L c k).2 (L (run H L c k).1 (run H L c k).2))] := rfl

-- The steps recorded in the history are steps of the lock.
private theorem run_entries (H : ℕ) (L : Learner) (c : ℕ → Bool) :
    ∀ k, ∀ e ∈ (run H L c k).1, e.2.2 = lockStep H c e.1 e.2.1
  | 0 => by simp [run]
  | k + 1 => by
    intro e he
    simp only [run, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact run_entries H L c k e he
    · rfl

-- The steps recorded in the history start at earlier states.
private theorem run_sources (H : ℕ) (L : Learner) (c : ℕ → Bool) :
    ∀ k, ∀ e ∈ (run H L c k).1, ∃ m < k, e.1 = (run H L c m).2
  | 0 => by simp [run]
  | k + 1 => by
    intro e he
    simp only [run, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨m, hm, h⟩ := run_sources H L c k e he
      exact ⟨m, by omega, h⟩
    · exact ⟨k, by omega, rfl⟩

-- Recorded steps stay recorded.
private theorem run_mem_mono (H : ℕ) (L : Learner) (c : ℕ → Bool) {e : ℕ × Bool × ℕ} {k : ℕ}
    (he : e ∈ (run H L c k).1) : ∀ m, e ∈ (run H L c (k + m)).1
  | 0 => he
  | m + 1 => by
    rw [← Nat.add_assoc, run_succ_fst, List.mem_append]
    exact Or.inl (run_mem_mono H L c he m)

-- The goal stays reached.
private theorem run_goal (H : ℕ) (L : Learner) (c : ℕ → Bool) {k : ℕ}
    (hk : (run H L c k).2 = H) : ∀ m, (run H L c (k + m)).2 = H
  | 0 => hk
  | m + 1 => by
    have ih := run_goal H L c hk m
    rw [← Nat.add_assoc, run_succ_snd, ih]
    simp [lockStep]

-- The memory learner plays the secret action at a state from which it has stepped before.
private theorem memoryLearner_known {H : ℕ} {c : ℕ → Bool} {h : List (ℕ × Bool × ℕ)}
    (hh : ∀ e ∈ h, e.2.2 = lockStep H c e.1 e.2.1) {s : ℕ} (hs : s < H)
    (hk : ∃ e ∈ h, e.1 = s) : memoryLearner h s = c s := by
  obtain ⟨e, he, hes⟩ := hk
  have hsome : (h.find? (fun e ↦ e.1 == s)).isSome := List.find?_isSome.mpr ⟨e, he, by simp [hes]⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
  have hmem := List.mem_of_find?_eq_some he'
  have hp : e'.1 = s := by simpa using List.find?_some he'
  have hstep := hh e' hmem
  rw [hp, lockStep_of_lt _ hs] at hstep
  simp only [memoryLearner, he']
  by_cases ha : e'.2.1 = c s
  · simp [ha] at hstep
    simp [hstep, ha]
  · simp only [ha, ↓reduceIte] at hstep
    simp only [hstep, show (0 : ℕ) ≠ s + 1 by omega, ↓reduceIte]
    cases h' : e'.2.1 <;> cases h'' : c s <;> simp_all

-- At a new state the memory learner plays `false`.
private theorem memoryLearner_new {h : List (ℕ × Bool × ℕ)} {s : ℕ} (hk : ¬∃ e ∈ h, e.1 = s) :
    memoryLearner h s = false := by
  have hnone : h.find? (fun e ↦ e.1 == s) = none :=
    List.find?_eq_none.mpr fun e he ↦ by simpa using fun h' ↦ hk ⟨e, he, h'⟩
  simp [memoryLearner, hnone]

-- The time at which the memory learner first reaches the state `i`.
private def memTime (c : ℕ → Bool) (i : ℕ) : ℕ :=
  i + ∑ j ∈ range i, if c j then j + 1 else 0

-- From the start, with every state up to `i` known, the memory learner walks up to `i + 1`.
private theorem memory_walk {H : ℕ} {c : ℕ → Bool} {k₀ i : ℕ} (hi : i < H)
    (h0 : (run H memoryLearner c k₀).2 = 0)
    (hknown : ∀ j ≤ i, ∃ e ∈ (run H memoryLearner c k₀).1, e.1 = j) :
    ∀ m ≤ i + 1, (run H memoryLearner c (k₀ + m)).2 = m
  | 0, _ => h0
  | m + 1, hm => by
    have ih := memory_walk hi h0 hknown m (by omega)
    obtain ⟨e, he, hes⟩ := hknown m (by omega)
    have hplay := memoryLearner_known (run_entries H memoryLearner c (k₀ + m)) (s := m)
      (by omega) ⟨e, run_mem_mono H memoryLearner c he m, hes⟩
    rw [← Nat.add_assoc, run_succ_snd, ih, hplay, lockStep_of_lt _ (by omega)]
    simp

-- The memory learner reaches each state `i ≤ H` first at the time `memTime c i`, knowing the
-- secret actions of the states below it.
private theorem memory_phase (H : ℕ) (c : ℕ → Bool) :
    ∀ i ≤ H, (run H memoryLearner c (memTime c i)).2 = i ∧
      (∀ k < memTime c i, (run H memoryLearner c k).2 < i) ∧
      ∀ j < i, ∃ e ∈ (run H memoryLearner c (memTime c i)).1, e.1 = j
  | 0, _ => by simp [memTime, run]
  | i + 1, hi => by
    obtain ⟨hs, hbefore, hknown⟩ := memory_phase H c i (by omega)
    -- the state `i` is new at its first visit
    have hnew : ¬∃ e ∈ (run H memoryLearner c (memTime c i)).1, e.1 = i := by
      rintro ⟨e, he, hei⟩
      obtain ⟨m, hm, hsrc⟩ := run_sources H memoryLearner c _ e he
      have := hbefore m hm
      omega
    have hplay : memoryLearner (run H memoryLearner c (memTime c i)).1
        (run H memoryLearner c (memTime c i)).2 = false := by
      rw [hs]
      exact memoryLearner_new hnew
    have hT : memTime c (i + 1) = memTime c i + 1 + if c i then i + 1 else 0 := by
      simp only [memTime, sum_range_succ]
      ring
    have hknown1 : ∀ j < i + 1, ∃ e ∈ (run H memoryLearner c (memTime c i + 1)).1, e.1 = j := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · obtain ⟨e, he, hej⟩ := hknown j hj
        exact ⟨e, run_mem_mono H memoryLearner c he 1, hej⟩
      · rw [run_succ_fst]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hs⟩
    have hstep : (run H memoryLearner c (memTime c i + 1)).2 =
        if false = c i then i + 1 else 0 := by
      rw [run_succ_snd, hplay, hs, lockStep_of_lt _ (by omega)]
    cases hci : c i with
    | false =>
      simp only [hci, ↓reduceIte] at hT hstep
      refine ⟨by rw [hT]; exact hstep, fun k hk ↦ ?_, by rw [hT]; exact hknown1⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hT ▸ hk) with hk | rfl
      · have := hbefore k hk; omega
      · rw [hs]; omega
    | true =>
      simp only [hci, ↓reduceIte, Bool.false_eq_true] at hT hstep
      have hwalk := memory_walk (k₀ := memTime c i + 1) (i := i) (c := c) (by omega) hstep
        (fun j hj ↦ hknown1 j (by omega))
      refine ⟨?_, fun k hk ↦ ?_, ?_⟩
      · rw [hT]
        exact hwalk (i + 1) le_rfl
      · rw [hT] at hk
        by_cases hk0 : k < memTime c i
        · have := hbefore k hk0; omega
        · by_cases hk1 : k = memTime c i
          · rw [hk1, hs]; omega
          · have := hwalk (k - (memTime c i + 1)) (by omega)
            rw [show memTime c i + 1 + (k - (memTime c i + 1)) = k by omega] at this
            have := hT
            omega
      · intro j hj
        obtain ⟨e, he, hej⟩ := hknown1 j hj
        refine ⟨e, ?_, hej⟩
        rw [hT]
        exact run_mem_mono H memoryLearner c he (i + 1)

-- The worst-case number of steps, `H + 1 + 2 + … + H`, is `H (H + 3) / 2`.
private theorem worst_eq (H : ℕ) : H + ∑ j ∈ range H, (j + 1) = H * (H + 3) / 2 := by
  -- `(0 + 1 + … + H) · 2 = (H + 1) H`.
  have h : (∑ j ∈ range H, (j + 1)) * 2 = (H + 1) * H := by
    have := sum_range_id_mul_two (H + 1)
    rwa [sum_range_succ', add_zero, Nat.add_sub_cancel] at this
  have h2 : H * (H + 3) = (H + ∑ j ∈ range H, (j + 1)) * 2 := by linarith
  rw [h2, Nat.mul_div_cancel _ (by norm_num)]

/-- **For a lock of length $H$ with any secret $c$, the learner that remembers which action failed
opens it after exactly $H + \sum_{i < H,\, c(i) = \mathrm{true}} (i + 1)$ steps, at most $H(H +
3)/2$, with equality when every secret action is $\mathrm{true}$.**

A lock of length $H$ has the states $0, \dots, H$, the start $0$ and the goal $H$: at a state $i <
H$ the secret action $c(i) \in \{\mathrm{false}, \mathrm{true}\}$ advances to $i + 1$, the other
action resets to $0$, and the goal is kept once reached. Below the goal, the learner plays
$\mathrm{false}$ at a new state and later the action that its first step from that state showed to
advance. Let $T(c) = H + \sum_{i < H,\, c(i) = \mathrm{true}} (i + 1)$. Then

1. the lock is at its goal after $T(c)$ steps;
2. it is not at its goal after fewer steps;
3. $T(c) \le H(H + 3)/2$;
4. $T(c) = H(H + 3)/2$ if $c(i) = \mathrm{true}$ for every $i < H$.

Source: in substance, that exploration that remembers its tries needs a number of steps polynomial
in the length of such chains is in S. Koenig and R. G. Simmons, *The effect of representation and
knowledge on goal-directed exploration with reinforcement-learning algorithms*, Machine Learning 22
(1996). Derived here: the exact number of steps and items 1 to 4, with their proofs. -/
theorem memory_steps (H : ℕ) (c : ℕ → Bool) :
    (run H memoryLearner c (H + ∑ i ∈ range H, if c i then i + 1 else 0)).2 = H ∧
    (∀ k < H + ∑ i ∈ range H, (if c i then i + 1 else 0), (run H memoryLearner c k).2 ≠ H) ∧
    H + ∑ i ∈ range H, (if c i then i + 1 else 0) ≤ H * (H + 3) / 2 ∧
    ((∀ i < H, c i = true) → H + ∑ i ∈ range H, (if c i then i + 1 else 0) = H * (H + 3) / 2) := by
  obtain ⟨h1, h2, -⟩ := memory_phase H c H le_rfl
  refine ⟨h1, fun k hk ↦ (h2 k hk).ne, ?_, fun hc ↦ ?_⟩
  · rw [← worst_eq]
    gcongr with i
    split_ifs <;> omega
  · rw [← worst_eq]
    congr 1
    exact sum_congr rfl fun i hi ↦ by simp [hc i (mem_range.mp hi)]

/-! ### The adversary -/

-- Below the goal, the adversary's first try at a state resets and a later try advances exactly
-- when it differs from the first one; the goal is kept.
private def advStep (H : ℕ) (h : List (ℕ × Bool × ℕ)) (s : ℕ) (a : Bool) : ℕ :=
  if H ≤ s then s else
    match h.find? (fun e ↦ e.1 == s) with
    | none => 0
    | some e => if a = e.2.1 then 0 else s + 1

-- The run of a learner against the adversary.
private def advRun (H : ℕ) (L : Learner) : ℕ → List (ℕ × Bool × ℕ) × ℕ
  | 0 => ([], 0)
  | k + 1 =>
    let h := (advRun H L k).1
    let s := (advRun H L k).2
    (h ++ [(s, L h s, advStep H h s (L h s))], advStep H h s (L h s))

-- The secret that the adversary's answers within `N` steps describe: the opposite of the first
-- action tried at a state, and `false` at a state where no action was tried.
private def advSecret (H : ℕ) (L : Learner) (N : ℕ) (i : ℕ) : Bool :=
  match (advRun H L N).1.find? (fun e ↦ e.1 == i) with
  | some e => !e.2.1
  | none => false

-- Earlier histories of the adversary run are prefixes of later ones.
private theorem advRun_prefix (H : ℕ) (L : Learner) (k : ℕ) :
    ∀ m, (advRun H L k).1 <+: (advRun H L (k + m)).1
  | 0 => List.prefix_refl _
  | m + 1 => (advRun_prefix H L k m).trans (List.prefix_append _ _)

-- Within `N` steps, a learner runs against the secret of the adversary as against the adversary.
private theorem run_eq_advRun (H : ℕ) (L : Learner) (N : ℕ) :
    ∀ k ≤ N, run H L (advSecret H L N) k = advRun H L k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := run_eq_advRun H L N k (by omega)
    have hpre : (advRun H L (k + 1)).1 <+: (advRun H L N).1 := by
      have := advRun_prefix H L (k + 1) (N - (k + 1))
      rwa [show k + 1 + (N - (k + 1)) = N by omega] at this
    set h := (advRun H L k).1 with hh
    set s := (advRun H L k).2 with hs
    have hstep : lockStep H (advSecret H L N) s (L h s) = advStep H h s (L h s) := by
      unfold lockStep advStep
      by_cases hH : H ≤ s
      · simp [hH]
      · simp only [hH, ↓reduceIte]
        cases hf : h.find? (fun e ↦ e.1 == s) with
        | none =>
          -- the first try at `s`: the secret is the opposite action
          have hf1 : (advRun H L (k + 1)).1.find? (fun e ↦ e.1 == s) =
              some (s, L h s, advStep H h s (L h s)) := by
            change (h ++ [(s, L h s, advStep H h s (L h s))]).find? _ = _
            rw [List.find?_append, hf]
            simp
          have hsec : advSecret H L N s = !L h s := by
            simp only [advSecret, hpre.find?_eq_some hf1]
          rw [hsec]
          cases L h s <;> simp
        | some e =>
          have hf1 : (advRun H L (k + 1)).1.find? (fun e ↦ e.1 == s) = some e := by
            change (h ++ [(s, L h s, advStep H h s (L h s))]).find? _ = _
            rw [List.find?_append, hf]
            rfl
          have hsec : advSecret H L N s = !e.2.1 := by
            simp only [advSecret, hpre.find?_eq_some hf1]
          rw [hsec]
          by_cases hb : L h s = e.2.1
          · simp [hb]
          · have hb' : L h s = !e.2.1 := by
              cases hL : L h s <;> cases he2 : e.2.1 <;> simp_all
            simp [hb']
    have h1 : run H L (advSecret H L N) (k + 1) =
        ((run H L (advSecret H L N) k).1 ++ [((run H L (advSecret H L N) k).2,
          L (run H L (advSecret H L N) k).1 (run H L (advSecret H L N) k).2,
          lockStep H (advSecret H L N) (run H L (advSecret H L N) k).2
            (L (run H L (advSecret H L N) k).1 (run H L (advSecret H L N) k).2))],
        lockStep H (advSecret H L N) (run H L (advSecret H L N) k).2
          (L (run H L (advSecret H L N) k).1 (run H L (advSecret H L N) k).2)) := rfl
    rw [h1, ih, ← hh, ← hs, hstep]
    rfl

-- Before the goal is first reached, the adversary run has tried exactly the states below some
-- `m ≤ H`, stands at most at `m`, and has taken at least `s + 1 + 2 + … + m` steps.
private theorem adv_invariant (H : ℕ) (L : Learner) :
    ∀ k, (∀ k' < k, (advRun H L k').2 ≠ H) →
      ∃ m ≤ H, (∀ j, (∃ e ∈ (advRun H L k).1, e.1 = j) ↔ j < m) ∧ (advRun H L k).2 ≤ m ∧
        (advRun H L k).2 + ∑ j ∈ range m, (j + 1) ≤ k
  | 0, _ => ⟨0, Nat.zero_le _, by simp [advRun], by simp [advRun], by simp [advRun]⟩
  | k + 1, hk => by
    obtain ⟨m, hmH, htried, hsm, hcount⟩ := adv_invariant H L k fun k' hk' ↦ hk k' (by omega)
    set h := (advRun H L k).1 with hh
    set s := (advRun H L k).2 with hs
    have hsH : s < H := lt_of_le_of_ne (hsm.trans hmH) (hk k (by omega))
    have hfst : (advRun H L (k + 1)).1 = h ++ [(s, L h s, advStep H h s (L h s))] := rfl
    have hsnd : (advRun H L (k + 1)).2 = advStep H h s (L h s) := rfl
    rcases lt_or_eq_of_le hsm with hlt | heq
    · -- a state tried before
      obtain ⟨e, he, hes⟩ := (htried s).mpr hlt
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp
        (List.find?_isSome.mpr ⟨e, he, by simp [hes]⟩ : (h.find? (fun e ↦ e.1 == s)).isSome)
      have hle : advStep H h s (L h s) ≤ s + 1 := by
        simp only [advStep, not_le.mpr hsH, ↓reduceIte, he']
        split_ifs <;> omega
      refine ⟨m, hmH, fun j ↦ ?_, by rw [hsnd]; omega, by rw [hsnd]; omega⟩
      rw [hfst]
      constructor
      · rintro ⟨x, hx, hxj⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact (htried j).mp ⟨x, hx, hxj⟩
        · rw [List.mem_singleton] at hx
          subst hx
          simp only at hxj
          omega
      · intro hj
        obtain ⟨x, hx, hxj⟩ := (htried j).mpr hj
        exact ⟨x, List.mem_append_left _ hx, hxj⟩
    · -- a new state: the adversary resets
      have hnone : h.find? (fun e ↦ e.1 == s) = none :=
        List.find?_eq_none.mpr fun e he ↦ by
          have := (htried e.1).mp ⟨e, he, rfl⟩
          simp only [beq_iff_eq]
          omega
      have hzero : advStep H h s (L h s) = 0 := by
        simp [advStep, not_le.mpr hsH, hnone]
      refine ⟨m + 1, by omega, fun j ↦ ?_, by rw [hsnd, hzero]; omega, ?_⟩
      · rw [hfst]
        constructor
        · rintro ⟨x, hx, hxj⟩
          rcases List.mem_append.mp hx with hx | hx
          · have := (htried j).mp ⟨x, hx, hxj⟩
            omega
          · rw [List.mem_singleton] at hx
            subst hx
            simp only at hxj
            omega
        · intro hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · obtain ⟨x, hx, hxj⟩ := (htried j).mpr hj
            exact ⟨x, List.mem_append_left _ hx, hxj⟩
          · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), heq⟩
      · rw [hsnd, hzero, sum_range_succ]
        omega

/-- **For every deterministic learner some lock of length $H$ is not opened within fewer than $H(H +
3)/2$ steps.**

A lock of length $H$ has the states $0, \dots, H$, the start $0$ and the goal $H$: at a state $i <
H$ the secret action $c(i) \in \{\mathrm{false}, \mathrm{true}\}$ advances to $i + 1$, the other
action resets to $0$, and the goal is kept once reached. Let $L$ be a deterministic learner, which
chooses each action from all past states and actions and the current state. Then some secret $c$,
chosen after the learner, leaves the lock of length $H$ away from its goal after $k$ steps of $L$
for every $k < H(H + 3)/2$.

Source: derived here, with its proof. -/
theorem exists_lock_not_opened (H : ℕ) (L : Learner) :
    ∃ c : ℕ → Bool, ∀ k < H * (H + 3) / 2, (run H L c k).2 ≠ H := by
  classical
  refine ⟨advSecret H L (H * (H + 3) / 2), fun k hk hopen ↦ ?_⟩
  rw [run_eq_advRun H L _ k hk.le] at hopen
  have hex : ∃ k, (advRun H L k).2 = H := ⟨k, hopen⟩
  obtain ⟨m, hmH, -, hsm, hcount⟩ := adv_invariant H L (Nat.find hex)
    fun k' hk' ↦ Nat.find_min hex hk'
  rw [Nat.find_spec hex] at hsm hcount
  have hm : m = H := le_antisymm hmH hsm
  subst hm
  have := Nat.find_min' hex hopen
  rw [worst_eq] at hcount
  omega

/-- **$H(H + 3)/2$ is the least number of steps after which a deterministic learner has opened every
lock of length $H$.**

A lock of length $H$ has the states $0, \dots, H$, the start $0$ and the goal $H$: at a state $i <
H$ the secret action $c(i) \in \{\mathrm{false}, \mathrm{true}\}$ advances to $i + 1$, the other
action resets to $0$, and the goal is kept once reached. Among the numbers $T$ for which some
deterministic learner, which chooses each action from all past states and actions and the current
state, has every lock of length $H$ at its goal after $T$ steps, the least is $H(H + 3)/2$.

Source: derived here, with its proof. -/
theorem isLeast_worst_steps (H : ℕ) :
    IsLeast {T : ℕ | ∃ L : Learner, ∀ c : ℕ → Bool, (run H L c T).2 = H} (H * (H + 3) / 2) := by
  refine ⟨⟨memoryLearner, fun c ↦ ?_⟩, fun T ⟨L, hL⟩ ↦ ?_⟩
  · obtain ⟨h1, -, h3, -⟩ := memory_steps H c
    have := run_goal H memoryLearner c h1 (H * (H + 3) / 2 -
      (H + ∑ i ∈ range H, if c i then i + 1 else 0))
    rwa [Nat.add_sub_cancel' h3] at this
  · by_contra hlt
    push Not at hlt
    obtain ⟨c, hc⟩ := exists_lock_not_opened H L
    exact hc T hlt (hL c)

end Cslib.Algorithms.Lean.MDP.CombinationLock
