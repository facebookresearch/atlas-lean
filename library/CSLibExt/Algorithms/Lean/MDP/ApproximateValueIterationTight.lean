/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ApproximateValueIteration
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# The loss bounds of approximate value and policy iteration are tight

On the deterministic chain `lossChain γ c N` with states `0, …, N`, the action `true` ("stay") keeps
the state `s` with reward `-2 γ accumError γ c s`, where `accumError γ c n = c (1 + γ + ⋯ +
γ^{n-1})`, and the action `false` ("move") goes to `s - 1` (the state `0` to itself) with reward
`0`. For `0 ≤ γ < 1` and `c ≥ 0`, its optimal value is `0`; the following loss statements use this
range.

* Approximate value iteration from the optimal value, with the errors `+c` at the state `n` and
  `-c` at the state `n - 1` at the step `n`, has a greedy policy that stays in the state `n`, and
  its loss is the bound of `dist_optimalValue_policyValue_approximateValueIteration_le`.
  After the step `N`, errors that shrink the estimate towards `0` bring it back to the optimal
  value, and the run repeats with a period `P > N`.
* Approximate policy iteration with the policies that stay in the state `n mod (N + 1)` and move
  elsewhere, and with the same pattern of errors, has the loss
  `2 γ c (1 - γ^{n mod (N + 1)}) / (1 - γ)^2` at the step `n`.

## Main results

* `lossChain_loss_eq`: the two runs and their losses.

## Implementation notes

For value iteration the estimates are tracked only at the states `n - 1`, `n` and above `n`
(`aviIter_spec`), which decide the greedy action in the state `n`; elsewhere the policy is
`greedy`. The loss is at least the loss in the state `n`, and at most the bound of
`dist_optimalValue_policyValue_approximateValueIteration_le` applied to the run from the start of
the current period. For policy iteration the value of every policy of the run is explicit
(`policyValue_apiPolicy`).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

/-- **Finite geometric error sum.** For real numbers $\gamma$ and $c$ and an integer $n \ge 0$,
$a_n = c\,(1 + \gamma + \dots + \gamma^{n-1}) = c \sum_{j < n} \gamma^j$, with $a_0 = 0$; for
$\gamma \ne 1$ it equals $c\,(1 - \gamma^n)/(1 - \gamma)$.

Source: introduced here. -/
noncomputable def accumError (γ c : ℝ) (n : ℕ) : ℝ := c * ∑ j ∈ range n, γ ^ j

/-- **One step down on the chain of states $0, 1, \dots, N$.** For an integer $N \ge 0$ and a state
$s \in \{0, 1, \dots, N\}$, the state $s - 1$ when $s \ge 1$, and the state $0$ when $s = 0$.

Source: introduced here. -/
def chainDown {N : ℕ} (s : Fin (N + 1)) : Fin (N + 1) :=
  ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩

/-- **The chain of states $0, 1, \dots, N$ with the actions "stay" and "move", used to show that the
loss bounds of approximate value and policy iteration are tight.** For real numbers $\gamma$ and $c$
and an integer $N \ge 0$, it is the deterministic decision process with the states $0, 1, \dots, N$
and two actions, "stay" and "move": in the state $i$, "stay" keeps the state $i$ with the reward $-2
\gamma a_i$, where $a_i = c\,(1 + \gamma + \dots + \gamma^{i-1})$, and "move" goes to the state $i -
1$, the state $0$ to itself, with the reward $0$.

Source: B. Scherrer and B. Lesner, *On the Use of Non-Stationary Policies for Stationary
Infinite-Horizon Markov Decision Processes*, Advances in Neural Information Processing Systems 25,
2012, Section 3, Example 1 (arXiv:1211.6898), adapted: there the states are all the natural numbers;
here they stop at $N$. -/
noncomputable def lossChain (γ c : ℝ) (N : ℕ) : MDP (Fin (N + 1)) Bool ℝ where
  reward s a := if a then -(2 * γ * accumError γ c s) else 0
  prob s a s' := if s' = (if a then s else chainDown s) then 1 else 0

/-- **The chain of the loss bounds is a stochastic decision process.** For real numbers $\gamma$ and
$c$ and an integer $N \ge 0$, consider the deterministic decision process with the states
$0, 1, \dots, N$ and the actions "stay", which keeps the state, and "move", which goes from the
state $i \ge 1$ to $i - 1$ and from $0$ to $0$. Its transition probabilities, $1$ for the state
reached and $0$ for the other states, are nonnegative and sum to $1$ over the next state, for every
state and action.

Source: derived here. -/
theorem lossChain_stochastic (γ c : ℝ) (N : ℕ) : (lossChain γ c N).Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [lossChain]
    split_ifs <;> norm_num
  · simp only [lossChain]
    rw [sum_ite_eq']
    simp

variable {γ c : ℝ} {N : ℕ}

-- The accumulated error in `0` steps.
private theorem accumError_zero : accumError γ c 0 = 0 := by simp [accumError]

-- One more step of accumulated error.
private theorem accumError_succ (n : ℕ) : accumError γ c (n + 1) = c + γ * accumError γ c n := by
  simp only [accumError, sum_range_succ', pow_succ, pow_zero, ← sum_mul]
  ring

-- The accumulated error is nonnegative.
private theorem accumError_nonneg (hγ0 : 0 ≤ γ) (hc : 0 ≤ c) (n : ℕ) : 0 ≤ accumError γ c n :=
  mul_nonneg hc (sum_nonneg fun j _ => pow_nonneg hγ0 j)

-- The accumulated error in closed form.
private theorem accumError_eq (hγ1 : γ < 1) (n : ℕ) :
    accumError γ c n = (1 - γ ^ n) * (c / (1 - γ)) := by
  have h1 : (1 : ℝ) - γ ≠ 0 := by linarith
  have h2 : γ - 1 ≠ 0 := by linarith
  rw [accumError, geom_sum_eq (by linarith : γ ≠ 1)]
  field_simp
  ring

-- The error accumulated in `m` more steps dominates the discounted earlier error.
private theorem pow_mul_accumError_le (hγ0 : 0 ≤ γ) (hc : 0 ≤ c) (m k : ℕ) :
    γ ^ m * accumError γ c k ≤ accumError γ c (m + k) := by
  have h : accumError γ c (m + k) = accumError γ c m + γ ^ m * accumError γ c k := by
    simp only [accumError, sum_range_add, pow_add, ← mul_sum]
    ring
  linarith [accumError_nonneg hγ0 hc m]

-- The value of "stay".
private theorem qValue_stay (V : Fin (N + 1) → ℝ) (s : Fin (N + 1)) :
    qValue (lossChain γ c N) γ V s true = -(2 * γ * accumError γ c s) + γ * V s := by
  simp [qValue, lossChain, sum_ite_eq']

-- The value of "move".
private theorem qValue_move (V : Fin (N + 1) → ℝ) (s : Fin (N + 1)) :
    qValue (lossChain γ c N) γ V s false = γ * V (chainDown s) := by
  simp [qValue, lossChain, sum_ite_eq']

-- The Bellman operator of the chain.
private theorem bellman_lossChain (V : Fin (N + 1) → ℝ) (s : Fin (N + 1)) :
    bellman (lossChain γ c N) γ V s =
      max (-(2 * γ * accumError γ c s) + γ * V s) (γ * V (chainDown s)) := by
  rw [← qValue_stay, ← qValue_move (c := c)]
  refine le_antisymm ?_ ?_
  · refine sup'_le _ _ fun a _ => ?_
    cases a
    · exact le_max_right _ _
    · exact le_max_left _ _
  · exact max_le (le_sup' _ (mem_univ true)) (le_sup' _ (mem_univ false))

-- A policy whose action has the largest action value in every state is greedy.
private theorem policyBellman_eq_bellman_of_le {V : Fin (N + 1) → ℝ} {π : Fin (N + 1) → Bool}
    (h : ∀ s a, qValue (lossChain γ c N) γ V s a ≤ qValue (lossChain γ c N) γ V s (π s)) :
    policyBellman (lossChain γ c N) γ π V = bellman (lossChain γ c N) γ V :=
  funext fun s => le_antisymm (le_sup' (qValue (lossChain γ c N) γ V s) (mem_univ (π s)))
    (sup'_le _ _ fun a _ => h s a)

-- "Move" from the state `0` stays there.
private theorem chainDown_of_val_eq_zero {s : Fin (N + 1)} (hs : s.val = 0) : chainDown s = s :=
  Fin.ext (by simp [chainDown, hs])

variable (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hγ0 hγ1

-- The optimal value of the chain is `0`.
private theorem optimalValue_lossChain (hc : 0 ≤ c) :
    optimalValue (lossChain γ c N) γ (lossChain_stochastic γ c N) hγ0 hγ1 = 0 := by
  refine (eq_optimalValue_of_bellman_eq _ hγ0 hγ1 (funext fun s => ?_)).symm
  rw [bellman_lossChain]
  have := accumError_nonneg hγ0 hc s
  simp only [Pi.zero_apply, mul_zero, add_zero]
  exact max_eq_right (by nlinarith)

-- A policy that stays in `s` has the value `-2 γ accumError γ c s / (1 - γ)` there.
private theorem policyValue_of_stay {π : Fin (N + 1) → Bool} {s : Fin (N + 1)}
    (hs : π s = true) :
    policyValue (lossChain γ c N) γ (lossChain_stochastic γ c N) hγ0 hγ1 π s =
      -(2 * γ * accumError γ c s) / (1 - γ) := by
  have h := congrFun (policyBellman_policyValue (lossChain_stochastic γ c N) hγ0 hγ1 π) s
  simp only [policyBellman, hs, qValue_stay] at h
  rw [eq_div_iff (by linarith)]
  linarith

-- A loss attained in the state `n` is at least `2 γ accumError γ c n / (1 - γ)`.
private theorem le_dist_of_stay (hc : 0 ≤ c) {π : Fin (N + 1) → Bool} {s : Fin (N + 1)}
    (hs : π s = true) :
    2 * γ * accumError γ c s / (1 - γ) ≤
      dist (optimalValue (lossChain γ c N) γ (lossChain_stochastic γ c N) hγ0 hγ1)
        (policyValue (lossChain γ c N) γ (lossChain_stochastic γ c N) hγ0 hγ1 π) := by
  refine le_trans (le_of_eq ?_) (dist_le_pi_dist _ _ s)
  rw [optimalValue_lossChain hγ0 hγ1 hc, policyValue_of_stay hγ0 hγ1 hs, Pi.zero_apply,
    Real.dist_eq, zero_sub, abs_neg, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [accumError_nonneg hγ0 hc s]) (by linarith)), neg_div, neg_neg]

/-! ### Approximate value iteration -/

-- The errors at the step `m`: `+c` at the state `m`, `-c` at the state `m - 1`.
private noncomputable def aviError (c : ℝ) (N m : ℕ) (s : Fin (N + 1)) : ℝ :=
  if s.val = m then c else if s.val + 1 = m then -c else 0

omit hγ0 hγ1 in
private theorem abs_aviError_le (hc : 0 ≤ c) (m : ℕ) (s : Fin (N + 1)) :
    |aviError c N m s| ≤ c := by
  unfold aviError
  split_ifs <;> simp [abs_of_nonneg hc, hc]

-- Approximate value iteration from `0` with the errors `aviError`.
private noncomputable def aviIter (γ c : ℝ) (N : ℕ) : ℕ → Fin (N + 1) → ℝ
  | 0 => 0
  | n + 1 => fun s => bellman (lossChain γ c N) γ (aviIter γ c N n) s + aviError c N (n + 1) s

omit hγ1 in
-- The iterates at the states `n - 1`, `n` and above `n`.
private theorem aviIter_spec (hc : 0 ≤ c) (n : ℕ) :
    (∀ s : Fin (N + 1), n < s.val → aviIter γ c N n s = 0) ∧
    (∀ s : Fin (N + 1), s.val = n → aviIter γ c N n s = accumError γ c n) ∧
    (∀ s : Fin (N + 1), s.val + 1 = n → aviIter γ c N n s = -accumError γ c n) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => by simp [aviIter, accumError_zero],
      fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hA := accumError_nonneg hγ0 hc
    have hS := accumError_succ (γ := γ) (c := c) n
    have hdown : ∀ s : Fin (N + 1), s.val = n →
        aviIter γ c N n (chainDown s) = -accumError γ c n := by
      intro s hs
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [chainDown_of_val_eq_zero hs, h1 s hs, accumError_zero, neg_zero]
      · exact h2 _ (by simp only [chainDown]; omega)
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · have := hA s
      simp only [aviIter, bellman_lossChain, aviError, h0 s (by omega),
        h0 (chainDown s) (by simp only [chainDown]; omega),
        show (s : ℕ) ≠ n + 1 by omega, show (s : ℕ) + 1 ≠ n + 1 by omega, ↓reduceIte,
        mul_zero, add_zero]
      exact max_eq_right (by nlinarith)
    · have := hA (n + 1)
      simp only [aviIter, bellman_lossChain, aviError, h0 s (by omega),
        h1 (chainDown s) (by simp only [chainDown]; omega), hs, ↓reduceIte, hS, mul_zero,
        add_zero]
      rw [max_eq_right (by nlinarith [hA n])]
      ring
    · have hs' : s.val = n := by omega
      simp only [aviIter, bellman_lossChain, aviError, h1 s hs', hdown s hs', hs', hS,
        show n ≠ n + 1 by omega, ↓reduceIte]
      rw [max_eq_left (by nlinarith)]
      ring

omit hγ1 in
-- At the step `n`, "stay" and "move" have the same value in the state `n`.
private theorem qValue_move_le_aviIter (hc : 0 ≤ c) {n : ℕ} {s : Fin (N + 1)} (hs : s.val = n) :
    qValue (lossChain γ c N) γ (aviIter γ c N n) s false ≤
      qValue (lossChain γ c N) γ (aviIter γ c N n) s true := by
  obtain ⟨-, h1, h2⟩ := aviIter_spec hγ0 hc (N := N) n
  have hdown : aviIter γ c N n (chainDown s) = -accumError γ c n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [chainDown_of_val_eq_zero hs, h1 s hs, accumError_zero, neg_zero]
    · exact h2 _ (by simp only [chainDown]; omega)
  rw [qValue_move, qValue_stay, hdown, h1 s hs, hs]
  linarith

-- `x` truncated to `[-ε, ε]`.
private noncomputable def clip (ε x : ℝ) : ℝ := max (-ε) (min ε x)

omit hγ0 hγ1 in
private theorem abs_clip_le {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : |clip ε x| ≤ ε := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit hγ0 hγ1 in
private theorem abs_sub_clip_le {ε : ℝ} (hε : 0 ≤ ε) {x b : ℝ} (hx : |x| ≤ b) :
    |x - clip ε x| ≤ max 0 (b - ε) := by
  unfold clip
  rw [abs_le] at hx
  have h0 := le_max_left 0 (b - ε)
  have h1 := le_max_right 0 (b - ε)
  rcases le_total ε x with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right h]
    rcases le_total (-ε) x with h' | h'
    · rw [max_eq_right h', sub_self, abs_zero]
      exact h0
    · rw [max_eq_left h', abs_of_nonpos (by linarith)]
      linarith

-- The periodic run: the steps `1, …, N` of each period use `aviError`, the other steps shrink
-- the estimate towards `0` by at most `c` in each state.
private noncomputable def aviRun (γ c : ℝ) (N P : ℕ) : ℕ → Fin (N + 1) → ℝ
  | 0 => 0
  | n + 1 => fun s =>
    bellman (lossChain γ c N) γ (aviRun γ c N P n) s +
      if 1 ≤ (n + 1) % P ∧ (n + 1) % P ≤ N then aviError c N ((n + 1) % P) s
      else -clip c (bellman (lossChain γ c N) γ (aviRun γ c N P n) s)

omit hγ0 hγ1 in
-- One step of the run.
private theorem aviRun_succ (P n : ℕ) : aviRun γ c N P (n + 1) = fun s =>
    bellman (lossChain γ c N) γ (aviRun γ c N P n) s +
      if 1 ≤ (n + 1) % P ∧ (n + 1) % P ≤ N then aviError c N ((n + 1) % P) s
      else -clip c (bellman (lossChain γ c N) γ (aviRun γ c N P n) s) := rfl

omit hγ0 hγ1 in
-- Each step of the run has error at most `c`.
private theorem dist_aviRun_le (hc : 0 ≤ c) (P n : ℕ) :
    dist (bellman (lossChain γ c N) γ (aviRun γ c N P n)) (aviRun γ c N P (n + 1)) ≤ c := by
  refine (dist_pi_le_iff hc).2 fun s => ?_
  simp only [aviRun, Real.dist_eq, sub_add_cancel_left, abs_neg]
  split_ifs
  · exact abs_aviError_le hc _ s
  · rw [abs_neg]
    exact abs_clip_le hc _

-- The period of the run: `N` steps with errors and enough steps to come back to `0`.
private noncomputable def aviPeriod (γ c : ℝ) (N : ℕ) : ℕ :=
  N + 1 + ⌈accumError γ c N / c⌉₊

-- In each period the run starts at `0` and repeats `aviIter` for `N` steps.
private theorem aviRun_eq (hc : 0 ≤ c) (m : ℕ) :
    aviRun γ c N (aviPeriod γ c N) (m * aviPeriod γ c N) = 0 ∧
      ∀ j ≤ N, aviRun γ c N (aviPeriod γ c N) (m * aviPeriod γ c N + j) = aviIter γ c N j := by
  set P := aviPeriod γ c N with hPdef
  set K := ⌈accumError γ c N / c⌉₊ with hK
  have hPK : P = N + 1 + K := rfl
  have hM := lossChain_stochastic γ c N
  have hT0 : bellman (lossChain γ c N) γ 0 = 0 := by
    have := bellman_optimalValue hM hγ0 hγ1
    rwa [optimalValue_lossChain hγ0 hγ1 hc] at this
  -- from the start of a period, the steps `1, …, N` repeat `aviIter`
  have hbuild : ∀ m, aviRun γ c N P (m * P) = 0 →
      ∀ j ≤ N, aviRun γ c N P (m * P + j) = aviIter γ c N j := by
    intro m hm j hj
    induction j with
    | zero => simpa [aviIter] using hm
    | succ j ihj =>
      funext s
      have hmod : (m * P + j + 1) % P = j + 1 := by
        rw [add_assoc, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
      rw [show m * P + (j + 1) = m * P + j + 1 by ring, aviRun_succ]
      simp only [hmod, ihj (by omega), aviIter, show 1 ≤ j + 1 ∧ j + 1 ≤ N from ⟨by omega, hj⟩,
        and_self, ↓reduceIte]
  -- the error accumulated in a period disappears after `K + 1` more steps
  have hKc : accumError γ c N - (K + 1) * c ≤ 0 := by
    rcases hc.lt_or_eq with hc' | hc'
    · have := Nat.le_ceil (accumError γ c N / c)
      rw [← hK, div_le_iff₀ hc'] at this
      nlinarith
    · simp [← hc', accumError]
  have hstart : ∀ m, aviRun γ c N P (m * P) = 0 := by
    intro m
    induction m with
    | zero => simp [aviRun]
    | succ m ihm =>
      have hbound : ∀ i ≤ K + 1, ∀ s,
          |aviRun γ c N P (m * P + N + i) s| ≤ max 0 (accumError γ c N - i * c) := by
        intro i
        induction i with
        | zero =>
          intro _ s
          rw [Nat.add_zero, hbuild m ihm N le_rfl]
          have h := dist_optimalValue_approximateValueIteration_le hM hγ0 hγ1
            (V := aviIter γ c N) (ε := c) (fun n => by
              refine (dist_pi_le_iff hc).2 fun s => ?_
              simp only [aviIter, Real.dist_eq, sub_add_cancel_left, abs_neg]
              exact abs_aviError_le hc _ s) N
          rw [optimalValue_lossChain hγ0 hγ1 hc, show aviIter γ c N 0 = 0 from rfl, dist_self,
            mul_zero, zero_add, ← accumError_eq hγ1] at h
          have h' := (dist_le_pi_dist 0 (aviIter γ c N N) s).trans h
          rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at h'
          rw [Nat.cast_zero, zero_mul, sub_zero]
          exact le_max_of_le_right h'
        | succ i ihi =>
          intro hi s
          have hmod : ¬ (1 ≤ (m * P + N + i + 1) % P ∧ (m * P + N + i + 1) % P ≤ N) := by
            rintro ⟨h1, h2⟩
            rcases Nat.lt_or_ge (N + i + 1) P with h | h
            · rw [show m * P + N + i + 1 = m * P + (N + i + 1) by ring, Nat.mul_add_mod',
                Nat.mod_eq_of_lt h] at h2
              omega
            · rw [show m * P + N + i + 1 = (m + 1) * P by rw [add_mul, one_mul]; omega,
                Nat.mul_mod_left] at h1
              omega
          have hTb : |bellman (lossChain γ c N) γ (aviRun γ c N P (m * P + N + i)) s| ≤
              max 0 (accumError γ c N - i * c) := by
            have := abs_bellman_sub_le hM hγ0 (V := aviRun γ c N P (m * P + N + i)) (W := 0)
              (fun s => by rw [Pi.zero_apply, sub_zero]; exact ihi (by omega) s) s
            rw [hT0, Pi.zero_apply, sub_zero] at this
            exact this.trans (mul_le_of_le_one_left (le_max_left _ _) hγ1.le)
          rw [show m * P + N + (i + 1) = m * P + N + i + 1 by ring, aviRun_succ]
          simp only [hmod, ↓reduceIte, ← sub_eq_add_neg]
          refine (abs_sub_clip_le hc hTb).trans (max_le (le_max_left _ _) ?_)
          push_cast
          rcases le_total 0 (accumError γ c N - i * c) with h | h
          · rw [max_eq_right h]
            exact le_max_of_le_right (by linarith)
          · rw [max_eq_left h]
            exact le_max_of_le_left (by linarith)
      funext s
      have h := hbound (K + 1) le_rfl s
      rw [max_eq_left (by push_cast; linarith), abs_nonpos_iff] at h
      rw [Pi.zero_apply, ← h]
      congr 2
      rw [hPK]
      ring
  exact ⟨hstart m, hbuild m (hstart m)⟩

/-! ### Approximate policy iteration -/

-- The policy that stays in the state `n` and moves elsewhere.
private def apiPolicy (N n : ℕ) (s : Fin (N + 1)) : Bool := decide (s.val = n)

-- The value of `apiPolicy N n`.
private noncomputable def apiValue (γ c : ℝ) (N n : ℕ) (s : Fin (N + 1)) : ℝ :=
  if s.val < n then 0 else γ ^ (s.val - n) * (-(2 * γ * accumError γ c n) / (1 - γ))

private theorem policyValue_apiPolicy (n : ℕ) :
    policyValue (lossChain γ c N) γ (lossChain_stochastic γ c N) hγ0 hγ1 (apiPolicy N n) =
      apiValue γ c N n := by
  refine (eq_policyValue_of_policyBellman_eq _ hγ0 hγ1 _ (funext fun s => ?_)).symm
  have h1 : (1 : ℝ) - γ ≠ 0 := by linarith
  simp only [policyBellman, apiPolicy]
  by_cases hs : s.val = n
  · rw [decide_eq_true hs, qValue_stay]
    simp only [apiValue, hs, lt_irrefl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
    field_simp
    ring
  · rw [decide_eq_false hs, qValue_move]
    rcases Nat.lt_or_gt_of_ne hs with h | h
    · simp only [apiValue, chainDown, h, show s.val - 1 < n by omega, ↓reduceIte, mul_zero]
    · simp only [apiValue, chainDown, show ¬ s.val < n by omega, show ¬ s.val - 1 < n by omega,
        ↓reduceIte]
      rw [show s.val - n = (s.val - 1 - n) + 1 by omega, pow_succ]
      ring

-- Without errors, "move" is greedy for the value of `apiPolicy N j` in every state.
private theorem stay_le_move_apiValue (hc : 0 ≤ c) (j : ℕ) (s : Fin (N + 1)) :
    -(2 * γ * accumError γ c s) + γ * apiValue γ c N j s ≤ γ * apiValue γ c N j (chainDown s) := by
  have h1 : (1 : ℝ) - γ ≠ 0 := by linarith
  have hA := accumError_nonneg hγ0 hc
  set v := -(2 * γ * accumError γ c j) / (1 - γ) with hvdef
  have hv : v * (1 - γ) = -(2 * γ * accumError γ c j) := by rw [hvdef]; field_simp
  have hv0 : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith [hA j]) (by linarith)
  rcases Nat.lt_trichotomy s.val j with h | h | h
  · simp only [apiValue, chainDown, h, show s.val - 1 < j by omega, ↓reduceIte, mul_zero,
      add_zero]
    nlinarith [hA s]
  · rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      rw [chainDown_of_val_eq_zero h]
      simp only [apiValue, h, accumError_zero]
      simp
    · simp only [apiValue, chainDown, h, lt_irrefl, show j - 1 < j by omega, ↓reduceIte,
        Nat.sub_self, pow_zero, one_mul, mul_zero, ← hvdef]
      nlinarith [hA j]
  · obtain ⟨m, hm⟩ : ∃ m, s.val - j = m + 1 := ⟨s.val - j - 1, by omega⟩
    have hkey := pow_mul_accumError_le hγ0 hc (m + 1) j
    rw [show m + 1 + j = s.val by omega] at hkey
    simp only [apiValue, chainDown, show ¬ s.val < j by omega, show ¬ s.val - 1 < j by omega,
      ↓reduceIte, hm, show s.val - 1 - j = m by omega, ← hvdef]
    have e : γ * (γ ^ m * v) - (-(2 * γ * accumError γ c s) + γ * (γ ^ (m + 1) * v)) =
        2 * γ * (accumError γ c s - γ ^ (m + 1) * accumError γ c j) := by
      rw [pow_succ]
      linear_combination (γ * γ ^ m) * hv
    nlinarith

-- The errors of policy iteration at the step `k`: `+c` at the state `k + 1` and `-c` at the
-- state `k`, for `k < N`.
private noncomputable def apiError (c : ℝ) (N k : ℕ) (s : Fin (N + 1)) : ℝ :=
  if k < N then (if s.val = k + 1 then c else if s.val = k then -c else 0) else 0

omit hγ0 hγ1 in
private theorem abs_apiError_le (hc : 0 ≤ c) (k : ℕ) (s : Fin (N + 1)) :
    |apiError c N k s| ≤ c := by
  unfold apiError
  split_ifs <;> simp [abs_of_nonneg hc, hc]

omit hγ0 hγ1 in
-- Away from the state `k + 1`, "move" does not decrease the error.
private theorem apiError_le_chainDown (hc : 0 ≤ c) {k : ℕ} {s : Fin (N + 1)}
    (hs : k < N → s.val ≠ k + 1) : apiError c N k s ≤ apiError c N k (chainDown s) := by
  by_cases hk : k < N
  · have hs' := hs hk
    simp only [apiError, hk, ↓reduceIte, chainDown, hs']
    by_cases h1 : s.val = k
    · simp only [h1, ↓reduceIte, show k - 1 ≠ k + 1 by omega]
      split_ifs <;> linarith
    · by_cases h3 : s.val - 1 = k + 1
      · simp only [h1, h3, ↓reduceIte]
        linarith
      · simp only [h1, h3, show s.val - 1 ≠ k by omega, ↓reduceIte, le_refl]
  · simp [apiError, hk]

-- At the state `k + 1`, "stay" and "move" have the same value for the estimate of policy
-- iteration.
private theorem move_le_stay_api {k : ℕ} (hk : k < N) {s : Fin (N + 1)}
    (hs : s.val = k + 1) :
    γ * (apiValue γ c N k (chainDown s) + apiError c N k (chainDown s)) ≤
      -(2 * γ * accumError γ c s) + γ * (apiValue γ c N k s + apiError c N k s) := by
  have h1 : (1 : ℝ) - γ ≠ 0 := by linarith
  set v := -(2 * γ * accumError γ c k) / (1 - γ) with hvdef
  have hv : v * (1 - γ) = -(2 * γ * accumError γ c k) := by rw [hvdef]; field_simp
  simp only [apiValue, apiError, chainDown, hs, hk, show ¬ k + 1 < k by omega, lt_irrefl,
    show k + 1 - 1 = k by omega, show k ≠ k + 1 by omega, ↓reduceIte, Nat.sub_self,
    show k + 1 - k = 1 by omega, pow_zero, pow_one, one_mul, ← hvdef, accumError_succ]
  nlinarith

/-- **The loss bounds of approximate value and policy iteration are tight.** Let
$0 \le \gamma < 1$, $\varepsilon \ge 0$ and $N$ a natural number, and let
$a_n = \varepsilon (1 + \gamma + \dots + \gamma^{n-1}) = \varepsilon (1 - \gamma^n)/(1 - \gamma)$.
Consider the deterministic decision process with the states $0, 1, \dots, N$ and two actions: in
the state $i$, "stay" keeps the state with reward $r_i = -2 \gamma a_i$, and "move" goes to the
state $i - 1$ (the state $0$ to itself) with reward $0$. A policy $\pi$ chooses an action in
every state, and its value $V^\pi(i)$ is the sum over $t = 0, 1, \dots$ of $\gamma^t$ times the
reward received at the time $t$ when $\pi$ is followed from the state $i$; $V^*(i)$ is the largest
value of a policy at $i$.
The Bellman operator maps a function $V$ on the states to
$TV(i) = \max(r_i + \gamma V(i), \gamma V(i - 1))$, with $V(0 - 1) = V(0)$; a policy is greedy for
$V$ when its action attains this maximum in every state; and $\|V\| = \max_i |V(i)|$. Then
$V^* = 0$, and:

1. (approximate value iteration) there are functions $V_0 = V^*, V_1, V_2, \dots$ with
   $\|V_{k+1} - T V_k\| \le \varepsilon$, policies $\pi_k$ greedy for $V_k$, for every $k$, and an
   integer $P > N$, such that the loss $\|V^* - V^{\pi_n}\|$ equals
   $\frac{2\gamma}{1-\gamma} \bigl(\gamma^n \|V^* - V_0\| + (1 - \gamma^n)
   \frac{\varepsilon}{1-\gamma}\bigr)$ for every $n \le N$, and equals
   $2 \gamma \varepsilon (1 - \gamma^m)/(1 - \gamma)^2$ for every $n$ whose remainder $m$ modulo
   $P$ is at most $N$;
2. (approximate policy iteration) there are policies $\mu_0, \mu_1, \dots$ with
   $V^{\mu_0} = V^*$ and functions $J_k$ with $|J_k(i) - V^{\mu_k}(i)| \le \varepsilon$ and
   $\mu_{k+1}$ greedy for $J_k$, for every $k$ and $i$, such that the loss
   $\|V^* - V^{\mu_n}\|$ equals $2 \gamma \varepsilon (1 - \gamma^m)/(1 - \gamma)^2$ for every
   $n$, where $m$ is the remainder of $n$ modulo $N + 1$.

The first expression in item 1 is the bound on the loss of a greedy policy after $n$ steps of
approximate value iteration. In both runs the loss is $2 \gamma \varepsilon (1 - \gamma^N) /
(1 - \gamma)^2$ at infinitely many steps, a value that tends to $2 \gamma \varepsilon /
(1 - \gamma)^2$ as $N$ grows.

Source: B. Scherrer and B. Lesner, *On the Use of Non-Stationary Policies for Stationary
Infinite-Horizon Markov Decision Processes*, Advances in Neural Information Processing Systems 25,
2012, Section 3, Example 1 (arXiv:1211.6898): the same process and errors on infinitely many
states, for approximate value iteration from $V^*$, with greedy policies whose loss in the
state $n$ at the step $n$ is the value of item 1. The finite chain, the equalities with the bound,
the periodic runs and the losses of item 2 are derived here. According to that paper, D. P.
Bertsekas and J. N. Tsitsiklis, *Neuro-Dynamic Programming*, Athena Scientific, 1996, Example 6.4
(not read; unverified), shows on this process that the bound for approximate policy iteration is
reached. -/
theorem lossChain_loss_eq (hc : 0 ≤ c) (N : ℕ) :
    let M := lossChain γ c N
    let hM : M.Stochastic := lossChain_stochastic γ c N
    let Vs := optimalValue M γ hM hγ0 hγ1
    Vs = 0 ∧
    (∃ (P : ℕ) (V : ℕ → Fin (N + 1) → ℝ) (π : ℕ → Fin (N + 1) → Bool), N < P ∧ V 0 = Vs ∧
      (∀ k, dist (bellman M γ (V k)) (V (k + 1)) ≤ c) ∧
      (∀ k, policyBellman M γ (π k) (V k) = bellman M γ (V k)) ∧
      (∀ n ≤ N, dist Vs (policyValue M γ hM hγ0 hγ1 (π n)) =
        2 * γ / (1 - γ) * (γ ^ n * dist Vs (V 0) + (1 - γ ^ n) * (c / (1 - γ)))) ∧
      ∀ n, n % P ≤ N → dist Vs (policyValue M γ hM hγ0 hγ1 (π n)) =
        2 * γ * c * (1 - γ ^ (n % P)) / (1 - γ) ^ 2) ∧
    (∃ (μ : ℕ → Fin (N + 1) → Bool) (J : ℕ → Fin (N + 1) → ℝ),
      policyValue M γ hM hγ0 hγ1 (μ 0) = Vs ∧
      (∀ k s, |J k s - policyValue M γ hM hγ0 hγ1 (μ k) s| ≤ c) ∧
      (∀ k, policyBellman M γ (μ (k + 1)) (J k) = bellman M γ (J k)) ∧
      ∀ n, dist Vs (policyValue M γ hM hγ0 hγ1 (μ n)) =
        2 * γ * c * (1 - γ ^ (n % (N + 1))) / (1 - γ) ^ 2) := by
  intro M hM Vs
  have hVs : Vs = 0 := optimalValue_lossChain hγ0 hγ1 hc
  have h1γ : 0 < 1 - γ := by linarith
  have hvalue : ∀ n : ℕ, 2 * γ * accumError γ c n / (1 - γ) =
      2 * γ * c * (1 - γ ^ n) / (1 - γ) ^ 2 := fun n => by
    rw [accumError_eq hγ1]
    field_simp
  refine ⟨hVs, ?_, ?_⟩
  · -- approximate value iteration
    set P := aviPeriod γ c N
    have hP : N < P := by simp only [P, aviPeriod]; omega
    set V := aviRun γ c N P
    set π : ℕ → Fin (N + 1) → Bool := fun n s =>
      if n % P ≤ N ∧ s.val = n % P then true else greedy M γ (V n) s
    have hstep : ∀ k, dist (bellman M γ (V k)) (V (k + 1)) ≤ c := dist_aviRun_le hc P
    have hgreedy : ∀ k, policyBellman M γ (π k) (V k) = bellman M γ (V k) := by
      intro k
      refine policyBellman_eq_bellman_of_le fun s a => ?_
      by_cases h : k % P ≤ N ∧ s.val = k % P
      · simp only [π, h, and_self, ↓reduceIte]
        cases a
        · have hV : V k = aviIter γ c N (k % P) := by
            have := (aviRun_eq hγ0 hγ1 hc (k / P)).2 (k % P) h.1
            rwa [Nat.div_add_mod'] at this
          rw [hV]
          exact qValue_move_le_aviIter hγ0 hc h.2
        · exact le_rfl
      · simp only [π, h, ↓reduceIte]
        rw [qValue_greedy]
        exact le_sup' _ (mem_univ a)
    -- the loss at a step whose remainder is at most `N`
    have hloss : ∀ n, n % P ≤ N → dist Vs (policyValue M γ hM hγ0 hγ1 (π n)) =
        2 * γ * c * (1 - γ ^ (n % P)) / (1 - γ) ^ 2 := by
      intro n hn
      set m := n / P
      set j := n % P
      have hnj : n = m * P + j := (Nat.div_add_mod' n P).symm
      apply le_antisymm
      · -- the general loss bound, for the run from the start `m P` of the period
        have h := dist_optimalValue_policyValue_approximateValueIteration_le hM hγ0 hγ1
          (V := fun i => V (m * P + i)) (π := fun i => π (m * P + i)) (ε := c)
          (fun i => hstep (m * P + i)) (fun i => hgreedy (m * P + i)) j
        simp only [← hnj, Nat.add_zero] at h
        rw [show (V (m * P)) = 0 from (aviRun_eq hγ0 hγ1 hc m).1, ← hVs, dist_self, mul_zero,
          zero_add] at h
        refine h.trans (le_of_eq ?_)
        field_simp
      · rw [← hvalue]
        have := le_dist_of_stay hγ0 hγ1 hc (π := π n) (s := ⟨j, by omega⟩)
          (by simp [π, j, hn])
        simpa using this
    refine ⟨P, V, π, hP, by rw [hVs]; rfl, hstep, hgreedy, fun n hn => ?_, hloss⟩
    rw [hloss n (by rwa [Nat.mod_eq_of_lt (by omega)]), Nat.mod_eq_of_lt (by omega),
      show V 0 = 0 from rfl, hVs, dist_self, mul_zero, zero_add]
    field_simp
  · -- approximate policy iteration
    set μ : ℕ → Fin (N + 1) → Bool := fun n => apiPolicy N (n % (N + 1))
    set J : ℕ → Fin (N + 1) → ℝ := fun k s =>
      apiValue γ c N (k % (N + 1)) s + apiError c N (k % (N + 1)) s
    have hval : ∀ n, policyValue M γ hM hγ0 hγ1 (μ n) = apiValue γ c N (n % (N + 1)) :=
      fun n => policyValue_apiPolicy hγ0 hγ1 _
    refine ⟨μ, J, ?_, fun k s => ?_, fun k => ?_, fun n => ?_⟩
    · rw [hval, hVs]
      funext s
      simp [apiValue, accumError_zero]
    · rw [hval]
      simp only [J, add_sub_cancel_left]
      exact abs_apiError_le hc _ s
    · refine policyBellman_eq_bellman_of_le fun s a => ?_
      set j := k % (N + 1)
      have hj : j < N + 1 := Nat.mod_lt _ (by omega)
      have hk : k = (N + 1) * (k / (N + 1)) + j := (Nat.div_add_mod k (N + 1)).symm
      -- the next remainder
      have hnext : j < N → (k + 1) % (N + 1) = j + 1 := fun h => by
        rw [hk, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hnext' : j = N → (k + 1) % (N + 1) = 0 := fun h => by
        have e : k + 1 = (N + 1) * (k / (N + 1) + 1) := by
          nth_rewrite 1 [hk]
          rw [h]
          ring
        rw [e, Nat.mul_mod_right]
      cases a
      · -- "move" is never better than the policy's action
        by_cases hs : s.val = (k + 1) % (N + 1)
        · simp only [μ, apiPolicy, decide_eq_true hs, qValue_move, qValue_stay, J]
          rcases Nat.lt_or_ge j N with h | h
          · rw [hnext h] at hs
            exact move_le_stay_api hγ0 hγ1 h hs
          · rw [hnext' (by omega)] at hs
            rw [chainDown_of_val_eq_zero hs]
            simp [hs, accumError_zero]
        · simp only [μ, apiPolicy, decide_eq_false hs, le_refl]
      · -- "stay" is never better than the policy's action
        by_cases hs : s.val = (k + 1) % (N + 1)
        · simp only [μ, apiPolicy, decide_eq_true hs, le_refl]
        · simp only [μ, apiPolicy, decide_eq_false hs, qValue_move, qValue_stay, J]
          have hD := stay_le_move_apiValue hγ0 hγ1 hc j s
          have hE := apiError_le_chainDown hc (k := j) (s := s)
            (fun h => by rw [← hnext h]; exact hs)
          nlinarith
    · -- the loss
      rw [hval, hVs, ← hvalue]
      set j := n % (N + 1)
      have hj : j < N + 1 := Nat.mod_lt _ (by omega)
      apply le_antisymm
      · refine (dist_pi_le_iff (by positivity [accumError_nonneg hγ0 hc j])).2 fun s => ?_
        have hA := accumError_nonneg hγ0 hc j
        simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, apiValue]
        split_ifs
        · simp only [abs_zero]
          positivity
        · rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 _), abs_div, abs_neg,
            abs_of_nonneg (by positivity), abs_of_pos h1γ]
          exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hγ0 hγ1.le)
      · have h := le_dist_of_stay hγ0 hγ1 hc (π := apiPolicy N j) (s := ⟨j, hj⟩)
          (by simp [apiPolicy])
        rw [policyValue_apiPolicy hγ0 hγ1, optimalValue_lossChain hγ0 hγ1 hc] at h
        simpa using h

end Cslib.Algorithms.Lean.MarkovDecision
