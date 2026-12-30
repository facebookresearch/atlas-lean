/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Weights
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a slot cost bound to uninterrupted item chains

Use functions on natural positions, inspecting only the positions below the chain
length. Displacement counts the unused slots before a guard job.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Finset

/-- Adjacent positions below `n` use strictly increasing slots. -/
def Steps (n : ℕ) (g : ℕ → ℕ) := ∀ k, k + 1 < n → g k < g (k + 1)

/-- Number of guard jobs for `P` cuts and bin length `B`. -/
def guardSize (P B : ℕ) := (P + 1) * (B - 2) + 2

/-- Number of slots for the guard and its `P` planned omissions. -/
def horizon (P B : ℕ) := guardSize P B + P

/-- Displacement of the job before the zero-based cut `i`. -/
def before (B : ℕ) (g : ℕ → ℕ) (i : ℕ) := g (mark B i) - mark B i

/-- Displacement of the job following the zero-based cut `i`. -/
def after (B : ℕ) (g : ℕ → ℕ) (i : ℕ) := g (mark B i + 1) - (mark B i + 1)

variable {n i j P B S T W L U : ℕ} {g : ℕ → ℕ}

/-- If slot numbers increase strictly at adjacent positions below `n` and `i ≤ j < n`,
the slot difference is at least `j - i`. Apply `monotoneOn_of_le_add_one` to the displacement. -/
theorem Steps.distance (h : Steps n g) (hij : i ≤ j) (hj : j < n) :
    g i + j ≤ g j + i := by
  have hm : MonotoneOn (fun k : ℕ => (g k : ℤ) - k) (Set.Iio n) := by
    apply monotoneOn_of_le_add_one Set.ordConnected_Iio
    intro k _ _ hk
    have := h k hk
    omega
  have hd : (g i : ℤ) - i ≤ (g j : ℤ) - j := hm (hij.trans_lt hj) hj hij
  omega

/-- If slots increase strictly at adjacent positions below `n`, each job at position
`i < n` runs in slot `i` or later. This is `StrictMonoOn.Iic_id_le` at the endpoint. -/
theorem Steps.early (h : Steps n g) (hi : i < n) : i ≤ g i := by
  have hs : StrictMonoOn g (Set.Iic i) :=
    strictMonoOn_Iic_of_lt_succ fun k hk => h k ((Nat.succ_le_of_lt hk).trans_lt hi)
  exact hs.Iic_id_le i le_rfl

/-- Both guard jobs around each of the `P` cuts lie inside the guard. -/
theorem mark_lt (B : ℕ) (hi : i < P) : mark B i + 1 < guardSize P B := by
  unfold mark guardSize
  have := Nat.mul_le_mul_right (B - 2) (show i + 1 ≤ P + 1 by omega)
  omega

/-- The displacements on either side of the marks of a guard scheduled within
the horizon form ordered pauses in `[0,P)` for `B ≥ 3`. -/
theorem Steps.pauses (h : Steps (guardSize P B) g) (hb : 3 ≤ B)
    (ht : ∀ k < guardSize P B, g k < horizon P B) :
    Pauses P (before B g) (after B g) := by
  constructor
  · intro i hi
    have := h _ (mark_lt B hi)
    unfold before after
    omega
  · intro i hi
    have hm := mark_lt B hi
    have he := ht (guardSize P B - 1) (by omega)
    have := h.distance (show mark B i + 1 ≤ guardSize P B - 1 by omega) (by omega)
    unfold horizon at he
    unfold after
    omega
  · intro i hi
    have hm : mark B i + 1 ≤ mark B (i + 1) := by
      unfold mark
      rw [Nat.succ_mul (i + 1)]
      omega
    have := h.distance hm (by have := mark_lt B hi; omega)
    unfold before after
    omega

variable {α : Type*} [Fintype α] {a : α → ℕ} {x : α → ℕ → ℕ}

/-- Sum a function of weight and slot over the guard and all item positions. -/
def tally (P B W : ℕ) (a : α → ℕ) (g : ℕ → ℕ) (x : α → ℕ → ℕ)
    (f : ℕ → ℕ → ℕ) :=
  (∑ k ∈ range (guardSize P B), f (guardWeight P B W k) (g k)) +
    ∑ j, ∑ k ∈ range (a j), f (itemWeight P W (a j) k) (x j k)

/-- Total reward for displacement increases across marked positions. -/
def reward (P B : ℕ) (g : ℕ → ℕ) :=
  ∑ i ∈ range P, (after B g i - before B g i) * prize P i

/-- When guard and item chains respect their order, item lengths are positive
and the baseline exceeds the deviation, their cost plus discounts is the baseline
cost plus the penalty times the sum of item spans. -/
theorem tally_cost (hg : Steps (guardSize P B) g) (hx : ∀ j, Steps (a j) (x j))
    (ha : ∀ j, 0 < a j) (hw : deviation P < W) :
    tally P B W a g x (fun w t => w * (t + 1)) + (budget P P + reward P B g) =
      W * tally P B W a g x (fun _ t => t + 1) +
        penalty P * ∑ j, (x j (a j - 1) - x j 0) := by
  have hd : budget P P + reward P B g =
      ∑ i ∈ range P, (g (mark B i + 1) - g (mark B i)) * prize P i := by
    unfold budget reward
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hm := mark_lt B (mem_range.mp hi)
    have := hg _ hm
    have := hg.early (show mark B i < guardSize P B by omega)
    rw [← one_add_mul]
    unfold before after
    congr 1
    omega
  have he := guard_cost g hw (fun _ hi => mark_lt B hi) (fun _ hi => hg _ (mark_lt B hi))
  have hj := fun j => item_cost (x j) hw (ha j) (by
    have := (hx j).distance (Nat.zero_le (a j - 1)) (by have := ha j; omega)
    omega)
  unfold tally
  dsimp only
  rw [hd, add_right_comm, he, mul_add, add_assoc, mul_sum (univ : Finset α) _ W,
    mul_sum _ _ (penalty P),
    ← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => hj j)

/-- Suppose the guard and each positive-length item run in order and their unweighted
cost is `U > 0`. For any span allowance `L`, meeting the threshold is equivalent to
covering the span penalty and the budget by the reward and the allowed span penalty. -/
theorem cost_iff (hg : Steps (guardSize P B) g) (hx : ∀ j, Steps (a j) (x j))
    (ha : ∀ j, 0 < a j) (hu : 0 < U) (L : ℕ)
    (hc : tally P B (baseline P U L) a g x (fun _ t => t + 1) = U) :
    tally P B (baseline P U L) a g x (fun w t => w * (t + 1)) ≤ threshold P U L ↔
      penalty P * (∑ j, (x j (a j - 1) - x j 0)) + budget P P ≤
        penalty P * L + reward P B g := by
  have he := tally_cost hg hx ha (deviation_lt_baseline P U L)
  rw [hc] at he
  have := threshold_add hu P L
  omega

/-- Ordered pauses and positive item chains meeting the span inequality at their
minimal total span force each chain to be contiguous and the reward to reach at least
the full budget. -/
theorem force_contiguous (hp : Pauses P (before B g) (after B g))
    (hx : ∀ j, Steps (a j) (x j)) (ha : ∀ j, 0 < a j)
    (hc : penalty P * (∑ j, (x j (a j - 1) - x j 0)) + budget P P ≤
      penalty P * (∑ j, (a j - 1)) + reward P B g) :
    (∀ j k, k < a j → x j k = x j 0 + k) ∧ budget P P ≤ reward P B g := by
  have hl (j : α) (_ : j ∈ univ) : a j - 1 ≤ x j (a j - 1) - x j 0 := by
    have := ha j
    have := (hx j).distance (Nat.zero_le (a j - 1)) (by omega)
    omega
  have he := sum_le_sum hl
  have heq := he.eq_or_lt.resolve_right (by
    intro hlt
    have hm := Nat.mul_le_mul_left (penalty P) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hm
    have hr : reward P B g < penalty P := hp.reward_lt
    omega)
  rw [← heq] at hc
  refine ⟨?_, by omega⟩
  intro j k hk
  have := (sum_eq_sum_iff_of_le hl).mp heq j (mem_univ j)
  have := (hx j).distance (Nat.zero_le _) hk
  have := (hx j).distance (show k ≤ a j - 1 by omega) (by omega)
  omega

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
