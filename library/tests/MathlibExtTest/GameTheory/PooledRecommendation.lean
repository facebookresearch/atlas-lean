/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PooledRecommendation
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.PooledRecommendation

-- Different signals have opposite unique best replies, so a constant response loses one unit.
private def p (i a : Bool) : ℝ := if i=a then 1 else 0
example : (∑ i, p i i) - (∑ i, p i false) = 1 := by norm_num [p, Fintype.sum_bool]

-- One evaluation of `localPay`: half the mass on each matching pair, reward one on a match.
example : localPay (fun i j : Bool => if i = j then (1 / 2 : ℝ) else 0)
    (fun a j : Bool => if a = j then (1 : ℝ) else 0) true true = 1 / 2 := by
  norm_num [localPay, Fintype.sum_bool]

-- Pool both signals into one label: no single response is best at both signals, so by
-- `no_loss_iff` pooling loses against the fine policy `id`.
example : (∑ i, p i (id i)) ≠ ∑ i, p i ((fun _ : Unit => false) ((fun _ : Bool => ()) i)) := by
  intro h
  have top : ∀ i a, p i a ≤ p i (id i) := by
    intro i a; cases i <;> cases a <;> norm_num [p]
  have best : ∀ f : Unit → Bool, (∑ i, p i (f ((fun _ : Bool => ()) i))) ≤
      ∑ i, p i ((fun _ : Unit => false) ((fun _ : Bool => ()) i)) := by
    intro f; cases hf : f () <;> norm_num [p, Fintype.sum_bool, hf]
  obtain ⟨f, hf⟩ := (no_loss_iff (fun _ : Bool => ()) p id (fun _ => false) top best).1 h
  cases e : f () with
  | false => have := hf true true; norm_num [p, e] at this
  | true => have := hf false false; norm_num [p, e] at this

-- `best_policies` on the same table: the loss of the optimal pooled policy is a sum of
-- nonnegative gaps.
example : ∃ (fine : Bool → Bool) (pool : Unit → Bool),
    (∑ i, p i (fine i)) - (∑ i, p i (pool ((fun _ : Bool => ()) i))) =
      ∑ i, (p i (fine i) - p i (pool ((fun _ : Bool => ()) i))) := by
  obtain ⟨fine, pool, -, -, -, -, gap⟩ := best_policies (fun _ : Bool => ()) p
  exact ⟨fine, pool, gap⟩
