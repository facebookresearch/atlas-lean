/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ErasureRepeatFeedback

open InformationTheory Finset Real

/-- The retransmission rule's view of the visibility set `s`, as in the theorem's `mask`. -/
private def mask (n : ℕ) (s : Finset (Fin n)) : List Bool := List.ofFn (fun i => decide (i ∈ s))

/-- The receiver's collected bits, as in the theorem's `decode`. -/
private def decode : List Bool → List Bool → List Bool := fun msg v =>
  List.rec (motive := fun _ : List Bool => List Bool → List Bool) (fun _ => [])
    (fun seen _ f m => if seen then m.take 1 ++ f (m.drop 1) else f m) v msg

/-- The failure probability, as in the theorem's `fail`. -/
private noncomputable def fail (n : ℕ) (msg : List Bool) (d : ℝ) : ℝ :=
  ∑ s : Finset (Fin n),
    if decode msg (mask n s) = msg then 0 else (1 - d) ^ s.card * d ^ (n - s.card)

-- A two-bit message and three fair-erasure uses fail for exactly zero or one visible uses:
-- `C(3,0)/8 + C(3,1)/8 = 1/2`.
example : fail 3 [true, false] (1 / 2) = 1 / 2 :=
  (erasure_repeat_feedback 3 [true, false] (1 / 2) ⟨by norm_num, by norm_num⟩).2.1.trans
    (by norm_num [Finset.sum_range_succ])

-- Prefix identity: with only the first use visible, the receiver holds the first bit.
example : decode [true, false] (mask 3 {0}) = [true] :=
  ((erasure_repeat_feedback 3 [true, false] (1 / 2) ⟨by norm_num, by norm_num⟩).1 {0}).trans
    (by decide)

-- Boundary case: without erasures (`d = 0`) and `k ≤ n`, the scheme never fails.
example : fail 3 [true, false] 0 = 0 :=
  (erasure_repeat_feedback 3 [true, false] 0 ⟨le_rfl, zero_le_one⟩).2.1.trans
    (by norm_num [Finset.sum_range_succ])
