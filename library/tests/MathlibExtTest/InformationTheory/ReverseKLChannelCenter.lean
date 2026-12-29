/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ReverseKLChannelCenter

open InformationTheory Real Finset

-- If every row is the same law, the normalized logarithmic pool is that law itself.
example {X : Type*} [Fintype X] [Nonempty X] (p : X → ℝ) (pp : ∀ i, 0 < p i)
    (pn : ∑ i, p i = 1) (q : X → ℝ) (q0 : ∀ i, 0 ≤ q i) (qn : ∑ i, q i = 1) :
    (∑ i, q i * log (q i / p i)) = 0 ↔ q = p := by
  have h := ((reverse_kl_channel_center (fun _ : Unit => (1 : ℝ)) (fun _ => p)
    (by simp) (by simp) (fun _ => pp) (fun _ => pn)).2.2.2 q q0 qn).2.2
  simpa [exp_log (pp _), pn] using h
