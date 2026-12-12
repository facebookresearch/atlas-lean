/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EntropyResponseAtomRecovery
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real Set

example (S : Finset ℝ) (pos : ∀ x ∈ S, 0 ≤ x) (p q : ℝ → ℝ)
    (mom : ∀ j ≤ 2, (∑ x ∈ S, p x*x^j) = ∑ x ∈ S, q x*x^j)
    (x : ℝ) (hx : x ∈ S) (ne : p x ≠ q x) :
    let h := fun t x : ℝ => (1+t*x)^2
    let m := fun (w : ℝ → ℝ) t => ∑ y ∈ S, w y*h t y
    let E := fun w t => (∑ y ∈ S, w y*h t y*log (h t y))-m w t*log (m w t)
    ∃ t ∈ Ioo (1:ℝ) 2, E p t ≠ E q t := by
  dsimp only; by_contra! eq
  have all := (entropy_response_atom_recovery S p q 1 2 (by norm_num)
    (fun y hy t ht => by nlinarith only [mul_nonneg (by linarith only [ht.1] : 0 ≤ t) (pos y hy)])
    mom).mp eq
  exact ne (all x hx)
