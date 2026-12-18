/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Hash.SecondPreimageCounting
import Mathlib.Tactic.Linarith

/-!
# Tests for `CSLibExt.Crypto.Hash.SecondPreimageCounting`

* With identity digests every input lacks a second preimage, so the first bound, `1` without
  compression, is attained.
* With constant digests every inverter succeeds, so at input length `3` the second bound forces
  every such finder to have advantage at least `7/16`.
-/

namespace CSLibExtTest.Crypto.Hash.SecondPreimageCounting

open Cslib.Crypto.Framework Cslib.Probability.PMF Finset

local notation "Bits[" n "]" => (Fin n → Bool)

example : ((univ.filter fun x : Bits[2] => ∀ x', (id x' : Bits[2]) = id x → x' = x).card : ℝ) /
    2 ^ 2 = 2 ^ 2 / 2 ^ 2 := by
  simp
  norm_num

example (inv : ℕ × List Bool × List Bool → List Bool) (k : ℕ) :
    7 / 16 ≤ collAdvantage (K := Unit) ⟨PMF.pure (), fun _ (_ : Bits[3]) (_ : Fin 0) => true⟩
      ⟨uniformOfFintype (Bits[3] × Bits[k]), fun _ p =>
        (p.1, fun i => (inv (3, [], List.ofFn p.2)).getD i.val false)⟩ := by
  have h := (secondPreimage_counting_and_inversion (out := fun _ => 0)
    (fun _ _ _ => true) 3).2 inv k
  have hinv : invertGame (fun n (x : Bits[n]) => List.ofFn ((fun _ _ _ => true :
      (n : ℕ) → Bits[n] → Fin 0 → Bool) n x)) inv 3 k = PMF.pure true := by
    simp only [invertGame, List.ofFn_zero, decide_true]
    exact PMF.map_const _ _
  rw [hinv, winProb_pure] at h
  norm_num at h ⊢
  linarith

end CSLibExtTest.Crypto.Hash.SecondPreimageCounting
