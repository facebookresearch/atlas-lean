/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PrimeIntervalSampling
import Mathlib.Tactic

/-! # Prime search with padded three-bit offsets

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(4), p. 46; the exercise concerns sufficiently large inputs. These small instances test the finite identities without using the eventual density bound at an unspecified threshold.
-/

open Finset Complexity.PrimeInterval

-- For N=1 even the prime right endpoint 2 cannot be returned. For N=5 the left endpoint
-- is prime; offset 6 would also give a prime (11), but is padding and must be rejected.
example : search 1 [1, 0] = (none, 2) ∧ search 5 [6, 1, 0, 2] = (some 5, 3) := by decide

-- Two uniformly sampled three-bit words fail with probability (6/8)^2, not (3/5)^2.
example : ((univ.filter fun w : Fin 2 → Fin 8 ↦
    (search 5 (List.ofFn fun j ↦ (w j).val)).1 = none).card : ℝ) / 64 = 9 / 16 := by
  have h := failure (by decide : 5 ≤ 8) (by decide) 2
  rw [show count 5 = 2 by decide] at h; norm_num at h ⊢; exact h

-- Left at the root, either half in the tie at level one, left in the final pair:
-- selecting the right tied half finds 7; selecting the left tied half finds 5.
example : 5 + descend (fun _ k ↦ decide (k = 1)) 0 3 = 7 ∧
    5 + descend (fun _ _ ↦ false) 0 3 = 5 := by decide

-- An imperfect verifier also accepts nonprimes and padding with probability 1/64.
-- For N=5 the root comparison trial favors the left half despite those false positives.
example : let A (r : ℕ) : ℝ := if r = 0 ∨ r = 2 then 1 else 1 / 64
    (mean (fun r ↦ 1 - A r) 0 2 + mean A 4 2) / 2 = 65 / 256 := by
  intro A; norm_num [mean, A, Finset.sum_range_succ]
