/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.PairOrbits
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary

-- At a square parameter the distance and separation hypotheses still suffice.
example :
    Fintype.card Unit ≤ 2 * (4 * (4 : ℤ) ^ 2 - 13 ^ 2).natAbs.divisors.card ^ 2 *
      Int.gcd (2 * (4 : ℤ)) (13 - 2 * 4) * (2 * ⌊(10 : ℝ) ^ 11⌋₊ + 1) ^ 4 := by
  let p : RootDatum 4 := ⟨1, 0, -4, by decide, by decide, ⟨1, 0, by decide⟩⟩
  let q : RootDatum 4 := ⟨3, 1, -1, by decide, by decide, ⟨1, -1, by decide⟩⟩
  apply RootDatum.card_at_pairing (fun _ => p) (fun _ => q)
    (Function.injective_of_subsingleton _) (t := 2) (k := 13)
    (by norm_num) (by norm_num) (by decide) (by decide) (by intro; decide)
  · intro
    norm_num [RootDatum.Separated, RootDatum.root, p, q, abs_of_neg]
  · intro i j
    exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
