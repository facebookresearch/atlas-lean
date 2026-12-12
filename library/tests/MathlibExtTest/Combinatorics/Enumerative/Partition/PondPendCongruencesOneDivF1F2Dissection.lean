/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesOneDivF1F2Dissection

/-!
# Substitution in the reciprocal Euler-product three-dissection

Replacing `q` by `q²` gives the same identity with all Euler indices and monomial degrees doubled.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 9 (`jis-2024-24.4.7-lem-9`).
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.PondPendCongruencesOneDivF1F2Dissection

local notation "𝔣" => qEulerProduct

/-- Substitution by `q²` doubles every Euler index and monomial degree. -/
public theorem doubled_indices :
    𝔣 6 ^ 6 * 𝔣 12 ^ 6 * 𝔣 18 ^ 3 * 𝔣 36 ^ 3 =
      𝔣 2 * 𝔣 4 * 𝔣 12 ^ 4 * 𝔣 18 ^ 12
      + X ^ 2 * 𝔣 2 * 𝔣 4 * 𝔣 6 * 𝔣 12 ^ 3 * 𝔣 18 ^ 9 * 𝔣 36 ^ 3
      + 3 * X ^ 4 * 𝔣 2 * 𝔣 4 * 𝔣 6 ^ 2 * 𝔣 12 ^ 2 * 𝔣 18 ^ 6 * 𝔣 36 ^ 6
      - 2 * X ^ 6 * 𝔣 2 * 𝔣 4 * 𝔣 6 ^ 3 * 𝔣 12 * 𝔣 18 ^ 3 * 𝔣 36 ^ 9
      + 4 * X ^ 8 * 𝔣 2 * 𝔣 4 * 𝔣 6 ^ 4 * 𝔣 36 ^ 12 := by
  have h := congrArg (expand 2 (by decide : (2 : ℕ) ≠ 0)) one_div_f1_f2_dissection
  simp only [map_mul, map_pow, map_add, map_sub, map_ofNat] at h
  rw [expand_qEulerProduct 2 1 (by decide) one_ne_zero,
    expand_qEulerProduct 2 2 (by decide) (by decide),
    expand_qEulerProduct 2 3 (by decide) (by decide),
    expand_qEulerProduct 2 6 (by decide) (by decide),
    expand_qEulerProduct 2 9 (by decide) (by decide),
    expand_qEulerProduct 2 18 (by decide) (by decide), expand_X] at h
  simpa only [← pow_mul, Nat.reduceMul] using h

end MathlibExtTest.Combinatorics.Enumerative.Partition.PondPendCongruencesOneDivF1F2Dissection
