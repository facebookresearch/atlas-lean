/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineHashGF2

/-!
# Tests for prefix buckets of affine hashes over GF(2)

The examples evaluate hash bits and buckets for the identity matrix on two bits, count the pairs
that put a one-bit string in its bucket, and specialize the counting lemmas and the Chebyshev
bound.
-/

open MetaMathlibExt.AffineHashGF2

namespace MathlibExtTest.Complexity.AffineHashGF2

private def idMatrix : Fin 2 → Fin 2 → Bool := fun i j => decide (i = j)

-- With the identity matrix, each hash bit is the shift bit plus the input bit.
example : hashBit idMatrix (fun _ => false) (fun j => decide (j = 1)) 1 = true := by decide

example : hashBit idMatrix (fun _ => true) (fun j => decide (j = 1)) 1 = false := by decide

example : hashBit idMatrix (fun _ => true) (fun j => decide (j = 1)) 0 = true := by decide

-- Level `0` keeps the whole set, since there is no condition to check.
example (S : Finset (Fin 2 → Bool)) (b : Fin 2 → Bool) : bucket S idMatrix b 0 = S := by
  simp [bucket]

-- For `m = k = 1`, two of the four pairs `(A, b)` put the string `1` in its bucket.
example : (Finset.univ.filter fun Ab : (Fin 1 → Fin 1 → Bool) × (Fin 1 → Bool) =>
    ∀ i : Fin 1, i.val < 1 → hashBit Ab.1 Ab.2 (fun _ => true) i = false).card = 2 := by
  decide +kernel

-- The same count from the counting lemma.
example : (Finset.univ.filter fun Ab : (Fin 1 → Fin 1 → Bool) × (Fin 1 → Bool) =>
    ∀ i : Fin 1, i.val < 1 → hashBit Ab.1 Ab.2 (fun _ => true) i = false).card * 2 ^ 1 =
      2 ^ (1 * 1 + 1) :=
  card_hash_prefix_zero_mul le_rfl _

-- The two one-bit strings land in the level-one bucket together for one pair in four.
example : (Finset.univ.filter fun Ab : (Fin 1 → Fin 1 → Bool) × (Fin 1 → Bool) =>
    (∀ i : Fin 1, i.val < 1 → hashBit Ab.1 Ab.2 (fun _ => true) i = false) ∧
      ∀ i : Fin 1, i.val < 1 → hashBit Ab.1 Ab.2 (fun _ => false) i = false).card * 2 ^ 1 * 2 ^ 1 =
    2 ^ (1 * 1 + 1) :=
  card_hash_prefix_zero_pair_mul le_rfl (by decide)

-- The mean bucket size for one bit and the full cube.
example : ∑ Ab : (Fin 1 → Fin 1 → Bool) × (Fin 1 → Bool),
    ((bucket Finset.univ Ab.1 Ab.2 1).card : ℚ) =
      2 ^ (1 * 1 + 1) * ((Finset.univ : Finset (Fin 1 → Bool)).card / 2 ^ 1) :=
  sum_card_bucket _ le_rfl

-- The Chebyshev bound, specialized to `δ = 1`.
example {m : ℕ} (S : Finset (Fin m → Bool)) {k : ℕ} (hk : k ≤ m) :
    ((Finset.univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
        1 ≤ |((bucket S Ab.1 Ab.2 k).card : ℚ) - (S.card : ℚ) / 2 ^ k|).card : ℚ) * 1 ^ 2 ≤
      2 ^ (m * m + m) * ((S.card : ℚ) / 2 ^ k) :=
  card_bad_bucket_le S hk one_pos

end MathlibExtTest.Complexity.AffineHashGF2
