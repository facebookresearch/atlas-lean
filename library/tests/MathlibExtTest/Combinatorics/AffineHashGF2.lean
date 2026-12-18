/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AffineHashGF2

/-!
# Tests for prefix buckets of affine hashes over GF(2)

The examples evaluate hash bits and buckets for the identity matrix on two bits, and specialize
the Chebyshev bound and the counting lemmas.
-/

@[expose] public section

open MetaMathlibExt.AffineHashGF2

namespace MathlibExtTest.Combinatorics.AffineHashGF2

/-- The identity matrix on two bits. -/
def idMatrix : Fin 2 → Fin 2 → Bool := fun i j => decide (i = j)

/-- With the identity matrix, each hash bit is the shift bit plus the input bit. -/
example : hashBit idMatrix (fun _ => false) (fun j => decide (j = 1)) 1 = true := by decide

example : hashBit idMatrix (fun _ => true) (fun j => decide (j = 1)) 1 = false := by decide

example : hashBit idMatrix (fun _ => true) (fun j => decide (j = 1)) 0 = true := by decide

/-- Level `0` keeps the whole set, since there is no condition to check. -/
example (S : Finset (Fin 2 → Bool)) (b : Fin 2 → Bool) : bucket S idMatrix b 0 = S := by
  simp [bucket]

/-- The mean bucket size for one bit and the full cube. -/
example : ∑ Ab : (Fin 1 → Fin 1 → Bool) × (Fin 1 → Bool),
    ((bucket Finset.univ Ab.1 Ab.2 1).card : ℚ) =
      2 ^ (1 * 1 + 1) * ((Finset.univ : Finset (Fin 1 → Bool)).card / 2 ^ 1) :=
  sum_card_bucket _ le_rfl

/-- The Chebyshev bound, specialized to `δ = 1`. -/
example {m : ℕ} (S : Finset (Fin m → Bool)) {k : ℕ} (hk : k ≤ m) :
    ((Finset.univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
        1 ≤ |((bucket S Ab.1 Ab.2 k).card : ℚ) - (S.card : ℚ) / 2 ^ k|).card : ℚ) * 1 ^ 2 ≤
      2 ^ (m * m + m) * ((S.card : ℚ) / 2 ^ k) :=
  card_bad_bucket_le S hk one_pos

end MathlibExtTest.Combinatorics.AffineHashGF2
