/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.FullDegreePrimitivePowerCount

/-!
# Counting full-degree elements with a primitive power: tests

For the extension of a finite field `K` by itself (degree `1`), the count says that `k` times the
number of units `α` of `K` with `finrank K K⟮α⟯ = 1` and `α ^ ((q - 1) / k)` of order `k` is
`φ k * (q - 1)`, where `q` is the number of elements of `K` and `k` the order of a unit `a`. The
test derives this from the public theorem with the plain import.
-/

namespace FiniteField

open IntermediateField

example {K : Type*} [Field K] [Fintype K] (a : Kˣ) :
    (orderOf a : ℤ) * Nat.card {α : Kˣ // Module.finrank K K⟮(α : K)⟯ = 1 ∧
        orderOf (α ^ ((Fintype.card K ^ 1 - 1) / orderOf a)) = orderOf a} =
      Nat.totient (orderOf a) * ((Fintype.card K : ℤ) - 1) := by
  rw [mul_natCard_finrank_adjoin_eq_orderOf_pow_eq (K := K) (L := K) (Fintype.card K) 1
    (orderOf a) rfl (Module.finrank_self K) a rfl]
  simp [Finset.filter_singleton, Nat.coprime_one_left_eq_true]

end FiniteField
