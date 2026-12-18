/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HockeyStickCompositionSum

/-! # The signed count of labeled lattice sequences -/

open Finset

namespace MetaMathlibExt

/-- The total weight `∑ sgn(λ)` over the labeled lattice sequences `(λ, L)` of type `(k, n, r)`
is `∑_{i=0}^k C((r + 1)i + n, i)`.

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Theorem 12 (`jis-2025-25.7.7-thm-12`). -/
public theorem sum_sign_labeledLatticeSequences (k n r : ℕ) :
    ∑ α ∈ hockeyCompositions k r,
        ∑ _p ∈ labeledTableaux α r ×ˢ latticeSequences (r * k + n + 1 + α.length) (k - α.sum),
          hockeyCompositionSign α =
      ∑ i ∈ Finset.range (k + 1), (((r + 1) * i + n).choose i : ℤ) := by
  -- Group by shape using Proposition 11, then apply the independently proved Corollary 13.
  refine (sum_congr rfl ?_).trans (sum_choose_succ_mul_add k n r).symm
  intro α hα
  rw [sum_const, nsmul_eq_mul, card_labeledLatticeSequences k n r α hα, mul_comm]

end MetaMathlibExt
