/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsBaumSweetXCubicPartialQuotientDegreeLeTwo

/-!
# Tests for the Baum–Sweet cubic degree bound

We derive bounded partial quotients and restrict every partial quotient's support to the
three indices corresponding to constant, linear, and quadratic terms, including index zero.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Corollary 2.
-/

namespace MathlibExtTest.NumberTheory
namespace LaurentSeriesBoundedPartialQuotientsBaumSweetXCubicPartialQuotientDegreeLeTwo

open MetaMathlibExt

example (α : LaurentSeries (ZMod 2))
    (hroot : laurentInvVar (ZMod 2) * α ^ 3 + α + laurentInvVar (ZMod 2) = 0) :
    LaurentHasBoundedPartialQuotients α := by
  exact ⟨2, baumSweet_x_cubic_partialQuotient_degree_le_two α hroot⟩

example (α : LaurentSeries (ZMod 2))
    (hroot : laurentInvVar (ZMod 2) * α ^ 3 + α + laurentInvVar (ZMod 2) = 0) (n : ℕ) :
    (laurentPartialQuotient α n).support ⊆ {-2, -1, 0} := by
  intro m hm
  have hc : (laurentPartialQuotient α n).coeff m ≠ 0 := hm
  have hlo : -2 ≤ m := by
    by_contra! h
    exact hc (baumSweet_x_cubic_partialQuotient_degree_le_two α hroot n m h)
  have hhi : m ≤ 0 := by
    by_contra! h
    exact hc (by simp [laurentPartialQuotient, laurentPolyPart_coeff, h.not_ge])
  have hcases : m = -2 ∨ m = -1 ∨ m = 0 := by omega
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hcases

end LaurentSeriesBoundedPartialQuotientsBaumSweetXCubicPartialQuotientDegreeLeTwo
end MathlibExtTest.NumberTheory
