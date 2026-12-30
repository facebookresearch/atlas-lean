/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbundantPseudoperfect.DivisorExtension
import Mathlib.Tactic

/-!
# The last layer and the resulting interval
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

variable {P : Finset ℕ} {C X m : ℕ} (hC : 0 < C) (hX : 0 < X)
  (hp : ∀ p ∈ P, Nat.Prime p) (hP : ∀ p ∈ P, X ≤ p ∧ p ≤ C * X)
  (hm : 2 * m ≤ P.card) (hc : C ^ 3 * X ≤ m.choose 2)

include hC hX hp hP hm hc in
example (hn : 5 ≤ P.card) {p : ℕ} (h : p ∈ P) :
    (∏ x ∈ P, x) / p ≤ ∑ v ∈ layer P (P.card - 2), v := by
  apply le_layer_sum hC hX hp hP hm hc (by omega) (by omega)
  rw [show P.card - 2 + 1 = P.card - 1 by omega]
  exact quotients_subset_layer hp (Finset.mem_image_of_mem _ h)

include hC hX hp hP hm hc in
example (hn : 4 ≤ P.card) {l : ℕ} (hs : Cover (P ∪ layer P 2) l ((C * X) ^ 3)) :
    ∃ W, Cover (∏ p ∈ P, p).properDivisors l W :=
  (extend_layers hC hX hp hP hm hc hn hs le_rfl).imp fun _ h ↦ h.1

end MathlibExt.NumberTheory.AbundantPseudoperfect
