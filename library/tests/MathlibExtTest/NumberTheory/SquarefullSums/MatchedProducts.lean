/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.MatchedProducts

/-!
# Matching with additional requirements
-/

open MathlibExt.NumberTheory.SquarefullSums

open Finset NumberField

example {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)
    (hp : p ≠ 2) :
    ∃ A k, ∀ (B : Finset (Set ℕ)) (U V : Finset ℕ), A ⊆ B →
      (∀ q ∈ U, Split p q) → (∀ q ∈ V, Split p q) →
      meets B k U → meets B k V → U ≠ V → E.firstClass U = E.firstClass V →
      ∃ a b, Nat.IsKFull 2 a ∧ Nat.IsKFull 2 b ∧ (∏ q ∈ U, q) * (∏ q ∈ V, q) = a + b := by
  obtain ⟨A, k, _, _, h⟩ := E.matching_rule hp
  exact ⟨A, k, fun B U V hab hu hv hm hn =>
    h U V hu hv (fun S hs => hm S (hab hs)) (fun S hs => hn S (hab hs))⟩
