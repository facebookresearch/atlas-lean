/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.MonomialGraphClassification
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Tests for the girth-eight monomial graph classification

The examples use the extension-degree branch over a field of cardinality `5 ^ 16` and
the bounded-cardinality branch over the three-element field. The exponent choices
exercise reindexing the first coordinates and exchanging both parts and labels.
-/

namespace MathlibExtTest.Combinatorics.SimpleGraph.MonomialGraphClassification

open MetaMathlibExt

private instance instPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private def graph (K : Type*) [Field K] (m n r s : ℕ) :
    SimpleGraph ((K × K × K) ⊕ (K × K × K)) :=
  SimpleGraph.fromRel fun u v ↦
    match u, v with
    | Sum.inl (a, b, c), Sum.inr (x, y, z) =>
        b + y = a ^ m * x ^ n ∧ c + z = a ^ r * x ^ s
    | _, _ => False

private def standard (K : Type*) [Field K] : SimpleGraph ((K × K × K) ⊕ (K × K × K)) :=
  SimpleGraph.fromRel fun u v ↦
    match u, v with
    | Sum.inl (a, b, c), Sum.inr (x, y, z) => b + y = a * x ∧ c + z = a * x ^ 2
    | _, _ => False

example (h : 8 ≤ (graph (GaloisField 5 16) 5 1 5 2).girth) :
    Nonempty (graph (GaloisField 5 16) 5 1 5 2 ≃g standard (GaloisField 5 16)) ∧
      (graph (GaloisField 5 16) 5 1 5 2).girth = 8 := by
  let instLocalAuto1 := Fintype.ofFinite (GaloisField 5 16)
  exact monomialGraph_girth_eight_classification 5 16 (5 ^ 16) (GaloisField 5 16)
    (by decide) (by decide) rfl (Fintype.card_eq_nat_card.trans (GaloisField.card 5 16 (by decide)))
    (Or.inl ⟨by decide, 4, 0, by decide⟩) 5 1 5 2 h

example (h : 8 ≤ (graph (ZMod 3) 4 5 3 7).girth) :
    Nonempty (graph (ZMod 3) 4 5 3 7 ≃g standard (ZMod 3)) ∧
      (graph (ZMod 3) 4 5 3 7).girth = 8 :=
  monomialGraph_girth_eight_classification 3 1 3 (ZMod 3) (by decide) (by decide) (by decide)
    (by simp) (Or.inr ⟨by decide, by decide⟩) 4 5 3 7 h

end MathlibExtTest.Combinatorics.SimpleGraph.MonomialGraphClassification
