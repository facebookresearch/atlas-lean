/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.LambdaCalculus.SystemF.SemiUnification
import CSLibExt.Languages.LambdaCalculus.SystemF.SimpleTypeEncoding
import Mathlib.Computability.Reduce

/-! # Tests for the numbering of simple types -/

namespace CSLibExtTest.Languages.LambdaCalculus.SystemF.SimpleTypeEncoding

open Cslib.Unification Cslib.Unification.Term

-- The code of `x₃` is `6`, and that of `x₀ → x₁` is `2 * ⟨0, 2⟩ + 1 = 9`, as `⟨0, 2⟩ = 2² + 0`.
example : (var 3 : Term Empty).encodeSimple = 6 := rfl

example : (node (var 0) (var 1) : Term Empty).encodeSimple = 9 := rfl

-- Decoding inverts it: `9` is odd, `(9 - 1) / 2 = 4 = ⟨0, 2⟩`, and `0` and `2` code `x₀` and `x₁`.
example : decodeSimple 9 = node (var 0) (var 1) := by
  rw [show 9 = (node (var 0) (var 1) : Term Empty).encodeSimple from rfl,
    decodeSimple_encodeSimple]

-- The instance reads types by their codes, in both directions.
example : Encodable.encode (node (var 0) (var 1) : Term Empty) = 9 := rfl

example : Denumerable.ofNat (Term Empty) 9 = node (var 0) (var 1) := by
  rw [show 9 = Encodable.encode (node (var 0) (var 1) : Term Empty) from rfl,
    Denumerable.ofNat_encode]

-- A quadruple of simple types is read as nested pairs of codes.
example (σ₁ τ₁ σ₂ τ₂ : Term Empty) :
    Encodable.encode (σ₁, τ₁, σ₂, τ₂) =
      Nat.pair σ₁.encodeSimple (Nat.pair τ₁.encodeSimple (Nat.pair σ₂.encodeSimple
        τ₂.encodeSimple)) := rfl

-- The root of a type and its subtypes: a variable index, or the two sides of an arrow.
private def unfoldType : Term Empty → ℕ ⊕ (Term Empty × Term Empty)
  | var x => .inl x
  | const c => c.elim
  | node l r => .inr (l, r)

-- Unfolding keeps the code, read with the encodings of sums and pairs, so reading the root and
-- the subtypes off a code is primitive recursive.
example : Primrec unfoldType :=
  Primrec.encode_iff.1 <| Primrec.encode.of_eq fun t ↦ by
    cases t with
    | var x => rfl
    | const c => exact c.elim
    | node l r => rfl

-- Building types from smaller ones is primitive recursive.
example : Primrec fun x : ℕ ↦ (node (var x) (node (var x) (var 0)) : Term Empty) :=
  primrec₂_node.comp primrec_var (primrec₂_node.comp primrec_var (Primrec.const _))

-- Left-uniform instances embed computably into all instances, so undecidability of the
-- left-uniform problem gives that of the general one.
example (h : ¬ ComputablePred fun p : Term Empty × Term Empty × Term Empty ↦
      TwoInequalitySemiUnifiable p.1 p.2.1 p.1 p.2.2) :
    ¬ ComputablePred fun p : Term Empty × Term Empty × Term Empty × Term Empty ↦
      TwoInequalitySemiUnifiable p.1 p.2.1 p.2.2.1 p.2.2.2 := fun hall ↦
  h (ComputablePred.computable_of_manyOneReducible
    ⟨fun p ↦ (p.1, p.2.1, p.1, p.2.2), (Primrec.pair Primrec.fst (Primrec.pair
      (Primrec.fst.comp Primrec.snd) (Primrec.pair Primrec.fst
        (Primrec.snd.comp Primrec.snd)))).to_comp, fun _ ↦ Iff.rfl⟩ hall)

end CSLibExtTest.Languages.LambdaCalculus.SystemF.SimpleTypeEncoding
