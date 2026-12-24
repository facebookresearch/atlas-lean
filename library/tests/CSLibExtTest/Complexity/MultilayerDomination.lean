/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.MultilayerDomination

open SimpleGraph MetaMathlibExt.BitstringEncoding Cslib.Complexity.MultilayerDomination

-- Both networks cover the only label and have two zero adjacency matrices. Its presence
-- in the first layer must nevertheless be recoverable from the encoded instance.
private def masks (b : Bool) (i : Fin 2) : Layer (Fin 1) :=
  ⟨if i = 0 ∧ b = false then ∅ else Finset.univ, ⊥⟩

example (k : ℕ) : encode (masks false) k ≠ encode (masks true) k := by
  intro h
  have e := congrArg (bitDecode (α := ℕ × List (List Bool × List (List Bool)) × ℕ)) h
  unfold encode at e
  rw [bitDecode_bitEncode, bitDecode_bitEncode] at e
  have bits := congrArg (fun t => (t.2.1.map Prod.fst)) (Option.some.inj e)
  simp [List.ofFn_succ, masks] at bits
