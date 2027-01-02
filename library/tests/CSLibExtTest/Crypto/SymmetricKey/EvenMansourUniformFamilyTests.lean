/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Crypto.SymmetricKey.EvenMansourUniformFamily
import Mathlib.Data.Fin.VecNotation
import MathlibExt.Computability.TuringMachine.Composition

/-! # Tests for the Even–Mansour cipher as a uniform block cipher -/

open Cslib.Complexity.PolynomialEncoding Cslib.Crypto.BlockCipher Cslib.Crypto.EvenMansour

-- The key of the family is the first whitening key followed by the second: for the permutation of
-- the 2-bit blocks that exchanges `00` and `10`, the key `10 ‖ 01` sends `10` to `11`, and the key
-- `01 ‖ 10` sends `10` to `01`.
example : evenMansourFamily (b := fun _ => 2)
    (fun _ => Equiv.swap ![false, false] ![true, false]) 0 ![true, false, false, true]
    ![true, false] = ![true, true] := by
  decide

example : evenMansourFamily (b := fun _ => 2)
    (fun _ => Equiv.swap ![false, false] ![true, false]) 0 ![false, true, true, false]
    ![true, false] = ![false, true] := by
  decide

-- With equal halves the family is the single-key cipher.
example {b : ℕ → ℕ} (P : (n : ℕ) → Equiv.Perm (Fin (b n) → Bool)) (n : ℕ)
    (k : Fin (b n) → Bool) :
    evenMansourFamily P n (Fin.append k k) = evenMansourSingleKey (P n) k := by
  simp [evenMansourSingleKey]

-- The hypotheses hold for the identity permutations of the `n`-bit blocks.
private theorem uniformLength_self : UniformLength fun n => n :=
  ⟨_, polyId, fun _ => rfl⟩

private theorem uniformEvaluator_id :
    UniformEvaluator (fun _ => 0) (fun n => n) fun _ _ x => x := by
  obtain ⟨F, hF, hFe⟩ :
      PolyRaw fun t : List Bool × List Bool × List Bool => t.2.2 := .comp .snd .snd
  exact ⟨_, hF.comp isPolyTime_unframeBits, fun n k x => by
    simp [hFe, StreamScan.unframeBits_encode]⟩

example : IsUniformBlockCipher (fun n => n + n) (fun n => n) (evenMansourFamily fun _ => 1) :=
  isUniformBlockCipher_evenMansourFamily uniformLength_self uniformEvaluator_id uniformEvaluator_id

example : IsUniformBlockCipher (fun n => n) (fun n => n) fun _ => evenMansourSingleKey 1 :=
  isUniformBlockCipher_evenMansourSingleKey (P := fun _ => 1) uniformLength_self
    uniformEvaluator_id uniformEvaluator_id

-- The families satisfy the block-cipher predicate of `uniformBlockCipher`.
example : (uniformBlockCipher (fun n => n + n) fun n => n).1.1 (evenMansourFamily fun _ => 1) :=
  ((uniformBlockCipher _ _).2 _).1.mpr <|
    isUniformBlockCipher_evenMansourFamily uniformLength_self uniformEvaluator_id
      uniformEvaluator_id
