/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.BlockCipherUniformFamily

/-! # Tests for uniform block-cipher families -/

open Cslib.Crypto.BlockCipher

-- The first predicate is the block-cipher predicate, by its characterization and by definition.
example (κ b : ℕ → ℕ) (F : CipherFamily κ b) :
    (uniformBlockCipher κ b).1.1 F ↔ IsUniformBlockCipher κ b F :=
  ((uniformBlockCipher κ b).2 F).1

example (κ b : ℕ → ℕ) (F : CipherFamily κ b) :
    (uniformBlockCipher κ b).1.1 F = IsUniformBlockCipher κ b F :=
  rfl

-- A PRP family is in particular a uniform block cipher.
example (κ b : ℕ → ℕ) (F : CipherFamily κ b) (h : (uniformBlockCipher κ b).1.2 F) :
    IsUniformBlockCipher κ b F :=
  ((uniformBlockCipher κ b).2 F).1.mp (((uniformBlockCipher κ b).2 F).2.mp h).1

-- The PRP predicate asks for security against forward-query distinguishers at every coin bound.
example (κ b : ℕ → ℕ) (F : CipherFamily κ b) (h : (uniformBlockCipher κ b).1.2 F)
    (coins : Polynomial ℕ) :
    Cslib.Crypto.PRP.PRPSecure (S := fun n => Fin (coins.eval n) → Bool) F
      (PPTForward b coins) :=
  (((uniformBlockCipher κ b).2 F).2.mp h).2 coins
