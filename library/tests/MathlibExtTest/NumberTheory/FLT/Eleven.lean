/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FLT.Eleven

/-! # Tests for Fermat's Last Theorem at exponent 11 -/

-- The public result works over the integers via Mathlib's equivalence.
example (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 11 + b ^ 11 ≠ c ^ 11 :=
  fermatLastTheoremFor_iff_int.mp MetaMathlibExt.fermatLastTheoremEleven a b c ha hb hc

-- Multiples of 11 inherit the result, without importing the proof's providers.
example : FermatLastTheoremFor 22 :=
  FermatLastTheoremWith.mono (by decide : 11 ∣ 22) MetaMathlibExt.fermatLastTheoremEleven
