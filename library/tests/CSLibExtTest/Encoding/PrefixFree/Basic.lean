/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Encoding.PrefixFree.Basic

/-! Bit-level checks for the number codes, their boundary cases and the combinators. -/

namespace Cslib.Encoding.PrefixFree

/-! ## Boundary cases for the partial number codes

The empty codeword appears exactly once in this development, for `0` below `1`, and the
boundaries on both sides of it are missing codewords rather than short ones. -/

example : boundedNatCode 0 0 = none := by decide
example : boundedNatCode 1 0 = some [] := by decide
example : boundedNatCode 1 1 = none := by decide
example : bitCount (boundedNatCode 1 0) = 0 := by decide
example : bitCount (boundedNatCode 1 1) = ⊤ := by decide

-- Five values need three bits, and `Nat.toBitsBE` puts the most significant bit first.
example : boundedNatCode 5 4 = some [true, false, false] := by decide
example : boundedNatCode 5 5 = none := by decide
example : bitCount (boundedNatCode 5 4) = 3 := by decide
example : bitCount (boundedNatCode 1025 1024) = 11 := by
  rw [bitCount_boundedNatCode]
  decide

example : unaryNatCode 0 = some [true] := by decide
example : unaryNatCode 3 = some [false, false, false, true] := by decide

-- These are the codewords `ExpGolomb.encodeUnsigned` produces, not a rebuilt copy.
example :
    [expGolombCode 0, expGolombCode 1, expGolombCode 2, expGolombCode 3, expGolombCode 8] =
      [some [true], some [false, true, false], some [false, true, true],
        some [false, false, true, false, false],
        some [false, false, false, true, false, false, true]] := by decide

example : eliasGammaCode 0 = none := by decide
example : eliasGammaCode 1 = some [true] := by decide
example : eliasGammaCode 2 = some [false, true, false] := by decide
example : bitCount (eliasGammaCode 0) = ⊤ := by decide

/-! ## Integers read back through the existing decoder -/

-- The numbering is `0, 1, -1, 2, -2`, matching `ExpGolomb.signedOfCodeNum`.
example : [(0 : ℤ), 1, -1, 2, -2].map intCodeNum = [0, 1, 2, 3, 4] := by decide

example : intCode 0 = some [true] := by decide
example : intCode 1 = some [false, true, false] := by decide
example : intCode (-1) = some [false, true, true] := by decide
example : intCode (-2) = some [false, false, true, false, true] := by decide

-- Equal absolute values cost the same, which is what `bitCount_intCode` says in general.
example : bitCount (intCode 2) = bitCount (intCode (-2)) := by
  rw [bitCount_intCode, bitCount_intCode]
  decide

example (rest : List Bool) :
    ExpGolomb.decodeSigned (ExpGolomb.encodeUnsigned (intCodeNum (-7)) ++ rest) =
      some (-7, rest) :=
  decodeSigned_intCodeNum (-7) rest

example (rest : List Bool) :
    ExpGolomb.decodeUnsigned (ExpGolomb.encodeUnsigned 63 ++ rest) = some (63, rest) :=
  ExpGolomb.decodeUnsigned_encodeUnsigned 63 rest

/-! ## Prefix-freeness, including where a code is junk off its domain -/

example : ¬ ExpGolomb.encodeUnsigned 0 <+: ExpGolomb.encodeUnsigned 1 :=
  isPrefixFree_encodeUnsigned (by decide)

-- The domain bridge is an equivalence, so total prefix-free codes and partial ones agree.
example {α : Type*} {c : α → List Bool}
    (h : MathlibExt.InformationTheory.IsPrefixFree c) : IsEncoding (total c) :=
  isEncoding_total_iff.mpr h

example {α : Type*} {e : PartialCode α} (h : IsEncoding e) :
    MathlibExt.InformationTheory.IsPrefixFree
      fun x : {x // (e x).isSome} => (e x.1).get x.2 :=
  isEncoding_iff_isPrefixFree_domain.mp h

/-- A second-component family that's an encoding only where the first component is
encodable. Off that domain every value gets the empty codeword. -/
private def junkOffDomain : ℕ → PartialCode ℕ :=
  fun n => if n < 2 then expGolombCode else fun _ => some []

example : ¬ IsEncoding (junkOffDomain 5) := by
  intro h
  have h01 : (0 : ℕ) = 1 :=
    h (w := []) (v := []) (by decide) (by decide) ⟨[], by simp⟩
  cases h01

-- The dependent combinators don't care, because pairs with a first component at or above
-- the bound have no codeword to compare.
example : IsEncoding (dependentProd (boundedNatCode 2) junkOffDomain) :=
  (isEncoding_boundedNatCode 2).dependentProd fun n hn => by
    have hn2 : n < 2 := by
      by_contra h
      rw [boundedNatCode_apply, ite_eq_right h] at hn
      cases hn
    simpa [junkOffDomain, hn2] using isEncoding_expGolombCode

example : dependentProd (boundedNatCode 2) junkOffDomain (5, 0) = none := by decide
example : dependentProd (boundedNatCode 2) junkOffDomain (1, 0) = some [true, true] := by
  decide

/-! ## Concatenation counts, with and without a missing part -/

example : prod expGolombCode expGolombCode (0, 1) = some [true, false, true, false] := by
  decide

example : bitCount (prod expGolombCode expGolombCode (0, 1)) = 4 := by decide

-- A unary exponent followed by an offset of the width it selects. This is the shape of
-- the Elias gamma code, built here from the combinators rather than taken from Exp-Golomb.
example :
    dependentProd unaryNatCode (fun r => boundedNatCode (2 ^ r)) (2, 3) =
      some [false, false, true, true, true] := by decide

-- One missing part is enough to lose the whole codeword and make the count infinite.
example : prod (boundedNatCode 2) expGolombCode (2, 0) = none := by decide
example : bitCount (prod (boundedNatCode 2) expGolombCode (2, 0)) = ⊤ := by decide
example : bitCount (prod expGolombCode (boundedNatCode 2) (0, 2)) = ⊤ := by decide

example : restrict expGolombCode (· < 2) 1 = some [false, true, false] := by decide
example : restrict expGolombCode (· < 2) 2 = none := by decide

-- Composition only asks for injectivity where the value survives. Absolute value isn't
-- injective on the integers, but it is on the nonnegatives that survive the restriction.
example : IsEncoding (restrict (comp expGolombCode fun x : ℤ => x.natAbs) (0 ≤ ·)) :=
  isEncoding_expGolombCode.restrict_comp fun {x} hx {y} hy h => by
    simp only [Set.mem_ofPred_eq] at hx hy
    have := congrArg (fun n : ℕ => (n : ℤ)) h
    simpa [Int.ofNat_natAbs_of_nonneg hx, Int.ofNat_natAbs_of_nonneg hy] using this

/-! ## A code whose second type really depends on the first component

A pair of a bound and a number below it needs no unary width convention of its own: the
bound goes through Exp-Golomb and selects the bounded code for the second component. -/

example :
    IsEncoding (sigma expGolombCode fun n => comp (boundedNatCode n) fun x : Fin n => x.val) :=
  isEncoding_expGolombCode.sigma fun n _ =>
    (isEncoding_boundedNatCode n).comp_of_injective Fin.val_injective

example :
    sigma expGolombCode (fun n => comp (boundedNatCode n) fun x : Fin n => x.val)
      ⟨3, ⟨2, by decide⟩⟩ =
      some [false, false, true, false, false, true, false] := by decide

example :
    bitCount (sigma expGolombCode (fun n => comp (boundedNatCode n) fun x : Fin n => x.val)
      ⟨3, ⟨2, by decide⟩⟩) = 7 := by decide

end Cslib.Encoding.PrefixFree
