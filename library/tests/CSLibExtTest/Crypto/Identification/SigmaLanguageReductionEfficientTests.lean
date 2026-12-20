/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Identification.SigmaLanguageReductionEfficient
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Tests for efficient transfer along a statement map

The statement map sends a new statement `x` at index `i` to the old statement `i ++ x`, and the
word map concatenates the index and statement words. The tests run `mapStatementWord` on
concrete words, check that the word map realizes the statement map on encodings and is
polynomial-time, compute a one-coin `SimulatorPMF`, and apply the verification half of
`derive_efficient` to a toy protocol.
-/

namespace Cslib.Crypto.Identification

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Probability.PMF

-- The word map: the index word followed by the statement word.
private def prependWord (p : List Bool × List Bool) : List Bool := p.1 ++ p.2

-- Only the statement word changes; the index word and the rest stay.
example : SigmaProtocol.mapStatementWord prependWord ([true], [false], [true, true]) =
    ([true], [true, false], [true, true]) := rfl

-- In a verifier's input, the commitment, challenge and response words stay too.
example : SigmaProtocol.mapStatementWord prependWord
    ([false], [true], ([true], ([] : List Bool), [false])) =
      ([false], [false, true], ([true], [], [false])) := rfl

-- On encodings, the word map computes the statement map `i, x ↦ i ++ x`.
private theorem prependWord_bitEncode (i x : List Bool) :
    prependWord (bitEncode i, bitEncode x) = bitEncode (i ++ x) := by
  simp [prependWord, Cslib.Complexity.DenseSAT.Converter.bitEncode_list,
    Cslib.Complexity.DenseSAT.Converter.encSnd]

-- On the encoding of a pair, dropping the delimiting bits of the first frame concatenates.
private theorem isPolyTime_prependWord : IsPolyTime prependWord := by
  refine polyEncoded (polyField true true) ?_
  rintro ⟨ι, s⟩
  change field true true (delimit (bitEncode ι) ++ bitEncode s) = bitEncode (ι ++ s)
  simp [field_delimit, Cslib.Complexity.DenseSAT.Converter.bitEncode_list,
    Cslib.Complexity.DenseSAT.Converter.encSnd]

-- A budget word of length one gives one fair bit; returning the coins gives a uniform bit.
example (u : List Bool × List Bool × List Bool) :
    SigmaProtocol.SimulatorPMF (fun _ => [true]) (fun ur => ur.2) u =
      (uniformOfFintype Bool).map fun b => [b] := by
  change (uniformOfFintype (Fin 1 → Bool)).map (fun r => List.ofFn r) = _
  rw [← uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) Bool).symm, PMF.map_comp]
  congr 1

-- Precomposed programs run the old ones on the mapped statement word.
example (budget : List Bool × List Bool × List Bool → List Bool)
    (run : (List Bool × List Bool × List Bool) × List Bool → List Bool) :
    SigmaProtocol.SimulatorPMF (fun u => budget (SigmaProtocol.mapStatementWord prependWord u))
        (fun ur => run (SigmaProtocol.mapStatementWord prependWord ur.1, ur.2))
        ([true], [false], [true]) =
      SigmaProtocol.SimulatorPMF budget run ([true], [true, false], [true]) := rfl

-- The witness is the first bit of the statement; the response reveals it when the challenge
-- is `true`.
private def toy : SigmaProtocol (List Bool) Bool Bool Bool Bool Bool where
  Rel x w := w = x.headD false
  commit _ _ k := k
  respond _ w k e := k ^^ (e && w)
  verify x a e z := z == (a ^^ (e && x.headD false))

private def rel (i x : List Bool) (w : Bool) : Prop := w = (i ++ x).headD false

private abbrev derived (i : List Bool) : SigmaProtocol (List Bool) Bool Bool Bool Bool Bool :=
  toy.derive (rel i) (i ++ ·) (fun _ w => w)

-- At index `[true]`, the new statement `[]` is the old statement `[true]`.
example : (derived [true]).verify [] false true true = true ∧
    (derived [true]).verify [] false true false = false := by
  simp only [SigmaProtocol.derive_verify]
  exact ⟨rfl, rfl⟩

-- Client: a polynomial-time verifier for `toy` gives one for every derived protocol, read
-- through `mapStatementWord prependWord`.
example (verify : List Bool × List Bool × List Bool × List Bool × List Bool → Bool)
    (hTime : IsPolyTime verify)
    (hVerify : ∀ (i x : List Bool) (a e z : Bool),
      verify (bitEncode i, bitEncode x, bitEncode a, bitEncode e, bitEncode z) =
        toy.verify x a e z) :
    IsPolyTime (fun u => verify (SigmaProtocol.mapStatementWord prependWord u)) ∧
      ∀ (i x : List Bool) (a e z : Bool),
        verify (SigmaProtocol.mapStatementWord prependWord
          (bitEncode i, bitEncode x, bitEncode a, bitEncode e, bitEncode z)) =
            (derived i).verify x a e z :=
  (SigmaProtocol.derive_efficient (fun _ => List Bool) (fun _ => Bool) (fun _ => List Bool)
    (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool)
    (fun _ => toy) rel (fun i x => i ++ x) (fun _ _ w => w) (fun _ => 0) prependWord
    isPolyTime_prependWord prependWord_bitEncode).2 verify hTime hVerify

end Cslib.Crypto.Identification
