/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FueledFun
public import CSLibExt.Computability.Complexity.PairEncodingConverter

/-!
# Raw implementations of functions given as polynomial-time oracles

`Fueled.Rep g` asks for a raw implementation of `g`. A function that is only known to be
`IsPolyTime` (an oracle, or the result of an iteration) has one as soon as its argument type has a
polynomial-time decoder from bit strings, because the decoder, the function and the encoding can be
composed.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.Fueled

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

/- Frame each bit of a raw bit string as `true, b, false`. -/
@[nolint docBlame]
abbrev frameBits : List Bool → List Bool := DenseSAT.Converter.encSnd

theorem frameBits_eq (l : List Bool) : frameBits l = bitEncode l :=
  (DenseSAT.Converter.bitEncode_list l).symm

theorem isPolyTime_frameBits : IsPolyTime frameBits := by
  have h : frameBits = scan (fun (_ : Unit) b => ((), [true, b, false])) (fun _ => []) () := by
    funext l
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [frameBits, DenseSAT.Converter.encSnd, scan, List.cons_append, List.nil_append,
        List.flatMap_cons, List.cons.injEq, true_and] at ih ⊢
      exact ih
  rw [h]
  exact polyScan _ _ _

theorem isPolyTime_bitEncode {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun b : β => bitEncode b) :=
  polyEncoded isPolyTime_frameBits (fun b => by rw [frameBits_eq])

theorem Rep.of_dec {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {g : α → β}
    (hg : IsPolyTime g) (dec : List Bool → α) (hdec : IsPolyTime dec)
    (hd : ∀ a, dec (bitEncode a) = a) : Rep g :=
  ⟨fun x => bitEncode (g (dec x)), hdec.comp (hg.comp isPolyTime_bitEncode), fun a => by
    simp [hd]⟩

theorem isPolyTime_unframeBits : IsPolyTime unframeBits := polyBlocks _ _ _

/-- Decode a pair of bit lists from its encoding.

Source: derived here. -/
def decPair (s : List Bool) : List Bool × List Bool :=
  (unframeBits (field true false s), unframeBits (field false true s))

theorem decPair_encode (q : List Bool × List Bool) : decPair (bitEncode q) = q := by
  rcases q with ⟨x, y⟩
  change (unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode y)),
    unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode y))) = _
  simp [field_delimit, unframeBits_encode]

theorem isPolyTime_decPair : IsPolyTime decPair := by
  have hU := isPolyTime_unframeBits
  have hA : IsPolyTime fun y => frameBits (unframeBits (field true false (unframeBits y))) :=
    ((hU.comp (polyField true false)).comp hU).comp isPolyTime_frameBits
  have hB : IsPolyTime fun y => frameBits (unframeBits (field false true (unframeBits y))) :=
    ((hU.comp (polyField false true)).comp hU).comp isPolyTime_frameBits
  refine polyEncoded (f := fun y => delimit (frameBits (unframeBits (field true false
      (unframeBits y)))) ++ frameBits (unframeBits (field false true (unframeBits y))))
    (polyAppend (hA.comp polyDelimit) hB) (fun x => ?_)
  simp only [unframeBits_encode, decPair, frameBits_eq]
  rfl

theorem Rep.of_pair {β : Type} [BitstringEncoding β] {g : List Bool × List Bool → β}
    (hg : IsPolyTime g) : Rep g :=
  Rep.of_dec hg decPair isPolyTime_decPair decPair_encode

theorem Rep.of_list {β : Type} [BitstringEncoding β] {g : List Bool → β}
    (hg : IsPolyTime g) : Rep g :=
  Rep.of_dec hg unframeBits isPolyTime_unframeBits unframeBits_encode

end Cslib.Complexity.PolynomialEncoding.Fueled
