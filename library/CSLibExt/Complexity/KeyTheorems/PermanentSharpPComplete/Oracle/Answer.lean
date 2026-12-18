/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Scan
public import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Reading the input and the first oracle answer of an oracle history

An oracle machine with history sees a pair `(x, h)` of its input `x` and the list `h` of the
queries asked so far, each with its answer. This file shows that two projections of such a pair
are polynomial-time for the canonical encodings: the input itself (`isPolyTime_historyInput`),
and the input together with the binary code of the answer to the first query, `0` when there is
none (`isPolyTime_firstAns`).

Both are finite-state scans on the canonical encodings, which frame the input as a
self-delimiting block and each query-answer pair as a self-delimiting block whose payload is the
framed query followed by the binary code of the answer.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-- **The input of an oracle history is polynomial-time.** The first projection from pairs of a
bit list and a list of pairs of a bit list and a natural number is polynomial-time computable for
the canonical encodings. -/
theorem isPolyTime_historyInput :
    IsPolyTime (Prod.fst : List Bool × List (List Bool × ℕ) → List Bool) := by
  refine polyEncoded (isPolyTime_frameField true false) ?_
  rintro ⟨x, l⟩
  change frameField true false (delimit (bitEncode x) ++ bitEncode l) = bitEncode x
  simp [frameField_delimit]

/-- **Answer to the first query.** For a list of query-answer pairs, the answer of its first
pair, and $0$ for the empty list. -/
def firstAns (l : List (List Bool × ℕ)) : ℕ := (l.head?.map Prod.snd).getD 0

@[simp] theorem firstAns_nil : firstAns [] = 0 := rfl

@[simp] theorem firstAns_cons (q : List Bool × ℕ) (l : List (List Bool × ℕ)) :
    firstAns (q :: l) = q.2 := rfl

-- **Bit-level form of the first answer.** For a bit list $s$: the payload of the first frame of
-- $s$, delimited again, followed by the canonical encoding `frameBits` of the bits that follow the
-- first frame inside the payload of the first frame of the rest of $s$ after its first frame.
def ansRaw (s : List Bool) : List Bool :=
  delimit (frameField true false s) ++
    frameBits (frameField false true (frameField true false (frameField false true s)))

theorem isPolyTime_ansRaw : IsPolyTime ansRaw := by
  have h := polyAppend ((isPolyTime_frameField true false).comp polyDelimit)
    ((((isPolyTime_frameField false true).comp (isPolyTime_frameField true false)).comp
      (isPolyTime_frameField false true)).comp isPolyTime_frameBits)
  exact h

/-- **The first oracle answer is polynomial-time.** The map sending a pair of a bit list $x$ and
a list $h$ of pairs of a bit list and a natural number to the pair of $x$ and the binary code of
the answer of the first pair of $h$ ($0$ if $h$ is empty) is polynomial-time computable for the
canonical encodings. -/
theorem isPolyTime_firstAns :
    IsPolyTime (fun p : List Bool × List (List Bool × ℕ) =>
      (p.1, Computability.encodeNat (firstAns p.2))) := by
  refine polyEncoded isPolyTime_ansRaw ?_
  rintro ⟨x, l⟩
  change ansRaw (delimit (bitEncode x) ++ bitEncode l) =
    delimit (bitEncode x) ++ bitEncode (Computability.encodeNat (firstAns l))
  suffices h : frameField false true (frameField true false (bitEncode l)) =
      Computability.encodeNat (firstAns l) by
    simp [ansRaw, frameField_delimit, h, frameBits_eq]
  cases l with
  | nil => rfl
  | cons q t =>
    obtain ⟨bs, n⟩ := q
    have e : bitEncode ((bs, n) :: t) =
        delimit (delimit (bitEncode bs) ++ Computability.encodeNat n) ++ bitEncode t := rfl
    simp [e, frameField_delimit]

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle
