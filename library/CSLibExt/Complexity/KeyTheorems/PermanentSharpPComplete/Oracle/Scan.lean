/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import CSLibExt.Computability.Complexity.PairEncodingConverter

/-!
# Finite-state scans used by the oracle plumbing

Equational tools for the finite-state scans `StreamScan.scan`: the state and output after a prefix
(`scanRun`), splitting a scan at a concatenation (`scan_append`), and scanning a concatenation of
blocks that each return to the same state (`scanRun_flatMap`). Two scans used several times: the
payload or the rest of the first self-delimiting frame (`frameField`), total on all bit lists, and
the canonical encoding of a bit list (`frameBits`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan

-- **State and output of a scan after a prefix.** For a transition function `step`, a state `q` and
-- a bit list `l`, the state reached and the concatenated outputs of the transitions when `l` is
-- read from `q`.
def scanRun {Q : Type} (step : Q → Bool → Q × List Bool) : Q → List Bool → Q × List Bool
  | q, [] => (q, [])
  | q, b :: l =>
    ((scanRun step (step q b).1 l).1, (step q b).2 ++ (scanRun step (step q b).1 l).2)

section Run

variable {Q : Type} (step : Q → Bool → Q × List Bool)

theorem scan_append (finish : Q → List Bool) (q : Q) (l r : List Bool) :
    scan step finish q (l ++ r) =
      (scanRun step q l).2 ++ scan step finish (scanRun step q l).1 r := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih => simp [scan, scanRun, ih]

theorem scanRun_append (q : Q) (l r : List Bool) :
    scanRun step q (l ++ r) =
      ((scanRun step (scanRun step q l).1 r).1,
        (scanRun step q l).2 ++ (scanRun step (scanRun step q l).1 r).2) := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih => simp [scanRun, ih]

theorem scanRun_flatMap {α : Type} (q : Q) (g h : α → List Bool)
    (hg : ∀ a, scanRun step q (g a) = (q, h a)) (xs : List α) :
    scanRun step q (xs.flatMap g) = (q, xs.flatMap h) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons, scanRun_append, hg, ih]

theorem scan_eq (finish : Q → List Bool) (q : Q) (l : List Bool) :
    scan step finish q l = (scanRun step q l).2 ++ finish (scanRun step q l).1 := by
  have h := scan_append step finish q l []
  rw [List.append_nil] at h
  exact h

end Run

/-! ### The first frame of a bit list -/

-- **Transitions of the first-frame scan.** State `some false` expects a marker of the first frame,
-- `some true` a payload bit, and `none` means the first frame has ended. Payload bits are emitted
-- when `left` holds and the bits after the frame when `right` holds.
def frameStep (left right : Bool) : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, if right then [b] else [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, if left then [b] else [])

-- **Fields of the first frame.** Read a bit list as marker-payload pairs `true, b` up to the first
-- marker `false`: the payload bits `b` read before that marker (when `left` holds) followed by all
-- bits after it (when `right` holds). On a list without such a marker, the payload bits of its
-- complete pairs (when `left` holds) and nothing else.
def frameField (left right : Bool) : List Bool → List Bool :=
  scan (frameStep left right) (fun _ => []) (some false)

theorem frameField_delimit (left right : Bool) (p r : List Bool) :
    frameField left right (delimit p ++ r) =
      (if left then p else []) ++ (if right then r else []) := by
  have tail : scan (frameStep left right) (fun _ => []) none r = if right then r else [] := by
    induction r with
    | nil => cases right <;> rfl
    | cons b r ih => cases right <;> simp_all [scan, frameStep]
  induction p with
  | nil => simpa [frameField, delimit, scan, frameStep] using tail
  | cons b p ih => cases left <;> simp_all [frameField, delimit, scan, frameStep]

theorem isPolyTime_frameField (left right : Bool) : IsPolyTime (frameField left right) :=
  polyScan _ _ _

/-! ### The canonical encoding of a bit list -/

-- **Transitions of the bit-list encoder.** Each bit `b` is written as `true, b, false`.
def frameBitsStep (_ : Unit) (b : Bool) : Unit × List Bool := ((), [true, b, false])

-- **Bit-list encoder as a scan.** Each bit `b` is written as `true, b, false`, and nothing is
-- written at the end.
def frameBits : List Bool → List Bool := scan frameBitsStep (fun _ => []) ()

theorem frameBits_eq (r : List Bool) : frameBits r = bitEncode r := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_list]
  induction r with
  | nil => rfl
  | cons b r ih =>
    simp only [frameBits, Cslib.Complexity.DenseSAT.Converter.encSnd] at ih ⊢
    simp [scan, frameBitsStep, ih]

theorem isPolyTime_frameBits : IsPolyTime frameBits := polyScan _ _ _

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle
