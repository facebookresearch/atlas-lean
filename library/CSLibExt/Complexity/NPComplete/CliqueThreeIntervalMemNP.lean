/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueThreeIntervalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.Finset.Sort

/-!
# CLIQUE on 3-interval graphs belongs to NP

This module proves `cliqueThreeInterval_mem_NP`, establishing that `cliqueThreeIntervalDec`
belongs to `Cslib.Complexity.NP`. The verifier and proof are derived here.

Encoding and certificate format: an instance `(n, es, K)` and a certificate `(esSorted, cs, model)`
use the repository's canonical `MetaMathlibExt.BitstringEncoding`, where `esSorted` lists the edges
of `es` in strictly increasing lexicographic order, `cs` lists `K` clique vertices in strictly
increasing order, and `model` assigns three closed natural-number intervals to each non-isolated
vertex in strictly increasing vertex order.

## References

- [A. Butman, D. Hermelin, M. Lewenstein and D. Rawitz, *Optimization problems in
  multiple-interval graphs*][butman2010multiple] (not read; unverified): cited for NP-completeness
  of maximum clique on `t`-interval graphs for `t ≥ 3`.
- [M. C. Francis, D. Gonçalves and P. Ochem, *The maximum clique problem in multiple interval
  graphs*][francis2015clique] (not read; unverified): cited as recording NP-completeness for
  `t`-interval graphs when `t ≥ 3`.
- [Garey and Johnson, *Computers and Intractability* (problem GT19)][garey1979computers]
  (not read; unverified): cited for problem `[GT19]` CLIQUE.
- [W. T. Trotter and F. Harary, *On double and multiple interval graphs*][trotter1979multiple]
  (not read; unverified): cited for the definition of `t`-interval graphs.
- [D. B. West and D. B. Shmoys, *Recognizing graphs with fixed interval number is
  NP-complete*][west1984interval] (not read; unverified): cited for NP-completeness of recognizing
  `t`-interval graphs for `t ≥ 2`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueThreeInterval

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.NPComplete.IntervalNumberAtMostK (IsMultipleIntervalGraph)

private abbrev Bits := List Bool
private abbrev Interval := ℕ × ℕ
private abbrev ThreeIntervals := Interval × Interval × Interval
private abbrev ModelRow := ℕ × ThreeIntervals
private abbrev Cert := List (ℕ × ℕ) × List ℕ × List ModelRow

/-! ### Decoded-value predicates -/

private def ivMeet (a b : Interval) : Bool :=
  decide (a.1 ≤ b.2) && decide (b.1 ≤ a.2)

private def iv3Meet (a b : ThreeIntervals) : Bool :=
  ivMeet a.1 b.1 || ivMeet a.1 b.2.1 || ivMeet a.1 b.2.2 ||
  ivMeet a.2.1 b.1 || ivMeet a.2.1 b.2.1 || ivMeet a.2.1 b.2.2 ||
  ivMeet a.2.2 b.1 || ivMeet a.2.2 b.2.1 || ivMeet a.2.2 b.2.2

private def iv3Valid (a : ThreeIntervals) : Bool :=
  decide (a.1.1 ≤ a.1.2) && decide (a.2.1.1 ≤ a.2.1.2) && decide (a.2.2.1 ≤ a.2.2.2)

private def lexLt (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 < b.2))

private def hasEdge (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  es.any fun e => decide (e.1 = u) && decide (e.2 = v)

private def adjEdge (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  hasEdge es u v || hasEdge es v u

private def zeroIv3 : ThreeIntervals := ((0, 0), (0, 0), (0, 0))

/-! ### Executable bitstring verifier -/

private def natLtB (a b : Bits) : Bool := decide (decodeNat a < decodeNat b)

private def natLeB (a b : Bits) : Bool := !natLtB b a

private def natEqB (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)

private def pairEqB (p q : Bits) : Bool :=
  natEqB (firstFrame p) (firstFrame q) && natEqB (afterFrame p) (afterFrame q)

private def lexLtB (p q : Bits) : Bool :=
  natLtB (firstFrame p) (firstFrame q) ||
    (natEqB (firstFrame p) (firstFrame q) && natLtB (afterFrame p) (afterFrame q))

private def ivMeetB (a b : Bits) : Bool :=
  natLeB (firstFrame a) (afterFrame b) && natLeB (firstFrame b) (afterFrame a)

private def iv3ValidB (t : Bits) : Bool :=
  let t0 := firstFrame t
  let t1 := firstFrame (afterFrame t)
  let t2 := afterFrame (afterFrame t)
  natLeB (firstFrame t0) (afterFrame t0) &&
    natLeB (firstFrame t1) (afterFrame t1) &&
    natLeB (firstFrame t2) (afterFrame t2)

private def iv3MeetB (a b : Bits) : Bool :=
  let a0 := firstFrame a
  let a1 := firstFrame (afterFrame a)
  let a2 := afterFrame (afterFrame a)
  let b0 := firstFrame b
  let b1 := firstFrame (afterFrame b)
  let b2 := afterFrame (afterFrame b)
  ivMeetB a0 b0 || ivMeetB a0 b1 || ivMeetB a0 b2 ||
  ivMeetB a1 b0 || ivMeetB a1 b1 || ivMeetB a1 b2 ||
  ivMeetB a2 b0 || ivMeetB a2 b1 || ivMeetB a2 b2

private def hasEdgeB (esB uB vB : Bits) : Bool :=
  anyF (fun uv e => natEqB (firstFrame uv) (firstFrame e) &&
    natEqB (afterFrame uv) (afterFrame e)) (delimit uB ++ vB) esB

private def adjEdgeB (esB uB vB : Bits) : Bool :=
  hasEdgeB esB uB vB || hasEdgeB esB vB uB

private def decOkB (s : Bits) : Bool :=
  (bitDecode (α := CliqueThreeIntervalInstance) (firstFrame s)).isSome &&
    (bitDecode (α := Cert) (afterFrame s)).isSome

private def kOkB (s : Bits) : Bool :=
  let x := firstFrame s
  let nB := firstFrame x
  let kB := afterFrame (afterFrame x)
  !kB.isEmpty && natLeB kB nB

private def edgesSimpleB (s : Bits) : Bool :=
  let x := firstFrame s
  let nB := firstFrame x
  let esB := firstFrame (afterFrame x)
  allF (fun ne e =>
    natLtB (firstFrame e) (firstFrame ne) &&
    natLtB (afterFrame e) (firstFrame ne) &&
    !natEqB (firstFrame e) (afterFrame e) &&
    !hasEdgeB (afterFrame ne) (afterFrame e) (firstFrame e))
    (delimit nB ++ esB) esB

private def edgesNodupB (s : Bits) : Bool :=
  let x := firstFrame s
  let w := afterFrame s
  let nB := firstFrame x
  let esB := firstFrame (afterFrame x)
  let esSB := firstFrame w
  all2 (fun _ _ _ => true) [] esB esSB &&
    (esSB.isEmpty ||
      all2 (fun _ p q => lexLtB p q) [] esSB
        (afterFrame esSB ++ delimit (delimit nB ++ nB))) &&
    allF (fun esB' e => anyF (fun e' f => pairEqB e' f) e esB') esB esSB

private def cliqueOkB (s : Bits) : Bool :=
  let x := firstFrame s
  let w := afterFrame s
  let nB := firstFrame x
  let esB := firstFrame (afterFrame x)
  let kB := afterFrame (afterFrame x)
  let csB := firstFrame (afterFrame w)
  frameCountEq kB csB &&
    !csB.isEmpty &&
    all2 (fun _ a b => natLtB a b) [] csB (afterFrame csB ++ delimit nB) &&
    allF (fun ce u =>
      allF (fun ceu v =>
        natEqB (afterFrame ceu) v ||
          adjEdgeB (firstFrame ceu) (afterFrame ceu) v)
        (delimit (firstFrame ce) ++ u) (afterFrame ce))
      (delimit esB ++ csB) csB

private def modelOkB (s : Bits) : Bool :=
  let x := firstFrame s
  let w := afterFrame s
  let nB := firstFrame x
  let esB := firstFrame (afterFrame x)
  let modB := afterFrame (afterFrame w)
  allF (fun _ row => iv3ValidB (afterFrame row)) [] modB &&
    (modB.isEmpty ||
      all2 (fun _ r1 r2 => natLtB (firstFrame r1) (firstFrame r2)) [] modB
        (afterFrame modB ++ delimit (delimit nB ++ bitEncode zeroIv3))) &&
    allF (fun modB' e =>
      anyF (fun u row => natEqB u (firstFrame row)) (firstFrame e) modB' &&
      anyF (fun v row => natEqB v (firstFrame row)) (afterFrame e) modB')
      modB esB

private def modelGraphOkB (s : Bits) : Bool :=
  let x := firstFrame s
  let w := afterFrame s
  let esB := firstFrame (afterFrame x)
  let modB := afterFrame (afterFrame w)
  allF (fun em r1 =>
    allF (fun er1 r2 =>
      natEqB (firstFrame (afterFrame er1)) (firstFrame r2) ||
        (adjEdgeB (firstFrame er1) (firstFrame (afterFrame er1)) (firstFrame r2) ==
          iv3MeetB (afterFrame (afterFrame er1)) (afterFrame r2)))
      (delimit (firstFrame em) ++ r1) (afterFrame em))
    (delimit esB ++ modB) modB

private def verifyRaw (s : Bits) : Bool :=
  decOkB s && kOkB s && edgesSimpleB s && edgesNodupB s &&
    cliqueOkB s && modelOkB s && modelGraphOkB s

private def verify (p : Bits × Bits) : Bool :=
  verifyRaw (delimit p.1 ++ p.2)

/-! ### Polynomial-time computability of the verifier -/

private theorem polyNatLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => natLeB (a s) (b s) :=
  polyNotB (polyNatLt hb ha)

private theorem polyPairEq {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => pairEqB (p s) (q s) :=
  IsPolyTime.combine Bool.and
    (polyNatEq (hp.comp polyFirstFrame) (hq.comp polyFirstFrame))
    (polyNatEq (hp.comp polyAfterFrame) (hq.comp polyAfterFrame))

private theorem polyLexLt {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => lexLtB (p s) (q s) :=
  IsPolyTime.combine Bool.or
    (polyNatLt (hp.comp polyFirstFrame) (hq.comp polyFirstFrame))
    (IsPolyTime.combine Bool.and
      (polyNatEq (hp.comp polyFirstFrame) (hq.comp polyFirstFrame))
      (polyNatLt (hp.comp polyAfterFrame) (hq.comp polyAfterFrame)))

private theorem polyIvMeet {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => ivMeetB (a s) (b s) :=
  IsPolyTime.combine Bool.and
    (polyNatLe (ha.comp polyFirstFrame) (hb.comp polyAfterFrame))
    (polyNatLe (hb.comp polyFirstFrame) (ha.comp polyAfterFrame))

private theorem polyIv3Valid {t : Bits → Bits} (ht : IsPolyTime t) :
    IsPolyTime fun s => iv3ValidB (t s) := by
  have ht0 := ht.comp polyFirstFrame
  have ht1 := (ht.comp polyAfterFrame).comp polyFirstFrame
  have ht2 := (ht.comp polyAfterFrame).comp polyAfterFrame
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (polyNatLe (ht0.comp polyFirstFrame) (ht0.comp polyAfterFrame))
      (polyNatLe (ht1.comp polyFirstFrame) (ht1.comp polyAfterFrame)))
    (polyNatLe (ht2.comp polyFirstFrame) (ht2.comp polyAfterFrame))

private theorem polyIv3Meet {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => iv3MeetB (a s) (b s) := by
  have ha0 := ha.comp polyFirstFrame
  have ha1 := (ha.comp polyAfterFrame).comp polyFirstFrame
  have ha2 := (ha.comp polyAfterFrame).comp polyAfterFrame
  have hb0 := hb.comp polyFirstFrame
  have hb1 := (hb.comp polyAfterFrame).comp polyFirstFrame
  have hb2 := (hb.comp polyAfterFrame).comp polyAfterFrame
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or
      (IsPolyTime.combine Bool.or
        (IsPolyTime.combine Bool.or
          (IsPolyTime.combine Bool.or
            (IsPolyTime.combine Bool.or
              (IsPolyTime.combine Bool.or
                (IsPolyTime.combine Bool.or (polyIvMeet ha0 hb0) (polyIvMeet ha0 hb1))
                (polyIvMeet ha0 hb2))
              (polyIvMeet ha1 hb0))
            (polyIvMeet ha1 hb1))
          (polyIvMeet ha1 hb2))
        (polyIvMeet ha2 hb0))
      (polyIvMeet ha2 hb1))
    (polyIvMeet ha2 hb2)

private theorem polyHasEdge {esB uB vB : Bits → Bits}
    (hes : IsPolyTime esB) (hu : IsPolyTime uB) (hv : IsPolyTime vB) :
    IsPolyTime fun s => hasEdgeB (esB s) (uB s) (vB s) :=
  polyAnyF
    (IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)))
    (polyPack hu hv) hes

private theorem polyAdjEdge {esB uB vB : Bits → Bits}
    (hes : IsPolyTime esB) (hu : IsPolyTime uB) (hv : IsPolyTime vB) :
    IsPolyTime fun s => adjEdgeB (esB s) (uB s) (vB s) :=
  IsPolyTime.combine Bool.or (polyHasEdge hes hu hv) (polyHasEdge hes hv hu)

private theorem polyDecOk : IsPolyTime decOkB := by
  have hPair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hInst : PolyDecodable CliqueThreeIntervalInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hPair) polyDecodable_nat)
  have hIv3 : PolyDecodable ThreeIntervals :=
    polyDecodable_prod hPair (polyDecodable_prod hPair hPair)
  have hCert : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list hPair)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat hIv3)))
  exact IsPolyTime.combine Bool.and (hInst _ polyFirstFrame) (hCert _ polyAfterFrame)

private theorem polyKOk : IsPolyTime kOkB := by
  have hn := polyFirstFrame.comp polyFirstFrame
  have hk := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  exact IsPolyTime.combine Bool.and (polyNotB (hk.comp polyIsEmpty)) (polyNatLe hk hn)

private theorem polyEdgesSimple : IsPolyTime edgesSimpleB := by
  have hn := polyFirstFrame.comp polyFirstFrame
  have hes := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hbody : IsPolyTime fun s =>
      natLtB (firstFrame (afterFrame s)) (firstFrame (firstFrame s)) &&
      natLtB (afterFrame (afterFrame s)) (firstFrame (firstFrame s)) &&
      !natEqB (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) &&
      !hasEdgeB (afterFrame (firstFrame s)) (afterFrame (afterFrame s))
        (firstFrame (afterFrame s)) :=
    IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and
          (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyFirstFrame))
          (polyNatLt (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyFirstFrame)))
        (polyNotB (polyNatEq (polyAfterFrame.comp polyFirstFrame)
          (polyAfterFrame.comp polyAfterFrame))))
      (polyNotB (polyHasEdge (polyFirstFrame.comp polyAfterFrame)
        (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)))
  exact polyAllF (P := fun ne e =>
    natLtB (firstFrame e) (firstFrame ne) &&
    natLtB (afterFrame e) (firstFrame ne) &&
    !natEqB (firstFrame e) (afterFrame e) &&
    !hasEdgeB (afterFrame ne) (afterFrame e) (firstFrame e)) hbody (polyPack hn hes) hes

private theorem polyEdgesNodup : IsPolyTime edgesNodupB := by
  have hn := polyFirstFrame.comp polyFirstFrame
  have hes := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hesS := polyAfterFrame.comp polyFirstFrame
  have hlen : IsPolyTime fun s => all2 (fun _ _ _ => true) []
      (firstFrame (afterFrame (firstFrame s))) (firstFrame (afterFrame s)) :=
    polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) hes hesS
  have hsent := polyAppend (hesS.comp polyAfterFrame) ((polyPack hn hn).comp polyDelimit)
  have hlex : IsPolyTime fun s => lexLtB (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyLexLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  have hinc := IsPolyTime.combine Bool.or (hesS.comp polyIsEmpty)
    (polyAll2 (P := fun _ p q => lexLtB p q) hlex (polyConst []) hesS hsent)
  have hsub := polyAllF (P := fun esB' e => anyF (fun e' f => pairEqB e' f) e esB')
    (polyAnyF (P := fun e' f => pairEqB e' f) (polyPairEq polyFirstFrame polyAfterFrame)
      polyAfterFrame polyFirstFrame)
    hes hesS
  exact IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and hlen hinc) hsub

private theorem polyCliqueOk : IsPolyTime cliqueOkB := by
  have hn := polyFirstFrame.comp polyFirstFrame
  have hes := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hk := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have hcs := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hcnt := polyFrameCountEq hk hcs
  have hne := polyNotB (hcs.comp polyIsEmpty)
  have hnatlt : IsPolyTime fun s =>
      natLtB (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  have hinc := polyAll2 (P := fun _ a b => natLtB a b) hnatlt
    (polyConst []) hcs (polyAppend (hcs.comp polyAfterFrame) (hn.comp polyDelimit))
  have hinner : IsPolyTime fun s =>
      natEqB (afterFrame (firstFrame s)) (afterFrame s) ||
        adjEdgeB (firstFrame (firstFrame s)) (afterFrame (firstFrame s)) (afterFrame s) :=
    IsPolyTime.combine Bool.or
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) polyAfterFrame)
      (polyAdjEdge (polyFirstFrame.comp polyFirstFrame)
        (polyFirstFrame.comp polyAfterFrame) polyAfterFrame)
  have hclq := polyAllF
    (P := fun ce u =>
      allF (fun ceu v =>
        natEqB (afterFrame ceu) v ||
          adjEdgeB (firstFrame ceu) (afterFrame ceu) v)
        (delimit (firstFrame ce) ++ u) (afterFrame ce))
    (polyAllF
      (P := fun ceu v =>
        natEqB (afterFrame ceu) v || adjEdgeB (firstFrame ceu) (afterFrame ceu) v)
      hinner
      (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
      (polyFirstFrame.comp polyAfterFrame))
    (polyPack hes hcs) hcs
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and hcnt hne) hinc) hclq

private theorem polyModelOk : IsPolyTime modelOkB := by
  have hn := polyFirstFrame.comp polyFirstFrame
  have hes := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hmod := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hiv : IsPolyTime fun s => iv3ValidB (afterFrame (afterFrame s)) :=
    polyIv3Valid (polyAfterFrame.comp polyAfterFrame)
  have hval := polyAllF (P := fun _ row => iv3ValidB (afterFrame row)) hiv (polyConst []) hmod
  have hsent := polyAppend (hmod.comp polyAfterFrame)
    ((polyPack hn (polyConst (bitEncode zeroIv3))).comp polyDelimit)
  have hrowlt : IsPolyTime fun s =>
      natLtB (firstFrame (firstFrame (afterFrame s))) (firstFrame (afterFrame (afterFrame s))) :=
    polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  have hinc := IsPolyTime.combine Bool.or (hmod.comp polyIsEmpty)
    (polyAll2 (P := fun _ r1 r2 => natLtB (firstFrame r1) (firstFrame r2))
      hrowlt (polyConst []) hmod hsent)
  have hcov := polyAllF
    (P := fun modB' e =>
      anyF (fun u row => natEqB u (firstFrame row)) (firstFrame e) modB' &&
      anyF (fun v row => natEqB v (firstFrame row)) (afterFrame e) modB')
    (IsPolyTime.combine Bool.and
      (polyAnyF (P := fun u row => natEqB u (firstFrame row))
        (polyNatEq polyFirstFrame (polyAfterFrame.comp polyFirstFrame))
        (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
      (polyAnyF (P := fun v row => natEqB v (firstFrame row))
        (polyNatEq polyFirstFrame (polyAfterFrame.comp polyFirstFrame))
        (polyAfterFrame.comp polyAfterFrame) polyFirstFrame))
    hmod hes
  exact IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and hval hinc) hcov

private theorem polyModelGraphOk : IsPolyTime modelGraphOkB := by
  have hes := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hmod := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hinner : IsPolyTime fun s =>
      natEqB (firstFrame (afterFrame (firstFrame s))) (firstFrame (afterFrame s)) ||
        (adjEdgeB (firstFrame (firstFrame s)) (firstFrame (afterFrame (firstFrame s)))
          (firstFrame (afterFrame s)) ==
          iv3MeetB (afterFrame (afterFrame (firstFrame s))) (afterFrame (afterFrame s))) :=
    IsPolyTime.combine Bool.or
      (polyNatEq ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
        (polyAfterFrame.comp polyFirstFrame))
      (IsPolyTime.combine (· == ·)
        (polyAdjEdge (polyFirstFrame.comp polyFirstFrame)
          ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
          (polyAfterFrame.comp polyFirstFrame))
        (polyIv3Meet ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame)
          (polyAfterFrame.comp polyAfterFrame)))
  exact polyAllF
    (P := fun em r1 =>
      allF (fun er1 r2 =>
        natEqB (firstFrame (afterFrame er1)) (firstFrame r2) ||
          (adjEdgeB (firstFrame er1) (firstFrame (afterFrame er1)) (firstFrame r2) ==
            iv3MeetB (afterFrame (afterFrame er1)) (afterFrame r2)))
        (delimit (firstFrame em) ++ r1) (afterFrame em))
    (polyAllF
      (P := fun er1 r2 =>
        natEqB (firstFrame (afterFrame er1)) (firstFrame r2) ||
          (adjEdgeB (firstFrame er1) (firstFrame (afterFrame er1)) (firstFrame r2) ==
            iv3MeetB (afterFrame (afterFrame er1)) (afterFrame r2)))
      hinner
      (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
      (polyFirstFrame.comp polyAfterFrame))
    (polyPack hes hmod) hmod

private theorem polyVerifyRaw : IsPolyTime verifyRaw :=
  IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and
          (IsPolyTime.combine Bool.and
            (IsPolyTime.combine Bool.and polyDecOk polyKOk)
            polyEdgesSimple)
          polyEdgesNodup)
        polyCliqueOk)
      polyModelOk)
    polyModelGraphOk

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hunpack : IsPolyTime fun s =>
      delimit (unframeBits (firstFrame s)) ++ unframeBits (afterFrame s) :=
    polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  exact polyFromRaw (hunpack.comp polyVerifyRaw) fun ⟨x, w⟩ => by
    change verifyRaw
      (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
        unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) =
      verify (x, w)
    rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]
    rfl

/-! ### Decoding specification of the verifier -/

private theorem decode_nat_eq {s : Bits} {n : ℕ} (h : bitDecode (α := ℕ) s = some n) :
    decodeNat s = n :=
  Option.some.inj h

private theorem decode_pair_pack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {s t : Bits} {a : α} {b : β} (hs : bitDecode s = some a) (ht : bitDecode t = some b) :
    bitDecode (α := α × β) (delimit s ++ t) = some (a, b) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp [hs, ht]

private theorem decode_list_nil_iff {α : Type} [BitstringEncoding α] {s : Bits} {as : List α}
    (h : bitDecode (α := List α) s = some as) : s.isEmpty = decide (as = []) := by
  cases s with
  | nil =>
    have h' : as = [] := Option.some.inj h.symm
    simp [h']
  | cons b s' =>
    change (undelimitBlocks (b :: s')).bind (List.mapM bitDecode) = some as at h
    obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp h
    have hne : bs ≠ [] := by
      intro heq
      have hlen := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs
      simp [heq] at hlen
    have hane : as ≠ [] := by
      intro heq
      have := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some bitDecode hm
      simp [heq] at this
      exact hne (List.eq_nil_of_length_eq_zero this.symm)
    simp [hane]

private theorem decode_afterFrame_append_sentinel {α : Type} [BitstringEncoding α]
    {s q : Bits} {a : α} {as : List α} {z : α}
    (hs : bitDecode (α := List α) s = some (a :: as))
    (hq : bitDecode (α := α) q = some z) :
    bitDecode (α := List α) (afterFrame s ++ delimit q) = some (as ++ [z]) := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some (a :: as) at hs
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hs
  cases bs with
  | nil => simp at hm
  | cons b bs' =>
    have hseq := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs
    simp only [List.map_cons, List.flatten_cons] at hseq
    rw [hseq, afterFrame_delimit]
    have hcat : (bs'.map delimit).flatten ++ delimit q = ((bs' ++ [q]).map delimit).flatten := by
      simp
    change (undelimitBlocks ((bs'.map delimit).flatten ++ delimit q)).bind (List.mapM bitDecode) = _
    rw [hcat, undelimitBlocks_flatten_delimit]
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases hb : bitDecode (α := α) b with
    | none => simp [hb] at hm
    | some a' =>
    cases hbs' : bs'.mapM (bitDecode (α := α)) with
    | none => simp [hb, hbs'] at hm
    | some as' =>
      simp only [hb, hbs', Option.pure_def, Option.some.injEq, List.cons.injEq] at hm
      obtain ⟨_, rfl⟩ := hm
      simp [List.mapM_append, hbs', hq]

-- Checking `all2` against a list shifted by one element with a sentinel checks pairwise strict
-- order together with the sentinel bound on every element.
private theorem pairwise_and_bound_of_zip_sentinel {α : Type} {R : α → α → Prop}
    [DecidableRel R] (htrans : ∀ {a b c}, R a b → R b c → R a c)
    {a : α} {as : List α} {z : α} :
    (((a :: as).zip (as ++ [z])).all fun p => decide (R p.1 p.2)) = true ↔
      (a :: as).Pairwise R ∧ ∀ x ∈ a :: as, R x z := by
  induction as generalizing a with
  | nil => simp
  | cons b as ih =>
    have hstep : ((a :: b :: as).zip ((b :: as) ++ [z])).all (fun p => decide (R p.1 p.2)) =
        (decide (R a b) && ((b :: as).zip (as ++ [z])).all (fun p => decide (R p.1 p.2))) := rfl
    rw [hstep, Bool.and_eq_true, decide_eq_true_eq, ih]
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨hab, ⟨hbp, hpw⟩, hbz, hasz⟩
      exact ⟨⟨⟨hab, fun y hy => htrans hab (hbp y hy)⟩, hbp, hpw⟩, htrans hab hbz, hbz, hasz⟩
    · rintro ⟨⟨⟨hab, _⟩, hbp, hpw⟩, _, hbz, hasz⟩
      exact ⟨hab, ⟨hbp, hpw⟩, hbz, hasz⟩

private theorem ivMeetB_eq {aB bB : Bits} {a b : Interval}
    (ha : bitDecode aB = some a) (hb : bitDecode bB = some b) :
    ivMeetB aB bB = ivMeet a b := by
  obtain ⟨ha1, ha2⟩ := decode_pair_fields ha
  obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
  have h1 : (!decide (b.2 < a.1)) = decide (a.1 ≤ b.2) := by
    by_cases h : a.1 ≤ b.2
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]
  have h2 : (!decide (a.2 < b.1)) = decide (b.1 ≤ a.2) := by
    by_cases h : b.1 ≤ a.2
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]
  simp [ivMeetB, ivMeet, natLeB, natLtB, decode_nat_eq ha1, decode_nat_eq ha2,
    decode_nat_eq hb1, decode_nat_eq hb2, h1, h2]

private theorem iv3ValidB_eq {tB : Bits} {t : ThreeIntervals} (ht : bitDecode tB = some t) :
    iv3ValidB tB = iv3Valid t := by
  obtain ⟨h0, h12⟩ := decode_pair_fields ht
  obtain ⟨h1, h2⟩ := decode_pair_fields h12
  obtain ⟨h0l, h0r⟩ := decode_pair_fields h0
  obtain ⟨h1l, h1r⟩ := decode_pair_fields h1
  obtain ⟨h2l, h2r⟩ := decode_pair_fields h2
  have c0 : (!decide (t.1.2 < t.1.1)) = decide (t.1.1 ≤ t.1.2) := by
    by_cases h : t.1.1 ≤ t.1.2
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]
  have c1 : (!decide (t.2.1.2 < t.2.1.1)) = decide (t.2.1.1 ≤ t.2.1.2) := by
    by_cases h : t.2.1.1 ≤ t.2.1.2
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]
  have c2 : (!decide (t.2.2.2 < t.2.2.1)) = decide (t.2.2.1 ≤ t.2.2.2) := by
    by_cases h : t.2.2.1 ≤ t.2.2.2
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]
  simp [iv3ValidB, iv3Valid, natLeB, natLtB, decode_nat_eq h0l, decode_nat_eq h0r,
    decode_nat_eq h1l, decode_nat_eq h1r, decode_nat_eq h2l, decode_nat_eq h2r, c0, c1, c2]

private theorem iv3MeetB_eq {aB bB : Bits} {a b : ThreeIntervals}
    (ha : bitDecode aB = some a) (hb : bitDecode bB = some b) :
    iv3MeetB aB bB = iv3Meet a b := by
  obtain ⟨ha0, ha12⟩ := decode_pair_fields ha
  obtain ⟨ha1, ha2⟩ := decode_pair_fields ha12
  obtain ⟨hb0, hb12⟩ := decode_pair_fields hb
  obtain ⟨hb1, hb2⟩ := decode_pair_fields hb12
  simp [iv3MeetB, iv3Meet, ivMeetB_eq ha0 hb0, ivMeetB_eq ha0 hb1, ivMeetB_eq ha0 hb2,
    ivMeetB_eq ha1 hb0, ivMeetB_eq ha1 hb1, ivMeetB_eq ha1 hb2,
    ivMeetB_eq ha2 hb0, ivMeetB_eq ha2 hb1, ivMeetB_eq ha2 hb2]

private theorem hasEdgeB_eq {esB uB vB : Bits} {es : List (ℕ × ℕ)} {u v : ℕ}
    (hes : bitDecode esB = some es) (hu : bitDecode uB = some u) (hv : bitDecode vB = some v) :
    hasEdgeB esB uB vB = hasEdge es u v := by
  unfold hasEdgeB hasEdge
  rw [anyF_decode hes (Q := fun e => decide (e.1 = u) && decide (e.2 = v))]
  intro eB e he
  obtain ⟨he1, he2⟩ := decode_pair_fields he
  simp [natEqB, firstFrame_delimit, afterFrame_delimit, decode_nat_eq hu, decode_nat_eq hv,
    decode_nat_eq he1, decode_nat_eq he2, eq_comm]

private theorem adjEdgeB_eq {esB uB vB : Bits} {es : List (ℕ × ℕ)} {u v : ℕ}
    (hes : bitDecode esB = some es) (hu : bitDecode uB = some u) (hv : bitDecode vB = some v) :
    adjEdgeB esB uB vB = adjEdge es u v := by
  simp [adjEdgeB, adjEdge, hasEdgeB_eq hes hu hv, hasEdgeB_eq hes hv hu]

private theorem hasEdge_eq_true {es : List (ℕ × ℕ)} {u v : ℕ} :
    hasEdge es u v = true ↔ (u, v) ∈ es := by
  simp [hasEdge]

private theorem adjEdge_eq_true {es : List (ℕ × ℕ)} {u v : ℕ} :
    adjEdge es u v = true ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp [adjEdge, hasEdge_eq_true]

private theorem verify_decoded_iff {x w : Bits} {n K : ℕ} {es esS : List (ℕ × ℕ)}
    {cs : List ℕ} {model : List ModelRow}
    (hx : bitDecode (α := CliqueThreeIntervalInstance) x = some (n, es, K))
    (hw : bitDecode (α := Cert) w = some (esS, cs, model)) :
    verify (x, w) = true ↔
      (0 < K ∧ K ≤ n) ∧
      (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) ∧
      (es.length = esS.length ∧
        esS.Pairwise (fun a b => lexLt a b = true) ∧
        (∀ e ∈ esS, lexLt e (n, n) = true) ∧
        ∀ e ∈ esS, e ∈ es) ∧
      (cs.length = K ∧ cs.Pairwise (· < ·) ∧ (∀ v ∈ cs, v < n) ∧
        ∀ u ∈ cs, ∀ v ∈ cs, u ≠ v → (u, v) ∈ es ∨ (v, u) ∈ es) ∧
      ((∀ r ∈ model, iv3Valid r.2 = true) ∧
        model.Pairwise (fun r1 r2 => r1.1 < r2.1) ∧
        (∀ r ∈ model, r.1 < n) ∧
        (∀ e ∈ es, (∃ r ∈ model, r.1 = e.1) ∧ ∃ r ∈ model, r.1 = e.2)) ∧
      (∀ r1 ∈ model, ∀ r2 ∈ model, r1.1 ≠ r2.1 →
        (adjEdge es r1.1 r2.1 = iv3Meet r1.2 r2.2)) := by
  have h1 : firstFrame (delimit x ++ w) = x := firstFrame_delimit x w
  have h2 : afterFrame (delimit x ++ w) = w := afterFrame_delimit x w
  obtain ⟨hnB, hesK⟩ := decode_pair_fields hx
  obtain ⟨hesB, hkB⟩ := decode_pair_fields hesK
  obtain ⟨hesSB, hcsMod⟩ := decode_pair_fields hw
  obtain ⟨hcsB, hmodB⟩ := decode_pair_fields hcsMod
  have hdec : decOkB (delimit x ++ w) = true := by simp [decOkB, h1, h2, hx, hw]
  have hk_iff : kOkB (delimit x ++ w) = true ↔ 0 < K ∧ K ≤ n := by
    simp only [kOkB, h1, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      natLeB, natLtB, decide_eq_false_iff_not, Nat.not_lt, decode_nat_eq hkB, decode_nat_eq hnB]
    have h0 : (afterFrame (afterFrame x) ≠ []) ↔ 0 < K := by
      rw [← not_iff_not, not_not, Nat.not_lt, Nat.le_zero, ← decode_nat_eq hkB,
        decodeNat_eq_zero_iff]
    rw [h0]
  have hsimp_iff : edgesSimpleB (delimit x ++ w) = true ↔
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
    dsimp only [edgesSimpleB]
    rw [h1, allF_decode hesB (Q := fun e =>
      decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) && !hasEdge es e.2 e.1)]
    · simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, Bool.eq_false_iff, ne_eq, hasEdge_eq_true]
      exact ⟨fun h e he => let ⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩ := h e he; ⟨h1', h2', h3', h4'⟩,
        fun h e he => let ⟨h1', h2', h3', h4'⟩ := h e he; ⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩⟩
    · intro eB e he
      obtain ⟨he1, he2⟩ := decode_pair_fields he
      simp [natLtB, natEqB, firstFrame_delimit, afterFrame_delimit, decode_nat_eq hnB,
        decode_nat_eq he1, decode_nat_eq he2, hasEdgeB_eq hesB he2 he1]
  have hnodup_iff : edgesNodupB (delimit x ++ w) = true ↔
      es.length = esS.length ∧
      esS.Pairwise (fun a b => lexLt a b = true) ∧
      (∀ e ∈ esS, lexLt e (n, n) = true) ∧
      ∀ e ∈ esS, e ∈ es := by
    unfold edgesNodupB
    rw [h1, h2]
    have hlen : all2 (fun _ _ _ => true) [] (firstFrame (afterFrame x)) (firstFrame w) =
        decide (es.length = esS.length) := by
      rw [all2_decode hesB hesSB (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)]
      simp
    have hsub : allF (fun esB' e => anyF (fun e' f => pairEqB e' f) e esB')
        (firstFrame (afterFrame x)) (firstFrame w) =
        esS.all (fun e => es.any (fun f => decide (e.1 = f.1) && decide (e.2 = f.2))) := by
      rw [allF_decode hesSB]
      intro eB e he
      obtain ⟨he1, he2⟩ := decode_pair_fields he
      rw [anyF_decode hesB]
      intro fB f hf
      obtain ⟨hf1, hf2⟩ := decode_pair_fields hf
      simp [pairEqB, natEqB, decode_nat_eq he1, decode_nat_eq he2,
        decode_nat_eq hf1, decode_nat_eq hf2]
    have hlexTrans : ∀ {a b c : ℕ × ℕ}, lexLt a b = true → lexLt b c = true →
        lexLt a c = true := by
      intro a b c hab hbc
      simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
      omega
    have hinc : ((firstFrame w).isEmpty ||
        all2 (fun _ p q => lexLtB p q) [] (firstFrame w)
          (afterFrame (firstFrame w) ++
            delimit (delimit (firstFrame x) ++ firstFrame x))) = true ↔
        esS.Pairwise (fun a b => lexLt a b = true) ∧ ∀ e ∈ esS, lexLt e (n, n) = true := by
      cases esS with
      | nil =>
        rw [decode_list_nil_iff hesSB]
        simp
      | cons e0 esS' =>
        rw [decode_list_nil_iff hesSB]
        simp only [List.cons_ne_nil, decide_false, Bool.false_or]
        have hsent : bitDecode (α := List (ℕ × ℕ))
            (afterFrame (firstFrame w) ++ delimit (delimit (firstFrame x) ++ firstFrame x)) =
            some (esS' ++ [(n, n)]) :=
          decode_afterFrame_append_sentinel hesSB (decode_pair_pack hnB hnB)
        rw [all2_decode hesSB hsent (Q := lexLt)]
        · have hlen_eq : (e0 :: esS').length = (esS' ++ [(n, n)]).length := by simp
          rw [hlen_eq, decide_eq_true rfl, Bool.true_and]
          have hpw := pairwise_and_bound_of_zip_sentinel
            (R := fun a b => lexLt a b = true) hlexTrans (a := e0) (as := esS') (z := (n, n))
          simpa using hpw
        · intro pB qB p q hp hq
          obtain ⟨hp1, hp2⟩ := decode_pair_fields hp
          obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
          simp [lexLtB, lexLt, natLtB, natEqB, decode_nat_eq hp1, decode_nat_eq hp2,
            decode_nat_eq hq1, decode_nat_eq hq2]
    simp only [hlen, hsub, Bool.and_eq_true, decide_eq_true_eq, hinc, List.all_eq_true,
      List.any_eq_true]
    constructor
    · rintro ⟨⟨h1', h2', h3'⟩, h4'⟩
      refine ⟨h1', h2', h3', fun e he => ?_⟩
      obtain ⟨f, hf, hfe⟩ := h4' e he
      have : e = f := Prod.ext hfe.1 hfe.2
      exact this ▸ hf
    · rintro ⟨h1', h2', h3', h4'⟩
      exact ⟨⟨h1', h2', h3'⟩, fun e he => ⟨e, h4' e he, rfl, rfl⟩⟩
  have hclq_iff : (0 < K) → (cliqueOkB (delimit x ++ w) = true ↔
      cs.length = K ∧ cs.Pairwise (· < ·) ∧ (∀ v ∈ cs, v < n) ∧
        ∀ u ∈ cs, ∀ v ∈ cs, u ≠ v → (u, v) ∈ es ∨ (v, u) ∈ es) := by
    intro hKpos
    dsimp only [cliqueOkB]
    rw [h1, h2, frameCountEq_decode hcsB, decode_nat_eq hkB]
    have hclqPairs :
        allF (fun ce u =>
          allF (fun ceu v =>
            natEqB (afterFrame ceu) v ||
              adjEdgeB (firstFrame ceu) (afterFrame ceu) v)
            (delimit (firstFrame ce) ++ u) (afterFrame ce))
          (delimit (firstFrame (afterFrame x)) ++ firstFrame (afterFrame w))
          (firstFrame (afterFrame w)) =
        cs.all (fun u => cs.all (fun v => decide (u = v) || adjEdge es u v)) := by
      rw [allF_decode hcsB]
      intro uB u hu
      rw [firstFrame_delimit, afterFrame_delimit, allF_decode hcsB]
      intro vB v hv
      simp [natEqB, firstFrame_delimit, afterFrame_delimit, decode_nat_eq hu, decode_nat_eq hv,
        adjEdgeB_eq hesB hu hv]
    rw [hclqPairs]
    cases cs with
    | nil =>
      simp only [List.length_nil]
      constructor
      · intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        omega
      · intro h; omega
    | cons c0 cs' =>
      have hne : (!(firstFrame (afterFrame w)).isEmpty) = true := by
        rw [decode_list_nil_iff hcsB]
        simp
      have hsent : bitDecode (α := List ℕ)
          (afterFrame (firstFrame (afterFrame w)) ++ delimit (firstFrame x)) =
          some (cs' ++ [n]) :=
        decode_afterFrame_append_sentinel hcsB hnB
      have hinc : all2 (fun _ a b => natLtB a b) [] (firstFrame (afterFrame w))
          (afterFrame (firstFrame (afterFrame w)) ++ delimit (firstFrame x)) = true ↔
          (c0 :: cs').Pairwise (· < ·) ∧ ∀ v ∈ c0 :: cs', v < n := by
        rw [all2_decode hcsB hsent (Q := fun a b => decide (a < b))]
        · have hlen_eq : (c0 :: cs').length = (cs' ++ [n]).length := by simp
          rw [hlen_eq, decide_eq_true rfl, Bool.true_and]
          exact pairwise_and_bound_of_zip_sentinel (R := (· < ·)) Nat.lt_trans
        · intro aB bB a b ha hb
          simp [natLtB, decode_nat_eq ha, decode_nat_eq hb]
      simp only [Bool.and_eq_true, decide_eq_true_eq, hinc,
        List.all_eq_true, Bool.or_eq_true, adjEdge_eq_true]
      constructor
      · rintro ⟨⟨⟨hl, -⟩, hpw, hlt⟩, hadj⟩
        refine ⟨hl, hpw, hlt, fun u hu v hv hne' => ?_⟩
        rcases hadj u hu v hv with heq | hmem
        · exact (hne' heq).elim
        · exact hmem
      · rintro ⟨hl, hpw, hlt, hadj⟩
        refine ⟨⟨⟨hl, hne⟩, hpw, hlt⟩, fun u hu v hv => ?_⟩
        by_cases heq : u = v
        · exact Or.inl heq
        · exact Or.inr (hadj u hu v hv heq)
  have hmod_iff : modelOkB (delimit x ++ w) = true ↔
      (∀ r ∈ model, iv3Valid r.2 = true) ∧
      model.Pairwise (fun r1 r2 => r1.1 < r2.1) ∧
      (∀ r ∈ model, r.1 < n) ∧
      (∀ e ∈ es, (∃ r ∈ model, r.1 = e.1) ∧ ∃ r ∈ model, r.1 = e.2) := by
    dsimp only [modelOkB]
    rw [h1, h2]
    have hval : allF (fun _ row => iv3ValidB (afterFrame row)) []
        (afterFrame (afterFrame w)) = model.all (fun r => iv3Valid r.2) := by
      rw [allF_decode hmodB]
      intro rB r hr
      exact iv3ValidB_eq (decode_pair_fields hr).2
    have hcov : allF (fun modB' e =>
          anyF (fun u row => natEqB u (firstFrame row)) (firstFrame e) modB' &&
          anyF (fun v row => natEqB v (firstFrame row)) (afterFrame e) modB')
        (afterFrame (afterFrame w)) (firstFrame (afterFrame x)) =
        es.all (fun e => model.any (fun r => decide (e.1 = r.1)) &&
          model.any (fun r => decide (e.2 = r.1))) := by
      rw [allF_decode hesB]
      intro eB e he
      obtain ⟨he1, he2⟩ := decode_pair_fields he
      rw [anyF_decode hmodB (Q := fun r => decide (e.1 = r.1)),
        anyF_decode hmodB (Q := fun r => decide (e.2 = r.1))]
      · intro rB r hr
        simp [natEqB, decode_nat_eq he2, decode_nat_eq (decode_pair_fields hr).1]
      · intro rB r hr
        simp [natEqB, decode_nat_eq he1, decode_nat_eq (decode_pair_fields hr).1]
    have hinc : ((afterFrame (afterFrame w)).isEmpty ||
        all2 (fun _ r1 r2 => natLtB (firstFrame r1) (firstFrame r2)) []
          (afterFrame (afterFrame w))
          (afterFrame (afterFrame (afterFrame w)) ++
            delimit (delimit (firstFrame x) ++ bitEncode zeroIv3))) = true ↔
        model.Pairwise (fun r1 r2 => r1.1 < r2.1) ∧ ∀ r ∈ model, r.1 < n := by
      cases model with
      | nil =>
        rw [decode_list_nil_iff hmodB]
        simp
      | cons r0 mod' =>
        rw [decode_list_nil_iff hmodB]
        simp only [List.cons_ne_nil, decide_false, Bool.false_or]
        have hsent : bitDecode (α := List ModelRow)
            (afterFrame (afterFrame (afterFrame w)) ++
              delimit (delimit (firstFrame x) ++ bitEncode zeroIv3)) =
            some (mod' ++ [(n, zeroIv3)]) :=
          decode_afterFrame_append_sentinel hmodB
            (decode_pair_pack hnB (bitDecode_bitEncode zeroIv3))
        rw [all2_decode hmodB hsent (Q := fun r1 r2 => decide (r1.1 < r2.1))]
        · have hlen_eq : (r0 :: mod').length = (mod' ++ [(n, zeroIv3)]).length := by simp
          rw [hlen_eq, decide_eq_true rfl, Bool.true_and]
          exact pairwise_and_bound_of_zip_sentinel (R := fun r1 r2 : ModelRow => r1.1 < r2.1)
            (fun h1' h2' => Nat.lt_trans h1' h2')
        · intro r1B r2B r1 r2 hr1 hr2
          simp [natLtB, decode_nat_eq (decode_pair_fields hr1).1,
            decode_nat_eq (decode_pair_fields hr2).1]
    rw [hval, hcov]
    simp only [Bool.and_eq_true, hinc, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1', h2', h3'⟩, h4'⟩
      refine ⟨h1', h2', h3', fun e he => ?_⟩
      obtain ⟨⟨r1, hr1, he1⟩, ⟨r2, hr2, he2⟩⟩ := h4' e he
      exact ⟨⟨r1, hr1, he1.symm⟩, ⟨r2, hr2, he2.symm⟩⟩
    · rintro ⟨h1', h2', h3', h4'⟩
      refine ⟨⟨h1', h2', h3'⟩, fun e he => ?_⟩
      obtain ⟨⟨r1, hr1, he1⟩, ⟨r2, hr2, he2⟩⟩ := h4' e he
      exact ⟨⟨r1, hr1, he1.symm⟩, ⟨r2, hr2, he2.symm⟩⟩
  have hmg_iff : modelGraphOkB (delimit x ++ w) = true ↔
      ∀ r1 ∈ model, ∀ r2 ∈ model, r1.1 ≠ r2.1 → adjEdge es r1.1 r2.1 = iv3Meet r1.2 r2.2 := by
    unfold modelGraphOkB
    rw [h1, h2, allF_decode hmodB (Q := fun r1 => model.all fun r2 =>
      decide (r1.1 = r2.1) || (adjEdge es r1.1 r2.1 == iv3Meet r1.2 r2.2))]
    · simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · intro h r1 hr1 r2 hr2 hne
        exact (h r1 hr1 r2 hr2).resolve_left hne
      · intro h r1 hr1 r2 hr2
        by_cases heq : r1.1 = r2.1
        · exact Or.inl heq
        · exact Or.inr (h r1 hr1 r2 hr2 heq)
    · intro r1B r1 hr1
      obtain ⟨hr1v, hr1t⟩ := decode_pair_fields hr1
      rw [firstFrame_delimit, afterFrame_delimit, allF_decode hmodB]
      intro r2B r2 hr2
      obtain ⟨hr2v, hr2t⟩ := decode_pair_fields hr2
      simp [natEqB, firstFrame_delimit, afterFrame_delimit, decode_nat_eq hr1v, decode_nat_eq hr2v,
        adjEdgeB_eq hesB hr1v hr2v, iv3MeetB_eq hr1t hr2t]
  unfold verify verifyRaw
  simp only [hdec, Bool.true_and, Bool.and_eq_true, hk_iff, hsimp_iff, hnodup_iff,
    hmod_iff, hmg_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hk, hs⟩, hn⟩, hc⟩, hm⟩, hmg⟩
    exact ⟨hk, hs, hn, (hclq_iff hk.1).mp hc, hm, hmg⟩
  · rintro ⟨hk, hs, hn, hc, hm, hmg⟩
    exact ⟨⟨⟨⟨⟨hk, hs⟩, hn⟩, (hclq_iff hk.1).mpr hc⟩, hm⟩, hmg⟩

/-! ### Interval-intersection and soundness lemmas -/

private theorem iv3_union_nonempty_iff {l₁ r₁ l₂ r₂ : Fin 3 → ℝ}
    (h₁ : ∀ j, l₁ j ≤ r₁ j) (h₂ : ∀ j, l₂ j ≤ r₂ j) :
    ((⋃ j, Set.Icc (l₁ j) (r₁ j)) ∩ (⋃ j, Set.Icc (l₂ j) (r₂ j))).Nonempty ↔
      ∃ i j : Fin 3, l₁ i ≤ r₂ j ∧ l₂ j ≤ r₁ i := by
  constructor
  · rintro ⟨x, hx1, hx2⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx1
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx2
    have hne : (Set.Icc (l₁ i) (r₁ i) ∩ Set.Icc (l₂ j) (r₂ j)).Nonempty := ⟨x, hi, hj⟩
    rw [Set.Icc_inter_Icc, Set.nonempty_Icc, max_le_iff, le_min_iff, le_min_iff] at hne
    exact ⟨i, j, hne.1.2, hne.2.1⟩
  · rintro ⟨i, j, h1', h2'⟩
    have hne : (Set.Icc (l₁ i) (r₁ i) ∩ Set.Icc (l₂ j) (r₂ j)).Nonempty := by
      rw [Set.Icc_inter_Icc, Set.nonempty_Icc, max_le_iff, le_min_iff, le_min_iff]
      exact ⟨⟨h₁ i, h1'⟩, ⟨h2', h₂ j⟩⟩
    obtain ⟨x, hx1, hx2⟩ := hne
    exact ⟨x, Set.mem_iUnion.mpr ⟨i, hx1⟩, Set.mem_iUnion.mpr ⟨j, hx2⟩⟩

private def getIv (t : ThreeIntervals) : Fin 3 → Interval
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2

private theorem iv3Valid_iff {t : ThreeIntervals} :
    iv3Valid t = true ↔ ∀ j : Fin 3, (getIv t j).1 ≤ (getIv t j).2 := by
  simp only [iv3Valid, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2⟩

private theorem iv3Meet_iff {a b : ThreeIntervals} :
    iv3Meet a b = true ↔
      ∃ i j : Fin 3, (getIv a i).1 ≤ (getIv b j).2 ∧ (getIv b j).1 ≤ (getIv a i).2 := by
  simp only [iv3Meet, ivMeet, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · exact ⟨0, 0, h⟩
    · exact ⟨0, 1, h⟩
    · exact ⟨0, 2, h⟩
    · exact ⟨1, 0, h⟩
    · exact ⟨1, 1, h⟩
    · exact ⟨1, 2, h⟩
    · exact ⟨2, 0, h⟩
    · exact ⟨2, 1, h⟩
    · exact ⟨2, 2, h⟩
  · rintro ⟨i, j, h⟩
    fin_cases i <;> fin_cases j <;> simp [getIv] at h <;> simp [h]

-- Soundness: an accepting certificate implies well-formedness (simple edge list, bounds, and a
-- 3-interval representation extending the certified model with fresh isolated points) and a
-- K-clique.
private theorem sound {x w : Bits} (h : verify (x, w) = true) :
    cliqueThreeIntervalDec x = true := by
  classical
  have hdec : decOkB (delimit x ++ w) = true := by
    have h' := h
    simp only [verify, verifyRaw, Bool.and_eq_true] at h'
    exact h'.1.1.1.1.1.1
  simp only [decOkB, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Option.isSome_iff_exists] at hdec
  obtain ⟨⟨⟨n, es, K⟩, hx⟩, ⟨⟨esS, cs, model⟩, hw⟩⟩ := hdec
  obtain ⟨⟨hKpos, hKle⟩, hsimp, ⟨hlenS, hpwS, -, hsubS⟩,
    ⟨hclen, hcpw, hclt, hcadj⟩, ⟨hval, -, hmlt, hmcov⟩, hmg⟩ :=
    (verify_decoded_iff hx hw).mp h
  rw [cliqueThreeIntervalDec, hx, decide_eq_true_eq]
  -- Deduce `es.Nodup` from the strictly lex-increasing copy `esS` of the same length.
  have hnodupS : esS.Nodup :=
    hpwS.imp fun {a b} hab heq => by
      subst heq
      simp [lexLt] at hab
  have hnodup_es : es.Nodup := by
    have hsub : esS.toFinset ⊆ es.toFinset := fun e he =>
      List.mem_toFinset.mpr (hsubS e (List.mem_toFinset.mp he))
    have h1 : esS.toFinset.card = esS.length := List.toFinset_card_of_nodup hnodupS
    have h2 : esS.toFinset.card ≤ es.toFinset.card := Finset.card_le_card hsub
    have h3 : es.toFinset.card ≤ es.length := List.toFinset_card_le es
    have hcard : es.dedup.length = es.length := by
      have h4 : es.toFinset.card = es.dedup.length := by
        rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup es)]
      omega
    have heq : es.dedup = es := (List.dedup_sublist es).eq_of_length hcard
    rw [← heq]
    exact List.nodup_dedup es
  -- Build a real 3-interval representation on `Fin n`: rows in `model` use their certified
  -- intervals cast to `ℝ`, while isolated vertices get fresh singleton points above `maxR`.
  let maxR : ℕ :=
    (model.map fun r => max r.2.1.2 (max r.2.2.1.2 r.2.2.2.2)).foldl max 0
  have hmaxR : ∀ r ∈ model, ∀ j : Fin 3, (getIv r.2 j).2 ≤ maxR := by
    have hfold : ∀ (l : List ℕ) (acc : ℕ),
        acc ≤ l.foldl max acc ∧ ∀ m ∈ l, m ≤ l.foldl max acc := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ h => by cases h⟩
      | cons a l ih =>
        intro acc
        obtain ⟨hacc, hmem⟩ := ih (max acc a)
        refine ⟨(le_max_left _ _).trans hacc, fun m hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact (le_max_right _ _).trans hacc
        · exact hmem m hm'
    intro r hr j
    have hm := (hfold (model.map fun row => max row.2.1.2 (max row.2.2.1.2 row.2.2.2.2)) 0).2
      (max r.2.1.2 (max r.2.2.1.2 r.2.2.2.2)) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    fin_cases j <;> simp only [getIv] <;> omega
  let l : Fin n → Fin 3 → ℝ := fun v j =>
    match model.find? fun r => decide (r.1 = v.val) with
    | some r => ((getIv r.2 j).1 : ℝ)
    | none => ((maxR + 1 + v.val : ℕ) : ℝ)
  let r : Fin n → Fin 3 → ℝ := fun v j =>
    match model.find? fun r => decide (r.1 = v.val) with
    | some row => ((getIv row.2 j).2 : ℝ)
    | none => ((maxR + 1 + v.val : ℕ) : ℝ)
  have hfind_mem : ∀ (v : Fin n) (row : ModelRow),
      model.find? (fun y => decide (y.1 = v.val)) = some row →
      row ∈ model ∧ row.1 = v.val := fun v row hf => by
    have hs := List.find?_some hf
    simp only [decide_eq_true_eq] at hs
    exact ⟨List.mem_of_find?_eq_some hf, hs⟩
  have hfind_none : ∀ (v : Fin n),
      model.find? (fun y => decide (y.1 = v.val)) = none →
      ∀ row ∈ model, row.1 ≠ v.val := fun v hf row hrm heq => by
    have := List.find?_eq_none.mp hf row hrm
    simp [heq] at this
  have hlr : ∀ v j, l v j ≤ r v j := by
    intro v j
    dsimp only [l, r]
    cases hf : model.find? fun row => decide (row.1 = v.val) with
    | none => exact le_rfl
    | some row =>
      exact Nat.cast_le.mpr (iv3Valid_iff.mp (hval row (hfind_mem v row hf).1) j)
  have hmodel3 : IsMultipleIntervalGraph 3 (Graph (n, es, K)) := by
    refine ⟨l, r, hlr, fun u v huv => ?_⟩
    rw [iv3_union_nonempty_iff (hlr u) (hlr v)]
    change (u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es)) ↔ _
    rw [and_iff_right huv]
    cases hfu : model.find? fun row => decide (row.1 = u.val) with
    | some ru =>
      obtain ⟨hru_m, hru_v⟩ := hfind_mem u ru hfu
      cases hfv : model.find? fun row => decide (row.1 = v.val) with
      | some rv =>
        obtain ⟨hrv_m, hrv_v⟩ := hfind_mem v rv hfv
        have hne_uv : ru.1 ≠ rv.1 := by rw [hru_v, hrv_v]; exact Fin.val_ne_of_ne huv
        have heq := hmg ru hru_m rv hrv_m hne_uv
        rw [hru_v, hrv_v] at heq
        rw [← adjEdge_eq_true, heq, iv3Meet_iff]
        simp only [l, r, hfu, hfv, Nat.cast_le]
      | none =>
        have hno : ∀ row ∈ model, row.1 ≠ v.val := hfind_none v hfv
        have hna : ¬(((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) := by
          rintro (hmem | hmem)
          · obtain ⟨row, hrm, hr1⟩ := (hmcov _ hmem).2
            exact hno row hrm hr1
          · obtain ⟨row, hrm, hr1⟩ := (hmcov _ hmem).1
            exact hno row hrm hr1
        have hni : ¬∃ i j : Fin 3, l u i ≤ r v j ∧ l v j ≤ r u i := by
          rintro ⟨i, j, -, h2⟩
          simp only [l, r, hfu, hfv, Nat.cast_le] at h2
          have := hmaxR ru hru_m i
          omega
        simp [hna, hni]
    | none =>
      have hno : ∀ row ∈ model, row.1 ≠ u.val := hfind_none u hfu
      have hna : ¬(((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) := by
        rintro (hmem | hmem)
        · obtain ⟨row, hrm, hr1⟩ := (hmcov _ hmem).1
          exact hno row hrm hr1
        · obtain ⟨row, hrm, hr1⟩ := (hmcov _ hmem).2
          exact hno row hrm hr1
      have hni : ¬∃ i j : Fin 3, l u i ≤ r v j ∧ l v j ≤ r u i := by
        rintro ⟨i, j, h1', h2'⟩
        cases hfv : model.find? fun row => decide (row.1 = v.val) with
        | some rv =>
          obtain ⟨hrv_m, _⟩ := hfind_mem v rv hfv
          simp only [l, r, hfu, hfv, Nat.cast_le] at h1'
          have := hmaxR rv hrv_m j
          omega
        | none =>
          simp only [l, r, hfu, hfv, Nat.cast_le] at h1' h2'
          have := Fin.val_ne_of_ne huv
          omega
      simp [hna, hni]
  -- Build the K-clique Finset from `cs`.
  have hfeas : CliqueThreeIntervalFeasible (n, es, K) := by
    let csFin : List (Fin n) := cs.attach.map fun ⟨v, hv⟩ => ⟨v, hclt v hv⟩
    have hnodup_cs : cs.Nodup := hcpw.imp fun hab => Nat.ne_of_lt hab
    have hnodup_fin : csFin.Nodup := by
      have hinj : Function.Injective (fun p : {v // v ∈ cs} => (⟨p.1, hclt p.1 p.2⟩ : Fin n)) := by
        intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
        exact Subtype.ext (congrArg Fin.val hEq)
      exact (List.nodup_attach.mpr hnodup_cs).map hinj
    refine ⟨csFin.toFinset, ?_, ?_⟩
    · rw [List.toFinset_card_of_nodup hnodup_fin, List.length_map, List.length_attach, hclen]
    · intro u hu v hv huv
      simp only [Finset.mem_coe, List.mem_toFinset, csFin, List.mem_map, List.mem_attach,
        true_and, Subtype.exists] at hu hv
      obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := hv
      exact ⟨huv, hcadj a ha b hb (Fin.val_ne_of_ne huv)⟩
  exact ⟨⟨⟨hnodup_es, hsimp⟩, hKpos, hKle, hmodel3⟩, hfeas⟩

/-! ### Completeness and polynomial certificate bound -/

private theorem nat_size_le_of_decode {s : Bits} {n : ℕ} (h : bitDecode (α := ℕ) s = some n) :
    n.size ≤ s.length + 1 := by
  have heq : decodeNat s = n := decode_nat_eq h
  have h1 := Cslib.Complexity.FramedCNF.length_normalizeNat_le s
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, heq,
    BinaryNatEncoding.length_encodeNat] at h1
  exact h1

private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α]
    (l : List α) (M : ℕ) (h : ∀ a ∈ l, (bitEncode a).length ≤ M) :
    (bitEncode l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, List.length_append, length_delimit,
      List.length_cons, Nat.add_mul]
    omega

-- Completeness: every yes-instance has a valid certificate whose bitstring encoding has quadratic
-- length in the raw instance length.
private theorem complete {x : Bits} (h : cliqueThreeIntervalDec x = true) :
    ∃ w : Bits, w.length ≤ 1000 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  classical
  dsimp only [cliqueThreeIntervalDec] at h
  cases hx : bitDecode (α := CliqueThreeIntervalInstance) x with
  | none => simp [hx] at h
  | some inst =>
    rcases inst with ⟨n, es, K⟩
    simp only [hx, decide_eq_true_eq] at h
    obtain ⟨hwf, hfeas⟩ := h
    obtain ⟨⟨hnodup_es, hsimp⟩, hKpos, hKle, hmodel3⟩ := hwf
    obtain ⟨l, r, hlr, hadj⟩ := hmodel3
    obtain ⟨S, hScard, hSclq⟩ := hfeas
    -- Extract length bounds from the raw input `x`.
    let L := x.length
    obtain ⟨pN, rEK, hx_eq, hpN, hrEK⟩ :=
      Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
    have hnsize : n.size ≤ L + 1 := by
      have h1 := nat_size_le_of_decode hpN
      have h2 : pN.length ≤ L := by
        have := congrArg List.length hx_eq
        simp only [List.length_append, length_delimit] at this
        omega
      omega
    have hvsize : ∀ v < n, v.size ≤ L + 1 := fun v hv =>
      (Nat.size_le_size (Nat.le_of_lt hv)).trans hnsize
    have hesLen : es.length ≤ L :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    -- 1. Lexicographically sorted edge list `esS`.
    let lexLe : ℕ × ℕ → ℕ × ℕ → Prop := fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)
    have hlexTrans : IsTrans (ℕ × ℕ) lexLe :=
      ⟨fun _ _ _ h1 h2 => by dsimp only [lexLe] at h1 h2 ⊢; omega⟩
    have hlexAntisymm : Std.Antisymm lexLe :=
      ⟨fun a b h1 h2 => by dsimp only [lexLe] at h1 h2; exact Prod.ext (by omega) (by omega)⟩
    have hlexTotal : Std.Total lexLe :=
      ⟨fun a b => by dsimp only [lexLe]; omega⟩
    let esS : List (ℕ × ℕ) := es.toFinset.sort lexLe
    have hmem_esS : ∀ e, e ∈ esS ↔ e ∈ es := fun e => by
      simp [esS]
    have hlen_esS : es.length = esS.length := by
      rw [Finset.length_sort, List.toFinset_card_of_nodup hnodup_es]
    have hpw_esS : esS.Pairwise (fun a b => lexLt a b = true) := by
      have h1 := Finset.pairwise_sort es.toFinset lexLe
      have h2 := Finset.sort_nodup es.toFinset lexLe
      refine (h1.and h2).imp fun {a b} ⟨hle, hne⟩ => ?_
      simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      dsimp only [lexLe] at hle
      rcases hle with hlt | ⟨heq, hle2⟩
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, lt_of_le_of_ne hle2 fun h2 => hne (Prod.ext heq h2)⟩
    have hbound_esS : ∀ e ∈ esS, lexLt e (n, n) = true := fun e he => by
      have h1 := (hsimp e ((hmem_esS e).mp he)).1
      simp [lexLt, h1]
    -- 2. Strictly increasing clique `cs` of exact size `K`.
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hScard
    let csSet : Finset ℕ := S'.image Fin.val
    let cs : List ℕ := csSet.sort (· ≤ ·)
    have hcs_mem : ∀ v, v ∈ cs ↔ ∃ u ∈ S', u.val = v := fun v => by
      simp [cs, csSet]
    have hcs_len : cs.length = K := by
      rw [Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective, hS'card]
    have hcs_pw : cs.Pairwise (· < ·) :=
      ((Finset.pairwise_sort csSet (· ≤ ·)).and (Finset.sort_nodup csSet (· ≤ ·))).imp
        fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
    have hcs_lt : ∀ v ∈ cs, v < n := fun v hv => by
      obtain ⟨u, _, rfl⟩ := (hcs_mem v).mp hv
      exact u.isLt
    have hcs_adj : ∀ u ∈ cs, ∀ v ∈ cs, u ≠ v → (u, v) ∈ es ∨ (v, u) ∈ es := by
      intro u hu v hv hne
      obtain ⟨u', hu', rfl⟩ := (hcs_mem u).mp hu
      obtain ⟨v', hv', rfl⟩ := (hcs_mem v).mp hv
      have hne' : u' ≠ v' := fun h => hne (congrArg Fin.val h)
      have had := hSclq (hS'sub hu') (hS'sub hv') hne'
      exact had.2
    -- 3. Active vertices (endpoints of `es`) and rank-compressed 3-interval model.
    let activeNat : Finset ℕ := (es.flatMap fun e => [e.1, e.2]).toFinset
    have hactive_mem : ∀ v, v ∈ activeNat ↔ ∃ e ∈ es, e.1 = v ∨ e.2 = v := fun v => by
      simp only [activeNat, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false]
      exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, h.imp Eq.symm Eq.symm⟩,
        fun ⟨e, he, h⟩ => ⟨e, he, h.imp Eq.symm Eq.symm⟩⟩
    have hactive_lt : ∀ v ∈ activeNat, v < n := fun v hv => by
      obtain ⟨e, he, rfl | rfl⟩ := (hactive_mem v).mp hv
      · exact (hsimp e he).1
      · exact (hsimp e he).2.1
    have hactive_card : activeNat.card ≤ 2 * es.length := by
      dsimp only [activeNat]
      have h1 := List.toFinset_card_le (es.flatMap fun e => [e.1, e.2])
      have h2 : (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
        induction es with
        | nil => rfl
        | cons e es' ih => simp [List.flatMap_cons]; omega
      omega
    have hKbound : K ≤ 2 * L + 1 := by
      by_cases hK1 : K ≤ 1
      · omega
      · have hsubA : csSet ⊆ activeNat := by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          have hcard2 : 1 < S'.card := by
            have hc : S'.card = K := hS'card
            omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard2
          obtain ⟨w', hw', hne⟩ : ∃ w' ∈ S', u ≠ w' :=
            if hua : u = a then ⟨b, hb, hua ▸ hab⟩ else ⟨a, ha, hua⟩
          have had := hSclq (hS'sub hu) (hS'sub hw') hne
          rcases had.2 with hmem | hmem
          · exact (hactive_mem u.val).mpr ⟨(u.val, w'.val), hmem, Or.inl rfl⟩
          · exact (hactive_mem u.val).mpr ⟨(w'.val, u.val), hmem, Or.inr rfl⟩
        have h1 : K = csSet.card := by
          rw [Finset.card_image_of_injective _ Fin.val_injective, hS'card]
        have h2 := Finset.card_le_card hsubA
        omega
    let pts : Finset ℝ :=
      activeNat.attach.biUnion fun v =>
        Finset.univ.biUnion fun j : Fin 3 =>
          {l ⟨v.1, hactive_lt v.1 v.2⟩ j, r ⟨v.1, hactive_lt v.1 v.2⟩ j}
    have hpts_card : pts.card ≤ 6 * activeNat.card := by
      calc pts.card
        _ ≤ ∑ v ∈ activeNat.attach,
              (Finset.univ.biUnion fun j : Fin 3 =>
                ({l ⟨v.1, hactive_lt v.1 v.2⟩ j, r ⟨v.1, hactive_lt v.1 v.2⟩ j} : Finset ℝ)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ activeNat.attach, 6 := by
            refine Finset.sum_le_sum fun v _ => ?_
            calc (Finset.univ.biUnion fun j : Fin 3 =>
                    ({l ⟨v.1, hactive_lt v.1 v.2⟩ j,
                      r ⟨v.1, hactive_lt v.1 v.2⟩ j} : Finset ℝ)).card
              _ ≤ ∑ j : Fin 3,
                    ({l ⟨v.1, hactive_lt v.1 v.2⟩ j,
                      r ⟨v.1, hactive_lt v.1 v.2⟩ j} : Finset ℝ).card := Finset.card_biUnion_le
              _ ≤ ∑ _j : Fin 3, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
              _ = 6 := by decide
        _ = 6 * activeNat.card := by simp [Nat.mul_comm]
    let rank : ℝ → ℕ := fun y => (pts.filter (· < y)).card
    have hrank_lt : ∀ y ∈ pts, rank y < pts.card := fun y hy =>
      Finset.card_lt_card
        ⟨Finset.filter_subset _ _, fun hsub => (lt_irrefl y) (Finset.mem_filter.mp (hsub hy)).2⟩
    have hrank_le_iff : ∀ {a b : ℝ}, a ∈ pts → b ∈ pts → (a ≤ b ↔ rank a ≤ rank b) := by
      intro a b ha hb
      constructor
      · intro hab
        exact Finset.card_le_card fun z hz => by
          obtain ⟨hzp, hza⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzp, lt_of_lt_of_le hza hab⟩
      · intro hle
        by_contra hnot
        have hba : b < a := lt_of_not_ge hnot
        have hlt : rank b < rank a :=
          Finset.card_lt_card
            ⟨fun z hz => by
              obtain ⟨hzp, hzb⟩ := Finset.mem_filter.mp hz
              exact Finset.mem_filter.mpr ⟨hzp, lt_trans hzb hba⟩,
             fun hsub =>
              (lt_irrefl b) (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hb, hba⟩))).2⟩
        omega
    let mkRow : (v : ℕ) → v ∈ activeNat → ModelRow := fun v hv =>
      let fv : Fin n := ⟨v, hactive_lt v hv⟩
      (v, ((rank (l fv 0), rank (r fv 0)),
           (rank (l fv 1), rank (r fv 1)),
           (rank (l fv 2), rank (r fv 2))))
    let activeList : List ℕ := activeNat.sort (· ≤ ·)
    have hactL_mem : ∀ v, v ∈ activeList ↔ v ∈ activeNat := fun v => Finset.mem_sort (· ≤ ·)
    have hactL_pw : activeList.Pairwise (· < ·) :=
      ((Finset.pairwise_sort activeNat (· ≤ ·)).and (Finset.sort_nodup activeNat (· ≤ ·))).imp
        fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
    let model : List ModelRow :=
      activeList.attach.map fun ⟨v, hv⟩ => mkRow v ((hactL_mem v).mp hv)
    have hmem_pts_l : ∀ (v : ℕ) (hv : v ∈ activeNat) (j : Fin 3),
        l ⟨v, hactive_lt v hv⟩ j ∈ pts := fun v hv j =>
      Finset.mem_biUnion.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩
    have hmem_pts_r : ∀ (v : ℕ) (hv : v ∈ activeNat) (j : Fin 3),
        r ⟨v, hactive_lt v hv⟩ j ∈ pts := fun v hv j =>
      Finset.mem_biUnion.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩
    have hgetIv_mkRow : ∀ (v : ℕ) (hv : v ∈ activeNat) (j : Fin 3),
        getIv (mkRow v hv).2 j =
          (rank (l ⟨v, hactive_lt v hv⟩ j), rank (r ⟨v, hactive_lt v hv⟩ j)) := fun v hv j => by
      fin_cases j <;> rfl
    have hmod_val : ∀ row ∈ model, iv3Valid row.2 = true := by
      intro row hrow
      obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp hrow
      have hva : v ∈ activeNat := (hactL_mem v).mp hv
      rw [iv3Valid_iff]
      intro j
      rw [hgetIv_mkRow v hva j]
      exact (hrank_le_iff (hmem_pts_l v hva j) (hmem_pts_r v hva j)).mp (hlr _ j)
    have hmod_pw : model.Pairwise (fun r1 r2 => r1.1 < r2.1) := by
      rw [List.pairwise_map]
      have h1 : activeList.attach.Pairwise (fun a b => a.1 < b.1) := by
        rw [← List.pairwise_map (f := Subtype.val)]
        simpa [List.attach_map_val] using hactL_pw
      exact h1.imp fun h => h
    have hmod_lt : ∀ row ∈ model, row.1 < n := by
      intro row hrow
      obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp hrow
      exact hactive_lt v ((hactL_mem v).mp hv)
    have hmod_cov : ∀ e ∈ es, (∃ row ∈ model, row.1 = e.1) ∧ ∃ row ∈ model, row.1 = e.2 := by
      intro e he
      have h1 : e.1 ∈ activeList := (hactL_mem e.1).mpr ((hactive_mem e.1).mpr ⟨e, he, Or.inl rfl⟩)
      have h2 : e.2 ∈ activeList := (hactL_mem e.2).mpr ((hactive_mem e.2).mpr ⟨e, he, Or.inr rfl⟩)
      exact ⟨⟨mkRow e.1 ((hactL_mem e.1).mp h1),
          List.mem_map.mpr ⟨⟨e.1, h1⟩, List.mem_attach _ _, rfl⟩, rfl⟩,
        ⟨mkRow e.2 ((hactL_mem e.2).mp h2),
          List.mem_map.mpr ⟨⟨e.2, h2⟩, List.mem_attach _ _, rfl⟩, rfl⟩⟩
    have hmod_graph : ∀ r1 ∈ model, ∀ r2 ∈ model, r1.1 ≠ r2.1 →
        adjEdge es r1.1 r2.1 = iv3Meet r1.2 r2.2 := by
      intro r1 hr1 r2 hr2 hne
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := List.mem_map.mp hr1
      obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp hr2
      have hua : u ∈ activeNat := (hactL_mem u).mp hu
      have hva : v ∈ activeNat := (hactL_mem v).mp hv
      let fu : Fin n := ⟨u, hactive_lt u hua⟩
      let fv : Fin n := ⟨v, hactive_lt v hva⟩
      have hne' : fu ≠ fv := fun h => hne (congrArg Fin.val h)
      rw [Bool.eq_iff_iff, adjEdge_eq_true, iv3Meet_iff]
      have hadj' := hadj fu fv hne'
      change (fu ≠ fv ∧ ((((fu : ℕ), (fv : ℕ)) ∈ es) ∨ (((fv : ℕ), (fu : ℕ)) ∈ es))) ↔ _ at hadj'
      rw [and_iff_right hne', iv3_union_nonempty_iff (hlr fu) (hlr fv)] at hadj'
      rw [hadj']
      constructor <;> rintro ⟨i, j, h1', h2'⟩
      · refine ⟨i, j, ?_, ?_⟩
        · rw [hgetIv_mkRow u hua i, hgetIv_mkRow v hva j]
          exact (hrank_le_iff (hmem_pts_l u hua i) (hmem_pts_r v hva j)).mp h1'
        · rw [hgetIv_mkRow u hua i, hgetIv_mkRow v hva j]
          exact (hrank_le_iff (hmem_pts_l v hva j) (hmem_pts_r u hua i)).mp h2'
      · refine ⟨i, j, ?_, ?_⟩
        · rw [hgetIv_mkRow u hua i, hgetIv_mkRow v hva j] at h1'
          exact (hrank_le_iff (hmem_pts_l u hua i) (hmem_pts_r v hva j)).mpr h1'
        · rw [hgetIv_mkRow u hua i, hgetIv_mkRow v hva j] at h2'
          exact (hrank_le_iff (hmem_pts_l v hva j) (hmem_pts_r u hua i)).mpr h2'
    -- 4. Package the certificate and prove its quadratic bit-length bound.
    let cert : Cert := (esS, cs, model)
    refine ⟨bitEncode cert, ?_, ?_⟩
    · have hlen_esS_bits : (bitEncode esS).length ≤ L * (6 * L + 9) := by
        have h1 := length_bitEncode_list_le esS (3 * L + 4) fun e he => by
          have hs := hsimp e ((hmem_esS e).mp he)
          have h1' := hvsize e.1 hs.1
          have h2' := hvsize e.2 hs.2.1
          rw [BinaryNatEncoding.bitEncode_pair_nat_length]
          omega
        have h2 : esS.length ≤ L := by omega
        calc (bitEncode esS).length
          _ ≤ esS.length * (2 * (3 * L + 4) + 1) := h1
          _ = esS.length * (6 * L + 9) := by ring
          _ ≤ L * (6 * L + 9) := Nat.mul_le_mul_right _ h2
      have hlen_cs_bits : (bitEncode cs).length ≤ (2 * L + 1) * (2 * L + 3) := by
        have h1 := length_bitEncode_list_le cs (L + 1) fun v hv => by
          rw [BinaryNatEncoding.length_bitEncode]
          exact hvsize v (hcs_lt v hv)
        have h2 : cs.length ≤ 2 * L + 1 := by omega
        calc (bitEncode cs).length
          _ ≤ cs.length * (2 * (L + 1) + 1) := h1
          _ = cs.length * (2 * L + 3) := by ring
          _ ≤ (2 * L + 1) * (2 * L + 3) := Nat.mul_le_mul_right _ h2
      have hlen_mod_bits : (bitEncode model).length ≤ (2 * L) * (364 * L + 21) := by
        have h1 := length_bitEncode_list_le model (182 * L + 10) fun row hrow => by
          obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp hrow
          have hva : v ∈ activeNat := (hactL_mem v).mp hv
          have hvsz : v.size ≤ L + 1 := hvsize v (hactive_lt v hva)
          have hcsz : ∀ j : Fin 3,
              (getIv (mkRow v hva).2 j).1.size ≤ 12 * L ∧
              (getIv (mkRow v hva).2 j).2.size ≤ 12 * L := fun j => by
            rw [hgetIv_mkRow v hva j]
            dsimp only
            have h1' := hrank_lt _ (hmem_pts_l v hva j)
            have h2' := hrank_lt _ (hmem_pts_r v hva j)
            have h3' : (rank (l ⟨v, hactive_lt v hva⟩ j)).size ≤
                rank (l ⟨v, hactive_lt v hva⟩ j) := Nat.size_le.mpr Nat.lt_two_pow_self
            have h4' : (rank (r ⟨v, hactive_lt v hva⟩ j)).size ≤
                rank (r ⟨v, hactive_lt v hva⟩ j) := Nat.size_le.mpr Nat.lt_two_pow_self
            omega
          have hi0 := hcsz 0
          have hi1 := hcsz 1
          have hi2 := hcsz 2
          simp only [getIv] at hi0 hi1 hi2
          have hpair : ∀ (p : ℕ × ℕ), p.1.size ≤ 12 * L → p.2.size ≤ 12 * L →
              (bitEncode p).length ≤ 36 * L + 1 := fun p ha hb => by
            rw [BinaryNatEncoding.bitEncode_pair_nat_length]; omega
          have hp0 := hpair (mkRow v hva).2.1 hi0.1 hi0.2
          have hp1 := hpair (mkRow v hva).2.2.1 hi1.1 hi1.2
          have hp2 := hpair (mkRow v hva).2.2.2 hi2.1 hi2.2
          change (delimit (bitEncode v) ++
            (delimit (bitEncode (mkRow v hva).2.1) ++
              (delimit (bitEncode (mkRow v hva).2.2.1) ++
                bitEncode (mkRow v hva).2.2.2))).length ≤ _
          simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
          omega
        have hml : model.length ≤ 2 * L := by
          simp only [model, List.length_map, List.length_attach, activeList, Finset.length_sort]
          omega
        calc (bitEncode model).length
          _ ≤ model.length * (2 * (182 * L + 10) + 1) := h1
          _ = model.length * (364 * L + 21) := by ring
          _ ≤ (2 * L) * (364 * L + 21) := Nat.mul_le_mul_right _ hml
      have htot : (bitEncode cert).length =
          2 * (bitEncode esS).length + 2 * (bitEncode cs).length +
            (bitEncode model).length + 2 := by
        change (delimit (bitEncode esS) ++
          (delimit (bitEncode cs) ++ bitEncode model)).length = _
        simp only [List.length_append, length_delimit]
        omega
      rw [htot]
      nlinarith only [hlen_esS_bits, hlen_cs_bits, hlen_mod_bits]
    · exact (verify_decoded_iff hx (bitDecode_bitEncode cert)).mpr
        ⟨⟨hKpos, hKle⟩, hsimp, ⟨hlen_esS, hpw_esS, hbound_esS, fun e he => (hmem_esS e).mp he⟩,
          ⟨hcs_len, hcs_pw, hcs_lt, hcs_adj⟩,
          ⟨hmod_val, hmod_pw, hmod_lt, hmod_cov⟩, hmod_graph⟩

/-- **CLIQUE on 3-interval graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cliqueThreeInterval_mem_NP :
    cliqueThreeIntervalDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 1000 * (Polynomial.X + Polynomial.C 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X]
  exact ⟨fun h => complete h, fun ⟨_, _, hv⟩ => sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueThreeInterval
