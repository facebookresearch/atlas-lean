/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeComparabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# STEINER TREE IN GRAPHS (unit weights) on comparability graphs belongs to NP

This module proves `steinerTreeComparability_mem_NP`, establishing that
`steinerTreeComparabilityDec` belongs to `Cslib.Complexity.NP`. The verifier and proof are derived
here.

## References

- [Garey and Johnson, *Computers and Intractability* (problem ND12)][garey1979computers]
  (not read; unverified): cited for problem `[ND12]` STEINER TREE IN GRAPHS and its equal-weight
  bipartite comment.
- [D. S. Johnson, *The NP-completeness column: an ongoing guide*][johnson1985np]
  (not read; unverified): cited for Table 1 listing unweighted STEINER TREE IN GRAPHS as
  NP-complete for comparability graphs.
- [H. Müller and A. Brandstädt, *The NP-completeness of Steiner tree and dominating set for chordal
  bipartite graphs*][muller1987steiner] (not read; unverified): cited for NP-completeness on
  chordal bipartite graphs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability BinaryNatEncoding
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)
open MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphSandwich (IsComparabilityGraph)
open MetaMathlibExt.Complexity.NPComplete.BanksWinner (nodupRaw nodupRaw_nat polyNodupRaw)
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
  (ascending ascending_iff decode_shift keyLtRaw length_encode_list_le mem_of_pairwise)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

-- Certificate format: under the repository's canonical `MetaMathlibExt.BitstringEncoding`, an
-- instance `(n, es, R, B)` is paired with `((mE, ori), tree)` where `mE = es.length`,
-- `ori : List (ℕ × Bool)` lists `(j, flip)` for `j = 0, ..., es.length - 1` giving one orientation
-- bit per edge of `es` (`false` for `u → v`, `true` for `v → u`), and `tree : List (ℕ × ℕ × ℕ)`
-- lists `(c, p, d)` triples of a rooted BFS spanning tree of at most `B` edges reaching every
-- terminal from `R[0]`. Terminal distinctness `R.Nodup` is checked directly on `R` via
-- `BanksWinner.nodupRaw`.
private abbrev Bits := List Bool
private abbrev WEdge := ℕ × ℕ × ℕ
private abbrev TreeArc := ℕ × ℕ × ℕ
private abbrev Cert := (ℕ × List (ℕ × Bool)) × List TreeArc

/-! ### Decoded helpers -/

private def arcSrc (e : WEdge) (b : Bool) : ℕ := if b then e.2.1 else e.1
private def arcDst (e : WEdge) (b : Bool) : ℕ := if b then e.1 else e.2.1

private def sameUndir (e f : WEdge) : Bool :=
  (decide (e.1 = f.1) && decide (e.2.1 = f.2.1)) ||
    (decide (e.1 = f.2.1) && decide (e.2.1 = f.1))

private def isEdgeOf (es : List WEdge) (u v : ℕ) : Bool :=
  es.any fun e =>
    (decide (e.1 = u) && decide (e.2.1 = v)) ||
      (decide (e.1 = v) && decide (e.2.1 = u))

/-! ### Executable bitstring verifier -/

private def ltB (a b : Bits) : Bool := decide (decodeNat a < decodeNat b)
private def eqB (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)

private def arcSrcB (eB bB : Bits) : Bits :=
  if bB.headD false then firstFrame (afterFrame eB) else firstFrame eB

private def arcDstB (eB bB : Bits) : Bits :=
  if bB.headD false then firstFrame eB else firstFrame (afterFrame eB)

private def sameUndirB (eB fB : Bits) : Bool :=
  let u1 := firstFrame eB
  let v1 := firstFrame (afterFrame eB)
  let u2 := firstFrame fB
  let v2 := firstFrame (afterFrame fB)
  (eqB u1 u2 && eqB v1 v2) || (eqB u1 v2 && eqB v1 u2)

private def isEdgeOfB (esB uB vB : Bits) : Bool :=
  anyF (fun uv e =>
    let u := firstFrame uv
    let v := afterFrame uv
    let eu := firstFrame e
    let ev := firstFrame (afterFrame e)
    (eqB eu u && eqB ev v) || (eqB eu v && eqB ev u))
    (delimit uB ++ vB) esB

private def decodeCheck (s : Bits) : Bool :=
  (bitDecode (α := SteinerTreeInstance) (firstFrame s)).isSome &&
    (bitDecode (α := Cert) (afterFrame s)).isSome

private def boundsAndEdgesCheck (s : Bits) : Bool :=
  let x := firstFrame s
  let nB := firstFrame x
  let esB := firstFrame (afterFrame x)
  let rB := firstFrame (afterFrame (afterFrame x))
  let bB := afterFrame (afterFrame (afterFrame x))
  ltB [] nB && ltB [] bB &&
    allF (fun nB' e =>
      let u := firstFrame e
      let v := firstFrame (afterFrame e)
      let w := afterFrame (afterFrame e)
      ltB u nB' && ltB v nB' && !eqB u v && eqB w [true]) nB esB &&
    allF (fun nB' t => ltB t nB') nB rB

private def oriIndexCheck (s : Bits) : Bool :=
  let esB := firstFrame (afterFrame (firstFrame s))
  let mEO := firstFrame (afterFrame s)
  let mEB := firstFrame mEO
  let oriB := afterFrame mEO
  frameCountEq mEB esB &&
    all2 (fun _ _ _ => true) [] esB oriB &&
    (!frameLt [] esB ||
      all2 keyLtRaw [] oriB (afterFrame oriB ++ delimit (delimit mEB ++ [false])))

private def edgesDistinctCheck (s : Bits) : Bool :=
  let esB := firstFrame (afterFrame (firstFrame s))
  let oriB := afterFrame (firstFrame (afterFrame s))
  allF (fun eo p =>
    allF (fun ep q =>
      !ltB (firstFrame (afterFrame ep)) (firstFrame q) ||
        !sameUndirB (frameAt (firstFrame (afterFrame ep)) (firstFrame ep))
          (frameAt (firstFrame q) (firstFrame ep)))
      (delimit (firstFrame eo) ++ p) (afterFrame eo))
    (delimit esB ++ oriB) oriB

private def transitivityCheck (s : Bits) : Bool :=
  let esB := firstFrame (afterFrame (firstFrame s))
  let oriB := afterFrame (firstFrame (afterFrame s))
  allF (fun eo p =>
    allF (fun eop q =>
      let es' := firstFrame (firstFrame eop)
      let ori' := afterFrame (firstFrame eop)
      let p' := afterFrame eop
      let ep := frameAt (firstFrame p') es'
      let eq' := frameAt (firstFrame q) es'
      let a := arcSrcB ep (afterFrame p')
      let b := arcDstB ep (afterFrame p')
      let c := arcSrcB eq' (afterFrame q)
      let d := arcDstB eq' (afterFrame q)
      !eqB b c ||
        anyF (fun ead r =>
          let es'' := firstFrame ead
          let a' := firstFrame (afterFrame ead)
          let d' := afterFrame (afterFrame ead)
          let er := frameAt (firstFrame r) es''
          eqB (arcSrcB er (afterFrame r)) a' && eqB (arcDstB er (afterFrame r)) d')
          (delimit es' ++ (delimit a ++ d)) ori')
      (delimit eo ++ p) (afterFrame eo))
    (delimit esB ++ oriB) oriB

private def treeCheck (s : Bits) : Bool :=
  let x := firstFrame s
  let esB := firstFrame (afterFrame x)
  let rB := firstFrame (afterFrame (afterFrame x))
  let bB := afterFrame (afterFrame (afterFrame x))
  let treeB := afterFrame (afterFrame s)
  let r0B := frameAt [] rB
  !frameLt [] rB ||
    (!frameLt bB treeB &&
      allF (fun esB' row =>
        ltB [] (afterFrame (afterFrame row)) &&
          isEdgeOfB esB' (firstFrame row) (firstFrame (afterFrame row)))
        esB treeB &&
      allF (fun rt row =>
        let r0 := firstFrame rt
        let tB := afterFrame rt
        let p := firstFrame (afterFrame row)
        let d := afterFrame (afterFrame row)
        eqB p r0 ||
          anyF (fun pd row' =>
            eqB (firstFrame row') (firstFrame pd) &&
              ltB (afterFrame (afterFrame row')) (afterFrame pd))
            (delimit p ++ d) tB)
        (delimit r0B ++ treeB) treeB &&
      allF (fun rt t =>
        eqB t (firstFrame rt) ||
          anyF (fun t' row => eqB (firstFrame row) t') t (afterFrame rt))
        (delimit r0B ++ treeB) rB)

private def verifyRaw (s : Bits) : Bool :=
  decodeCheck s && boundsAndEdgesCheck s && oriIndexCheck s &&
    edgesDistinctCheck s && transitivityCheck s && treeCheck s &&
    nodupRaw true (firstFrame (afterFrame (afterFrame (firstFrame s))))

private def verify (p : Bits × Bits) : Bool :=
  verifyRaw (delimit p.1 ++ p.2)

/-! ### Polynomial-time computability of the verifier -/

private theorem polyArcSrc {e b : Bits → Bits} (he : IsPolyTime e) (hb : IsPolyTime b) :
    IsPolyTime fun s => arcSrcB (e s) (b s) :=
  polyIte (polyHead hb) ((he.comp polyAfterFrame).comp polyFirstFrame)
    (he.comp polyFirstFrame)

private theorem polyArcDst {e b : Bits → Bits} (he : IsPolyTime e) (hb : IsPolyTime b) :
    IsPolyTime fun s => arcDstB (e s) (b s) :=
  polyIte (polyHead hb) (he.comp polyFirstFrame)
    ((he.comp polyAfterFrame).comp polyFirstFrame)

private theorem polySameUndir {e f : Bits → Bits} (he : IsPolyTime e) (hf : IsPolyTime f) :
    IsPolyTime fun s => sameUndirB (e s) (f s) :=
  let u1 := he.comp polyFirstFrame
  let v1 := (he.comp polyAfterFrame).comp polyFirstFrame
  let u2 := hf.comp polyFirstFrame
  let v2 := (hf.comp polyAfterFrame).comp polyFirstFrame
  IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polyNatEq u1 u2) (polyNatEq v1 v2))
    (IsPolyTime.combine Bool.and (polyNatEq u1 v2) (polyNatEq v1 u2))

private theorem polyIsEdgeOf {es u v : Bits → Bits}
    (hes : IsPolyTime es) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => isEdgeOfB (es s) (u s) (v s) :=
  let eu := polyAfterFrame.comp polyFirstFrame
  let ev := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  let u' := polyFirstFrame.comp polyFirstFrame
  let v' := polyFirstFrame.comp polyAfterFrame
  polyAnyF
    (P := fun uv e =>
      let u := firstFrame uv
      let v := afterFrame uv
      let eu := firstFrame e
      let ev := firstFrame (afterFrame e)
      (eqB eu u && eqB ev v) || (eqB eu v && eqB ev u))
    (IsPolyTime.combine Bool.or
      (IsPolyTime.combine Bool.and (polyNatEq eu u') (polyNatEq ev v'))
      (IsPolyTime.combine Bool.and (polyNatEq eu v') (polyNatEq ev u')))
    (polyPack hu hv) hes

private theorem polyDecodeCheck : IsPolyTime decodeCheck := by
  have hPair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hTriple : PolyDecodable WEdge := polyDecodable_prod polyDecodable_nat hPair
  have hInst : PolyDecodable SteinerTreeInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hTriple)
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
  have hNB : PolyDecodable (ℕ × Bool) := polyDecodable_prod polyDecodable_nat polyDecodable_bool
  have hCert : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat (polyDecodable_list hNB))
      (polyDecodable_list hTriple)
  exact IsPolyTime.combine Bool.and (hInst _ polyFirstFrame) (hCert _ polyAfterFrame)

private theorem polyBoundsAndEdgesCheck : IsPolyTime boundsAndEdgesCheck := by
  have hn := polyFirstFrame.comp polyFirstFrame
  have hes := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hr := ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hb := ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have heBody : IsPolyTime fun s =>
      let u := firstFrame (afterFrame s)
      let v := firstFrame (afterFrame (afterFrame s))
      let w := afterFrame (afterFrame (afterFrame s))
      ltB u (firstFrame s) && ltB v (firstFrame s) && !eqB u v && eqB w [true] :=
    let u := polyAfterFrame.comp polyFirstFrame
    let v := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
    let w := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
    IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and
          (polyNatLt u polyFirstFrame)
          (polyNatLt v polyFirstFrame))
        (polyNotB (polyNatEq u v)))
      (polyNatEq w (polyConst [true]))
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (polyNatLt (polyConst []) hn) (polyNatLt (polyConst []) hb))
      (polyAllF
        (P := fun nB' e =>
          let u := firstFrame e
          let v := firstFrame (afterFrame e)
          let w := afterFrame (afterFrame e)
          ltB u nB' && ltB v nB' && !eqB u v && eqB w [true])
        heBody hn hes))
    (polyAllF (P := fun nB' t => ltB t nB') (polyNatLt polyAfterFrame polyFirstFrame) hn hr)

private theorem polyOriIndexCheck : IsPolyTime oriIndexCheck := by
  have hes := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hmEO := polyAfterFrame.comp polyFirstFrame
  have hmE := hmEO.comp polyFirstFrame
  have hori := hmEO.comp polyAfterFrame
  have hsent := polyAppend (hori.comp polyAfterFrame)
    ((polyPack hmE (polyConst [false])).comp polyDelimit)
  have hkeyLt : IsPolyTime fun s =>
      keyLtRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (polyFrameCountEq hmE hes)
      (polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) hes hori))
    (IsPolyTime.combine Bool.or
      (polyNotB (polyFrameLt (polyConst []) hes))
      (polyAll2 (P := keyLtRaw) hkeyLt (polyConst []) hori hsent))

private theorem polyEdgesDistinctCheck : IsPolyTime edgesDistinctCheck := by
  have hes := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hori := (polyAfterFrame.comp polyFirstFrame).comp polyAfterFrame
  have hinner : IsPolyTime fun s =>
      !ltB (firstFrame (afterFrame (firstFrame s))) (firstFrame (afterFrame s)) ||
        !sameUndirB
          (frameAt (firstFrame (afterFrame (firstFrame s))) (firstFrame (firstFrame s)))
          (frameAt (firstFrame (afterFrame s)) (firstFrame (firstFrame s))) :=
    let i1 := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
    let i2 := polyAfterFrame.comp polyFirstFrame
    let es' := polyFirstFrame.comp polyFirstFrame
    IsPolyTime.combine Bool.or
      (polyNotB (polyNatLt i1 i2))
      (polyNotB (polySameUndir (polyFrameAt i1 es') (polyFrameAt i2 es')))
  exact polyAllF
    (P := fun eo p =>
      allF (fun ep q =>
        !ltB (firstFrame (afterFrame ep)) (firstFrame q) ||
          !sameUndirB (frameAt (firstFrame (afterFrame ep)) (firstFrame ep))
            (frameAt (firstFrame q) (firstFrame ep)))
        (delimit (firstFrame eo) ++ p) (afterFrame eo))
    (polyAllF
      (P := fun ep q =>
        !ltB (firstFrame (afterFrame ep)) (firstFrame q) ||
          !sameUndirB (frameAt (firstFrame (afterFrame ep)) (firstFrame ep))
            (frameAt (firstFrame q) (firstFrame ep)))
      hinner
      (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
      (polyFirstFrame.comp polyAfterFrame))
    (polyPack hes hori) hori

private theorem polyTransitivityCheck : IsPolyTime transitivityCheck := by
  have hes := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hori := (polyAfterFrame.comp polyFirstFrame).comp polyAfterFrame
  have hinner3 : IsPolyTime fun s =>
      let es'' := firstFrame (firstFrame s)
      let a' := firstFrame (afterFrame (firstFrame s))
      let d' := afterFrame (afterFrame (firstFrame s))
      let er := frameAt (firstFrame (afterFrame s)) es''
      eqB (arcSrcB er (afterFrame (afterFrame s))) a' &&
        eqB (arcDstB er (afterFrame (afterFrame s))) d' :=
    let es'' := polyFirstFrame.comp polyFirstFrame
    let a' := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
    let d' := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
    let er := polyFrameAt (polyAfterFrame.comp polyFirstFrame) es''
    let br := polyAfterFrame.comp polyAfterFrame
    IsPolyTime.combine Bool.and
      (polyNatEq (polyArcSrc er br) a')
      (polyNatEq (polyArcDst er br) d')
  have hinner2 : IsPolyTime fun s =>
      let es' := firstFrame (firstFrame (firstFrame s))
      let ori' := afterFrame (firstFrame (firstFrame s))
      let p' := afterFrame (firstFrame s)
      let ep := frameAt (firstFrame p') es'
      let eq' := frameAt (firstFrame (afterFrame s)) es'
      let a := arcSrcB ep (afterFrame p')
      let b := arcDstB ep (afterFrame p')
      let c := arcSrcB eq' (afterFrame (afterFrame s))
      let d := arcDstB eq' (afterFrame (afterFrame s))
      !eqB b c ||
        anyF (fun ead r =>
          let es'' := firstFrame ead
          let a' := firstFrame (afterFrame ead)
          let d' := afterFrame (afterFrame ead)
          let er := frameAt (firstFrame r) es''
          eqB (arcSrcB er (afterFrame r)) a' && eqB (arcDstB er (afterFrame r)) d')
          (delimit es' ++ (delimit a ++ d)) ori' :=
    let es' := (polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame
    let ori' := (polyFirstFrame.comp polyFirstFrame).comp polyAfterFrame
    let p' := polyFirstFrame.comp polyAfterFrame
    let ep := polyFrameAt (p'.comp polyFirstFrame) es'
    let eq' := polyFrameAt (polyAfterFrame.comp polyFirstFrame) es'
    let a := polyArcSrc ep (p'.comp polyAfterFrame)
    let b := polyArcDst ep (p'.comp polyAfterFrame)
    let c := polyArcSrc eq' (polyAfterFrame.comp polyAfterFrame)
    let d := polyArcDst eq' (polyAfterFrame.comp polyAfterFrame)
    IsPolyTime.combine Bool.or
      (polyNotB (polyNatEq b c))
      (polyAnyF
        (P := fun ead r =>
          let es'' := firstFrame ead
          let a' := firstFrame (afterFrame ead)
          let d' := afterFrame (afterFrame ead)
          let er := frameAt (firstFrame r) es''
          eqB (arcSrcB er (afterFrame r)) a' && eqB (arcDstB er (afterFrame r)) d')
        hinner3 (polyPack es' (polyPack a d)) ori')
  exact polyAllF
    (P := fun eo p =>
      allF (fun eop q =>
        let es' := firstFrame (firstFrame eop)
        let ori' := afterFrame (firstFrame eop)
        let p' := afterFrame eop
        let ep := frameAt (firstFrame p') es'
        let eq' := frameAt (firstFrame q) es'
        let a := arcSrcB ep (afterFrame p')
        let b := arcDstB ep (afterFrame p')
        let c := arcSrcB eq' (afterFrame q)
        let d := arcDstB eq' (afterFrame q)
        !eqB b c ||
          anyF (fun ead r =>
            let es'' := firstFrame ead
            let a' := firstFrame (afterFrame ead)
            let d' := afterFrame (afterFrame ead)
            let er := frameAt (firstFrame r) es''
            eqB (arcSrcB er (afterFrame r)) a' && eqB (arcDstB er (afterFrame r)) d')
            (delimit es' ++ (delimit a ++ d)) ori')
        (delimit eo ++ p) (afterFrame eo))
    (polyAllF
      (P := fun eop q =>
        let es' := firstFrame (firstFrame eop)
        let ori' := afterFrame (firstFrame eop)
        let p' := afterFrame eop
        let ep := frameAt (firstFrame p') es'
        let eq' := frameAt (firstFrame q) es'
        let a := arcSrcB ep (afterFrame p')
        let b := arcDstB ep (afterFrame p')
        let c := arcSrcB eq' (afterFrame q)
        let d := arcDstB eq' (afterFrame q)
        !eqB b c ||
          anyF (fun ead r =>
            let es'' := firstFrame ead
            let a' := firstFrame (afterFrame ead)
            let d' := afterFrame (afterFrame ead)
            let er := frameAt (firstFrame r) es''
            eqB (arcSrcB er (afterFrame r)) a' && eqB (arcDstB er (afterFrame r)) d')
            (delimit es' ++ (delimit a ++ d)) ori')
      hinner2 (polyPack polyFirstFrame polyAfterFrame) (polyFirstFrame.comp polyAfterFrame))
    (polyPack hes hori) hori

private theorem polyTreeCheck : IsPolyTime treeCheck := by
  have hes := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hr := ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hb := ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have htree := polyAfterFrame.comp polyAfterFrame
  have hr0 := polyFrameAt (polyConst []) hr
  have hpart1 := polyAllF
    (P := fun esB' row =>
      ltB [] (afterFrame (afterFrame row)) &&
        isEdgeOfB esB' (firstFrame row) (firstFrame (afterFrame row)))
    (IsPolyTime.combine Bool.and
      (polyNatLt (polyConst []) ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame))
      (polyIsEdgeOf polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
        ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)))
    hes htree
  have hclimbInner : IsPolyTime fun s =>
      eqB (firstFrame (afterFrame s)) (firstFrame (firstFrame s)) &&
        ltB (afterFrame (afterFrame (afterFrame s))) (afterFrame (firstFrame s)) :=
    IsPolyTime.combine Bool.and
      (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyFirstFrame))
      (polyNatLt ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
        (polyFirstFrame.comp polyAfterFrame))
  have hpart2 := polyAllF
    (P := fun rt row =>
      let r0 := firstFrame rt
      let tB := afterFrame rt
      let p := firstFrame (afterFrame row)
      let d := afterFrame (afterFrame row)
      eqB p r0 ||
        anyF (fun pd row' =>
          eqB (firstFrame row') (firstFrame pd) &&
            ltB (afterFrame (afterFrame row')) (afterFrame pd))
          (delimit p ++ d) tB)
    (IsPolyTime.combine Bool.or
      (polyNatEq ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
        (polyFirstFrame.comp polyFirstFrame))
      (polyAnyF
        (P := fun pd row' =>
          eqB (firstFrame row') (firstFrame pd) &&
            ltB (afterFrame (afterFrame row')) (afterFrame pd))
        hclimbInner
        (polyPack ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
          ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame))
        (polyFirstFrame.comp polyAfterFrame)))
    (polyPack hr0 htree) htree
  have hpart3 := polyAllF
    (P := fun rt t =>
      eqB t (firstFrame rt) ||
        anyF (fun t' row => eqB (firstFrame row) t') t (afterFrame rt))
    (IsPolyTime.combine Bool.or
      (polyNatEq polyAfterFrame (polyFirstFrame.comp polyFirstFrame))
      (polyAnyF (P := fun t' row => eqB (firstFrame row) t')
        (polyNatEq (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
        polyAfterFrame (polyFirstFrame.comp polyAfterFrame)))
    (polyPack hr0 htree) hr
  exact IsPolyTime.combine Bool.or
    (polyNotB (polyFrameLt (polyConst []) hr))
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and (polyNotB (polyFrameLt hb htree)) hpart1)
        hpart2)
      hpart3)

private theorem polyVerifyRaw : IsPolyTime verifyRaw :=
  IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and
          (IsPolyTime.combine Bool.and
            (IsPolyTime.combine Bool.and polyDecodeCheck polyBoundsAndEdgesCheck)
            polyOriIndexCheck)
          polyEdgesDistinctCheck)
        polyTransitivityCheck)
      polyTreeCheck)
    (polyNodupRaw true
      (((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame))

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

/-! ### Decoding specification -/

private theorem decode_arcSrcB {eB bB : Bits} {e : WEdge} {b : Bool}
    (he : bitDecode eB = some e) (hb : bitDecode bB = some b) :
    decodeNat (arcSrcB eB bB) = arcSrc e b := by
  obtain ⟨hu, hvw⟩ := decode_pair_fields he
  obtain ⟨hv, _⟩ := decode_pair_fields hvw
  rw [bool_eq_of_decode hb]
  cases b <;> simp [arcSrcB, arcSrc, Option.some.inj hu, Option.some.inj hv]

private theorem decode_arcDstB {eB bB : Bits} {e : WEdge} {b : Bool}
    (he : bitDecode eB = some e) (hb : bitDecode bB = some b) :
    decodeNat (arcDstB eB bB) = arcDst e b := by
  obtain ⟨hu, hvw⟩ := decode_pair_fields he
  obtain ⟨hv, _⟩ := decode_pair_fields hvw
  rw [bool_eq_of_decode hb]
  cases b <;> simp [arcDstB, arcDst, Option.some.inj hu, Option.some.inj hv]

private theorem sameUndirB_eq {eB fB : Bits} {e f : WEdge}
    (he : bitDecode eB = some e) (hf : bitDecode fB = some f) :
    sameUndirB eB fB = sameUndir e f := by
  obtain ⟨hu1, hvw1⟩ := decode_pair_fields he
  obtain ⟨hv1, _⟩ := decode_pair_fields hvw1
  obtain ⟨hu2, hvw2⟩ := decode_pair_fields hf
  obtain ⟨hv2, _⟩ := decode_pair_fields hvw2
  simp [sameUndirB, sameUndir, eqB, Option.some.inj hu1, Option.some.inj hv1,
    Option.some.inj hu2, Option.some.inj hv2]

private theorem isEdgeOfB_eq {esB uB vB : Bits} {es : List WEdge} {u v : ℕ}
    (hes : bitDecode esB = some es) (hu : bitDecode uB = some u) (hv : bitDecode vB = some v) :
    isEdgeOfB esB uB vB = isEdgeOf es u v := by
  dsimp only [isEdgeOfB, isEdgeOf]
  rw [anyF_decode hes]
  intro eB e he
  obtain ⟨heu, hevw⟩ := decode_pair_fields he
  obtain ⟨hev, _⟩ := decode_pair_fields hevw
  simp [eqB, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu, Option.some.inj hv,
    Option.some.inj heu, Option.some.inj hev]

private theorem ori_index_iff {esB mEB oriB : Bits} {es : List WEdge} {mE : ℕ}
    {ori : List (ℕ × Bool)}
    (hes : bitDecode esB = some es) (hmE : bitDecode mEB = some mE)
    (hori : bitDecode oriB = some ori) :
    (frameCountEq mEB esB &&
      all2 (fun _ _ _ => true) [] esB oriB &&
      (!frameLt [] esB ||
        all2 keyLtRaw [] oriB (afterFrame oriB ++ delimit (delimit mEB ++ [false])))) = true ↔
      mE = es.length ∧ es.length = ori.length ∧
        (ori.map Prod.fst).Pairwise (· < ·) ∧ ∀ p ∈ ori, p.1 < es.length := by
  have hcnt : frameCountEq mEB esB = decide (mE = es.length) := by
    rw [frameCountEq_decode hes, Option.some.inj hmE]
    simp [eq_comm]
  have hlen : all2 (fun _ _ _ => true) [] esB oriB = decide (es.length = ori.length) := by
    rw [all2_decode hes hori (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)]
    simp
  have hlt0 : frameLt [] esB = decide (0 < es.length) := by
    rw [frameLt_decode hes]; rfl
  have hsent_dec : bitDecode (α := ℕ × Bool) (delimit mEB ++ [false]) = some (mE, false) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    change (bitDecode (α := ℕ) mEB).bind
      (fun a => Option.map (fun b => (a, b)) (bitDecode (α := Bool) [false])) = some (mE, false)
    rw [hmE]; rfl
  have hshift := decode_shift hori hsent_dec
  have hasc : all2 keyLtRaw [] oriB (afterFrame oriB ++ delimit (delimit mEB ++ [false])) =
      ascending Prod.fst ori (mE, false) := by
    rw [all2_decode hori hshift (Q := fun p q => decide (p.1 < q.1))]
    · rfl
    · intro pB qB p q hp hq
      obtain ⟨hp1, _⟩ := decode_pair_fields hp
      obtain ⟨hq1, _⟩ := decode_pair_fields hq
      simp [keyLtRaw, Option.some.inj hp1, Option.some.inj hq1]
  rw [hcnt, hlen, hlt0, hasc]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.not_lt, Nat.le_zero, decide_eq_true_eq, ascending_iff]
  constructor
  · rintro ⟨⟨rfl, hlen'⟩, h0 | ⟨_, hpw, hbd⟩⟩
    · have horiNil : ori = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst horiNil; simp [hlen']
    · exact ⟨rfl, hlen', hpw, hbd⟩
  · rintro ⟨rfl, hlen', hpw, hbd⟩
    refine ⟨⟨rfl, hlen'⟩, ?_⟩
    cases es with
    | nil => exact Or.inl rfl
    | cons _ _ =>
      have hne : ori ≠ [] := by intro h; simp [h] at hlen'
      exact Or.inr ⟨hne, hpw, hbd⟩

private theorem allF_mem {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool} {Q : α → Bool}
    {c x : Bits} {as : List α} (h : bitDecode (α := List α) x = some as)
    (hPQ : ∀ b a, a ∈ as → bitDecode (α := α) b = some a → P c b = Q a) :
    allF P c x = as.all Q := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [allF, hb]
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    simp only [List.all_cons, hPQ _ _ (List.mem_cons_self ..) hba,
      ih fun b a ha => hPQ b a (List.mem_cons_of_mem _ ha)]

private theorem anyF_mem {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool} {Q : α → Bool}
    {c x : Bits} {as : List α} (h : bitDecode (α := List α) x = some as)
    (hPQ : ∀ b a, a ∈ as → bitDecode (α := α) b = some a → P c b = Q a) :
    anyF P c x = as.any Q := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [anyF, hb]
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    simp only [List.any_cons, hPQ _ _ (List.mem_cons_self ..) hba,
      ih fun b a ha => hPQ b a (List.mem_cons_of_mem _ ha)]

private theorem frameAt_getElem! {α : Type} [BitstringEncoding α] [Inhabited α]
    {xsB jB : Bits} {xs : List α} {j : ℕ}
    (hxs : bitDecode (α := List α) xsB = some xs) (hj : bitDecode (α := ℕ) jB = some j)
    (hlt : j < xs.length) :
    bitDecode (α := α) (frameAt jB xsB) = some (xs[j]!) := by
  have h1 : decodeNat jB < xs.length := by rw [Option.some.inj hj]; exact hlt
  rw [frameAt_decode hxs h1]
  simp [Option.some.inj hj, hlt]

private theorem verify_decoded_iff {x w : Bits} {n B mE : ℕ} {es : List WEdge}
    {R : List ℕ} {ori : List (ℕ × Bool)} {tree : List TreeArc}
    (hx : bitDecode (α := SteinerTreeInstance) x = some (n, es, R, B))
    (hw : bitDecode (α := Cert) w = some ((mE, ori), tree)) :
    verify (x, w) = true ↔
      (0 < n ∧ 0 < B ∧ (∀ e ∈ es, e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1 ∧ e.2.2 = 1) ∧
        ∀ t ∈ R, t < n) ∧
      (mE = es.length ∧ es.length = ori.length ∧
        (ori.map Prod.fst).Pairwise (· < ·) ∧ ∀ p ∈ ori, p.1 < es.length) ∧
      R.Nodup ∧
      (∀ p ∈ ori, ∀ q ∈ ori, p.1 < q.1 → sameUndir (es[p.1]!) (es[q.1]!) = false) ∧
      (∀ p ∈ ori, ∀ q ∈ ori,
        arcDst (es[p.1]!) p.2 = arcSrc (es[q.1]!) q.2 →
          ∃ r ∈ ori, arcSrc (es[r.1]!) r.2 = arcSrc (es[p.1]!) p.2 ∧
            arcDst (es[r.1]!) r.2 = arcDst (es[q.1]!) q.2) ∧
      (R = [] ∨
        (tree.length ≤ B ∧
          (∀ row ∈ tree, 0 < row.2.2 ∧ isEdgeOf es row.1 row.2.1 = true) ∧
          (∀ row ∈ tree, row.2.1 = R[0]! ∨
            ∃ row' ∈ tree, row'.1 = row.2.1 ∧ row'.2.2 < row.2.2) ∧
          ∀ t ∈ R, t = R[0]! ∨ ∃ row ∈ tree, row.1 = t)) := by
  have h1 : firstFrame (delimit x ++ w) = x := firstFrame_delimit x w
  have h2 : afterFrame (delimit x ++ w) = w := afterFrame_delimit x w
  obtain ⟨hnB, hesRB⟩ := decode_pair_fields hx
  obtain ⟨hesB, hrB'⟩ := decode_pair_fields hesRB
  obtain ⟨hrB, hbB⟩ := decode_pair_fields hrB'
  obtain ⟨hmEO, htreeB⟩ := decode_pair_fields hw
  obtain ⟨hmEB, horiB⟩ := decode_pair_fields hmEO
  have hdec : decodeCheck (delimit x ++ w) = true := by simp [decodeCheck, h1, h2, hx, hw]
  have hbe_iff : boundsAndEdgesCheck (delimit x ++ w) = true ↔
      0 < n ∧ 0 < B ∧ (∀ e ∈ es, e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1 ∧ e.2.2 = 1) ∧
        ∀ t ∈ R, t < n := by
    dsimp only [boundsAndEdgesCheck]
    have hnil : decodeNat [] = 0 := rfl
    rw [h1, allF_decode hesB (Q := fun e =>
      decide (e.1 < n) && decide (e.2.1 < n) && !decide (e.1 = e.2.1) && decide (e.2.2 = 1)),
      allF_decode hrB (Q := fun t => decide (t < n))]
    · simp only [ltB, Option.some.inj hnB, Option.some.inj hbB, hnil, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨⟨⟨hn', hb'⟩, hes'⟩, hr'⟩
        exact ⟨hn', hb', fun e he => let ⟨⟨⟨a, b⟩, c⟩, d⟩ := hes' e he; ⟨a, b, c, d⟩, hr'⟩
      · rintro ⟨hn', hb', hes', hr'⟩
        exact ⟨⟨⟨hn', hb'⟩, fun e he => let ⟨a, b, c, d⟩ := hes' e he; ⟨⟨⟨a, b⟩, c⟩, d⟩⟩, hr'⟩
    · intro tB t ht
      simp [ltB, Option.some.inj hnB, Option.some.inj ht]
    · intro eB e he
      obtain ⟨hu, hvw⟩ := decode_pair_fields he
      obtain ⟨hv, hw'⟩ := decode_pair_fields hvw
      have h1_dec : decodeNat [true] = 1 := rfl
      simp [ltB, eqB, Option.some.inj hnB, Option.some.inj hu, Option.some.inj hv,
        Option.some.inj hw', h1_dec]
  have hori_iff : oriIndexCheck (delimit x ++ w) = true ↔
      mE = es.length ∧ es.length = ori.length ∧
        (ori.map Prod.fst).Pairwise (· < ·) ∧ ∀ p ∈ ori, p.1 < es.length := by
    dsimp only [oriIndexCheck]
    rw [h1, h2]
    exact ori_index_iff hesB hmEB horiB
  have hnodupR_eq :
      nodupRaw true (firstFrame (afterFrame (afterFrame (firstFrame (delimit x ++ w))))) =
      decide R.Nodup := by
    rw [h1, nodupRaw_nat hrB]
  have hedge_iff : (∀ p ∈ ori, p.1 < es.length) →
      (edgesDistinctCheck (delimit x ++ w) = true ↔
        ∀ p ∈ ori, ∀ q ∈ ori, p.1 < q.1 → sameUndir (es[p.1]!) (es[q.1]!) = false) := by
    intro hbd
    dsimp only [edgesDistinctCheck]
    rw [h1, h2, allF_mem horiB (Q := fun p => ori.all fun q =>
      !decide (p.1 < q.1) || !sameUndir (es[p.1]!) (es[q.1]!))]
    · simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · intro h p hp q hq hpq
        exact (h p hp q hq).resolve_left (not_not.mpr hpq)
      · intro h p hp q hq
        by_cases hpq : p.1 < q.1
        · exact Or.inr (h p hp q hq hpq)
        · exact Or.inl hpq
    · intro pB p hpMem hp
      obtain ⟨hp1, _⟩ := decode_pair_fields hp
      rw [firstFrame_delimit, afterFrame_delimit, allF_mem horiB]
      intro qB q hqMem hq
      obtain ⟨hq1, _⟩ := decode_pair_fields hq
      have hep := frameAt_getElem! hesB hp1 (hbd p hpMem)
      have heq := frameAt_getElem! hesB hq1 (hbd q hqMem)
      simp [ltB, firstFrame_delimit, afterFrame_delimit, Option.some.inj hp1,
        Option.some.inj hq1, sameUndirB_eq hep heq]
  have htr_iff : (∀ p ∈ ori, p.1 < es.length) →
      (transitivityCheck (delimit x ++ w) = true ↔
        ∀ p ∈ ori, ∀ q ∈ ori,
          arcDst (es[p.1]!) p.2 = arcSrc (es[q.1]!) q.2 →
            ∃ r ∈ ori, arcSrc (es[r.1]!) r.2 = arcSrc (es[p.1]!) p.2 ∧
              arcDst (es[r.1]!) r.2 = arcDst (es[q.1]!) q.2) := by
    intro hbd
    dsimp only [transitivityCheck]
    rw [h1, h2, allF_mem horiB (Q := fun p => ori.all fun q =>
      !decide (arcDst (es[p.1]!) p.2 = arcSrc (es[q.1]!) q.2) ||
        ori.any fun r =>
          decide (arcSrc (es[r.1]!) r.2 = arcSrc (es[p.1]!) p.2) &&
            decide (arcDst (es[r.1]!) r.2 = arcDst (es[q.1]!) q.2))]
    · simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h p hp q hq heq
        exact (h p hp q hq).resolve_left (not_not.mpr heq)
      · intro h p hp q hq
        by_cases heq : arcDst (es[p.1]!) p.2 = arcSrc (es[q.1]!) q.2
        · exact Or.inr (h p hp q hq heq)
        · exact Or.inl heq
    · intro pB p hpMem hp
      obtain ⟨hp1, hp2⟩ := decode_pair_fields hp
      rw [afterFrame_delimit, allF_mem horiB]
      intro qB q hqMem hq
      obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
      have hep := frameAt_getElem! hesB hp1 (hbd p hpMem)
      have heq := frameAt_getElem! hesB hq1 (hbd q hqMem)
      rw [firstFrame_delimit, afterFrame_delimit, firstFrame_delimit, afterFrame_delimit]
      congr 1
      · simp [eqB, decode_arcDstB hep hp2, decode_arcSrcB heq hq2]
      · rw [anyF_mem horiB]
        intro rB r hrMem hr
        obtain ⟨hr1, hr2⟩ := decode_pair_fields hr
        have her := frameAt_getElem! hesB hr1 (hbd r hrMem)
        simp [eqB, firstFrame_delimit, afterFrame_delimit,
          decode_arcSrcB her hr2, decode_arcDstB her hr2,
          decode_arcSrcB hep hp2, decode_arcDstB heq hq2]
  have htree_iff : treeCheck (delimit x ++ w) = true ↔
      R = [] ∨
        (tree.length ≤ B ∧
          (∀ row ∈ tree, 0 < row.2.2 ∧ isEdgeOf es row.1 row.2.1 = true) ∧
          (∀ row ∈ tree, row.2.1 = R[0]! ∨
            ∃ row' ∈ tree, row'.1 = row.2.1 ∧ row'.2.2 < row.2.2) ∧
          ∀ t ∈ R, t = R[0]! ∨ ∃ row ∈ tree, row.1 = t) := by
    dsimp only [treeCheck]
    have hnil : decodeNat [] = 0 := rfl
    rw [h1, h2]
    have hlt0 : frameLt [] (firstFrame (afterFrame (afterFrame x))) = decide (0 < R.length) := by
      rw [frameLt_decode hrB]; rfl
    rw [hlt0]
    cases R with
    | nil => simp
    | cons r0 R' =>
      simp only [List.length_cons, Nat.zero_lt_succ, decide_true, Bool.not_true, Bool.false_or,
        List.cons_ne_nil, false_or]
      have hr0_dec : bitDecode (α := ℕ) (frameAt [] (firstFrame (afterFrame (afterFrame x)))) =
          some r0 := by
        have h := frameAt_decode hrB (j := []) (by rw [hnil]; exact Nat.zero_lt_succ _)
        simpa [hnil] using h
      have hlenT : (!frameLt (afterFrame (afterFrame (afterFrame x))) (afterFrame w)) =
          decide (tree.length ≤ B) := by
        rw [frameLt_decode htreeB, Option.some.inj hbB]
        by_cases h : tree.length ≤ B
        · simp [h, Nat.not_lt.mpr h]
        · simp [h, Nat.lt_of_not_ge h]
      have hp1 : allF (fun esB' row =>
            ltB [] (afterFrame (afterFrame row)) &&
              isEdgeOfB esB' (firstFrame row) (firstFrame (afterFrame row)))
          (firstFrame (afterFrame x)) (afterFrame w) =
          tree.all fun row => decide (0 < row.2.2) && isEdgeOf es row.1 row.2.1 := by
        rw [allF_decode htreeB]
        intro rowB row hrow
        obtain ⟨hc, hpd⟩ := decode_pair_fields hrow
        obtain ⟨hp, hd⟩ := decode_pair_fields hpd
        simp [ltB, hnil, Option.some.inj hd, isEdgeOfB_eq hesB hc hp]
      have hp2 : allF (fun rt row =>
            eqB (firstFrame (afterFrame row)) (firstFrame rt) ||
              anyF (fun pd row' =>
                eqB (firstFrame row') (firstFrame pd) &&
                  ltB (afterFrame (afterFrame row')) (afterFrame pd))
                (delimit (firstFrame (afterFrame row)) ++ afterFrame (afterFrame row))
                (afterFrame rt))
          (delimit (frameAt [] (firstFrame (afterFrame (afterFrame x)))) ++ afterFrame w)
          (afterFrame w) =
          tree.all fun row => decide (row.2.1 = r0) ||
            tree.any fun row' => decide (row'.1 = row.2.1) && decide (row'.2.2 < row.2.2) := by
        rw [allF_decode htreeB]
        intro rowB row hrow
        obtain ⟨_, hpd⟩ := decode_pair_fields hrow
        obtain ⟨hp, hd⟩ := decode_pair_fields hpd
        rw [firstFrame_delimit, afterFrame_delimit]
        congr 1
        · simp [eqB, Option.some.inj hp, Option.some.inj hr0_dec]
        · rw [anyF_decode htreeB]
          intro rowB' row' hrow'
          obtain ⟨hc', hpd'⟩ := decode_pair_fields hrow'
          obtain ⟨_, hd'⟩ := decode_pair_fields hpd'
          simp [eqB, ltB, firstFrame_delimit, afterFrame_delimit, Option.some.inj hc',
            Option.some.inj hp, Option.some.inj hd', Option.some.inj hd]
      have hp3 : allF (fun rt t =>
            eqB t (firstFrame rt) ||
              anyF (fun t' row => eqB (firstFrame row) t') t (afterFrame rt))
          (delimit (frameAt [] (firstFrame (afterFrame (afterFrame x)))) ++ afterFrame w)
          (firstFrame (afterFrame (afterFrame x))) =
          (r0 :: R').all fun t => decide (t = r0) || tree.any fun row => decide (row.1 = t) := by
        rw [allF_decode hrB]
        intro tB t ht
        rw [firstFrame_delimit, afterFrame_delimit]
        congr 1
        · simp [eqB, Option.some.inj ht, Option.some.inj hr0_dec]
        · rw [anyF_decode htreeB]
          intro rowB row hrow
          obtain ⟨hc, _⟩ := decode_pair_fields hrow
          simp [eqB, Option.some.inj hc, Option.some.inj ht]
      rw [hlenT, hp1, hp2, hp3]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        List.any_eq_true, List.getElem!_cons_zero]
      exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩
  unfold verify verifyRaw
  simp only [hdec, Bool.true_and, Bool.and_eq_true, hbe_iff, hori_iff, hnodupR_eq,
    decide_eq_true_eq, htree_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hbe, hori⟩, hedge⟩, htr⟩, htree⟩, hndR⟩
    exact ⟨hbe, hori, hndR, (hedge_iff hori.2.2.2).mp hedge, (htr_iff hori.2.2.2).mp htr, htree⟩
  · rintro ⟨hbe, hori, hndR, hedge, htr, htree⟩
    exact ⟨⟨⟨⟨⟨hbe, hori⟩, (hedge_iff hori.2.2.2).mpr hedge⟩,
      (htr_iff hori.2.2.2).mpr htr⟩, htree⟩, hndR⟩

/-! ### Soundness and completeness -/

private theorem sound {x w : Bits} (h : verify (x, w) = true) :
    steinerTreeComparabilityDec x = true := by
  classical
  have hdec : decodeCheck (delimit x ++ w) = true := by
    have h' := h
    simp only [verify, verifyRaw, Bool.and_eq_true] at h'
    exact h'.1.1.1.1.1.1
  simp only [decodeCheck, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Option.isSome_iff_exists] at hdec
  obtain ⟨⟨⟨n, es, R, B⟩, hx⟩, ⟨⟨⟨mE, ori⟩, tree⟩, hw⟩⟩ := hdec
  obtain ⟨⟨hnPos, hBPos, hesValid, hRLt⟩, ⟨_, hlenO, hpwO, hbdO⟩,
      hnodup_R, hedgeDist, htrO, htree⟩ :=
    (verify_decoded_iff hx hw).mp h
  simp only [steinerTreeComparabilityDec, hx, decide_eq_true_eq]
  -- Every index `< es.length` appears in `ori`.
  have hori_cover : ∀ k < es.length, ∃ b : Bool, (k, b) ∈ ori := by
    intro k hk
    have hmem := mem_of_pairwise hpwO
      (fun a ha => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha; exact hbdO p hp)
      (by rw [List.length_map, ← hlenO]) hk
    obtain ⟨⟨k', b⟩, hp, rfl⟩ := List.mem_map.mp hmem
    exact ⟨b, hp⟩
  -- Distinctness of undirected edges at distinct indices of `es`.
  have hes_idx_dist : ∀ i (hi : i < es.length) j (hj : j < es.length), i ≠ j →
      sameUndir es[i] es[j] = false := by
    intro i hi j hj hij
    obtain ⟨bi, hbi⟩ := hori_cover i hi
    obtain ⟨bj, hbj⟩ := hori_cover j hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simpa [hi, hj] using hedgeDist (i, bi) hbi (j, bj) hbj hlt
    · have h := hedgeDist (j, bj) hbj (i, bi) hbi hgt
      simp only [hi, hj, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem,
        Option.getD_some] at h
      simp only [sameUndir, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at h ⊢
      tauto
  have hnodup_es : es.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    by_contra hne
    have hne' : i ≠ j := fun h => hne (Fin.ext h)
    have h := hes_idx_dist i hi j hj hne'
    rw [heq] at h
    simp [sameUndir] at h
  have huniq_es : ∀ e1 ∈ es, ∀ e2 ∈ es,
      (e1.1 = e2.1 ∧ e1.2.1 = e2.2.1 ∨ e1.1 = e2.2.1 ∧ e1.2.1 = e2.1) → e1 = e2 := by
    intro e1 he1 e2 he2 hsame
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he1
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he2
    by_cases hij : i = j
    · subst hij; rfl
    · have h := hes_idx_dist i hi j hj hij
      simp only [sameUndir, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at h
      tauto
  -- Comparability witness `r u v := ∃ p ∈ ori, arcSrc (es[p.1]!) p.2 = u.val ∧ arcDst ... = v.val`.
  have hcomp : IsComparabilityGraph (SteinerTree.Graph (n, es, R, B) es) := by
    let r : Fin n → Fin n → Prop := fun u v =>
      ∃ p ∈ ori, arcSrc (es[p.1]!) p.2 = u.val ∧ arcDst (es[p.1]!) p.2 = v.val
    have hirr : Std.Irrefl r := ⟨fun u ⟨p, hp, hs, hd⟩ => by
      have hlt := hbdO p hp
      have hget : es[p.1]! = es[p.1]'hlt := by simp [hlt]
      have hne := (hesValid _ (List.getElem_mem hlt)).2.2.1
      rw [hget] at hs hd
      cases pb : p.2 <;> simp only [pb, arcSrc, arcDst, ↓reduceIte, Bool.false_eq_true] at hs hd
      · exact hne (hs.trans hd.symm)
      · exact hne (hd.trans hs.symm)⟩
    have htr : IsTrans (Fin n) r := ⟨fun a b c ⟨p, hp, hpa, hpb⟩ ⟨q, hq, hqb, hqc⟩ => by
      obtain ⟨r', hr', hra, hrc⟩ := htrO p hp q hq (hpb.trans hqb.symm)
      exact ⟨r', hr', hra.trans hpa, hrc.trans hqc⟩⟩
    refine ⟨r, ⟨⟩, fun u v => ?_⟩
    change (u ≠ v ∧ ((u.val, v.val) ∈ es.map (fun e => (e.1, e.2.1)) ∨
        (v.val, u.val) ∈ es.map (fun e => (e.1, e.2.1)))) ↔ r u v ∨ r v u
    constructor
    · rintro ⟨_, hmem | hmem⟩
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
        obtain ⟨b, hb⟩ := hori_cover k hk
        rcases Prod.mk.inj heq with ⟨hu', hv'⟩
        cases b
        · exact Or.inl ⟨(k, false), hb, by simp [arcSrc, hk, hu'], by simp [arcDst, hk, hv']⟩
        · exact Or.inr ⟨(k, true), hb, by simp [arcSrc, hk, hv'], by simp [arcDst, hk, hu']⟩
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
        obtain ⟨b, hb⟩ := hori_cover k hk
        rcases Prod.mk.inj heq with ⟨hv', hu'⟩
        cases b
        · exact Or.inr ⟨(k, false), hb, by simp [arcSrc, hk, hv'], by simp [arcDst, hk, hu']⟩
        · exact Or.inl ⟨(k, true), hb, by simp [arcSrc, hk, hu'], by simp [arcDst, hk, hv']⟩
    · rintro (⟨p, hp, hs, hd⟩ | ⟨p, hp, hs, hd⟩)
      · have hlt := hbdO p hp
        have hget : es[p.1]! = es[p.1]'hlt := by simp [hlt]
        have hmem : es[p.1]'hlt ∈ es := List.getElem_mem hlt
        refine ⟨fun heq => hirr.irrefl u ⟨p, hp, hs, heq ▸ hd⟩, ?_⟩
        rw [hget] at hs hd
        cases pb : p.2 <;> simp only [pb, arcSrc, arcDst, ↓reduceIte, Bool.false_eq_true] at hs hd
        · exact Or.inl (List.mem_map.mpr ⟨es[p.1]'hlt, hmem, Prod.ext hs hd⟩)
        · exact Or.inr (List.mem_map.mpr ⟨es[p.1]'hlt, hmem, Prod.ext hd hs⟩)
      · have hlt := hbdO p hp
        have hget : es[p.1]! = es[p.1]'hlt := by simp [hlt]
        have hmem : es[p.1]'hlt ∈ es := List.getElem_mem hlt
        refine ⟨fun heq => hirr.irrefl u ⟨p, hp, heq ▸ hs, hd⟩, ?_⟩
        rw [hget] at hs hd
        cases pb : p.2 <;> simp only [pb, arcSrc, arcDst, ↓reduceIte, Bool.false_eq_true] at hs hd
        · exact Or.inr (List.mem_map.mpr ⟨es[p.1]'hlt, hmem, Prod.ext hs hd⟩)
        · exact Or.inl (List.mem_map.mpr ⟨es[p.1]'hlt, hmem, Prod.ext hd hs⟩)
  -- Feasibility witness `T ⊆ es`.
  have hfeas : SteinerTreeFeasible (n, es, R, B) := by
    rcases htree with rfl | ⟨htLen, htEdge, htClimb, htCover⟩
    · exact ⟨[], List.nil_sublist _, by simp, by simp, by simp⟩
    · cases hR : R with
      | nil => exact ⟨[], List.nil_sublist _, by simp, by simp, by simp⟩
      | cons r0 R' =>
        rw [hR] at htClimb htCover hRLt
        simp only [List.getElem!_cons_zero] at htClimb htCover
        let T := es.filter fun e => tree.any fun row =>
          (decide (e.1 = row.1) && decide (e.2.1 = row.2.1)) ||
            (decide (e.1 = row.2.1) && decide (e.2.1 = row.1))
        have hTsub : T.Sublist es := List.filter_sublist
        have hTnodup : T.Nodup := hnodup_es.filter _
        -- Each `e ∈ T` is uniquely matched by some `row ∈ tree`, giving `T.length ≤ tree.length`.
        have hTlen : T.length ≤ tree.length := by
          have hex : ∀ e ∈ T, ∃ row ∈ tree,
              (e.1 = row.1 ∧ e.2.1 = row.2.1) ∨ (e.1 = row.2.1 ∧ e.2.1 = row.1) := by
            intro e he
            have h1 := (List.mem_filter.mp he).2
            simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at h1
            exact h1
          let pick : {e // e ∈ T} → TreeArc := fun ⟨e, he⟩ => (hex e he).choose
          have hpick_mem : ∀ p : {e // e ∈ T}, pick p ∈ tree := fun p => (hex p.1 p.2).choose_spec.1
          have hpick_inj : Function.Injective pick := by
            intro ⟨e1, he1⟩ ⟨e2, he2⟩ hEq
            have h1 := (hex e1 he1).choose_spec.2
            have h2 := (hex e2 he2).choose_spec.2
            change (hex e1 he1).choose = (hex e2 he2).choose at hEq
            rw [hEq] at h1
            have hsame : (e1.1 = e2.1 ∧ e1.2.1 = e2.2.1) ∨ (e1.1 = e2.2.1 ∧ e1.2.1 = e2.1) := by
              rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
              · exact Or.inl ⟨a1.trans a2.symm, b1.trans b2.symm⟩
              · exact Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩
              · exact Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩
              · exact Or.inl ⟨a1.trans a2.symm, b1.trans b2.symm⟩
            exact Subtype.ext (huniq_es e1 (hTsub.subset he1) e2 (hTsub.subset he2) hsame)
          have hnd_img : (T.attach.map pick).Nodup := (List.nodup_attach.mpr hTnodup).map hpick_inj
          have hsub_fin : (T.attach.map pick).toFinset ⊆ tree.toFinset := fun r hr => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
            exact List.mem_toFinset.mpr (hpick_mem p)
          have hc1 : (T.attach.map pick).toFinset.card = T.length := by
            rw [List.toFinset_card_of_nodup hnd_img, List.length_map, List.length_attach]
          have hc2 : tree.toFinset.card ≤ tree.length := List.toFinset_card_le tree
          have hc3 := Finset.card_le_card hsub_fin
          omega
        have hTsum : (T.map fun e => e.2.2).sum ≤ B := by
          have hall1 : ∀ e ∈ T, e.2.2 = 1 := fun e he => (hesValid e (hTsub.subset he)).2.2.2
          have hmap1 : T.map (fun e => e.2.2) = List.replicate T.length 1 :=
            List.eq_replicate_iff.mpr ⟨List.length_map .., fun w hw => by
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw; exact hall1 e he⟩
          rw [hmap1, List.sum_replicate, smul_eq_mul, mul_one]
          omega
        have hr0Lt : r0 < n := hRLt r0 (List.mem_cons_self ..)
        -- Every row `(c, p, d) ∈ tree` has `c < n` and is reachable from `r0` in `Graph i T`.
        have hrow_adj : ∀ row ∈ tree, ∃ (hc : row.1 < n) (hp : row.2.1 < n),
            (SteinerTree.Graph (n, es, r0 :: R', B) T).Adj ⟨row.1, hc⟩ ⟨row.2.1, hp⟩ := by
          intro row hrow
          have hedge := (htEdge row hrow).2
          simp only [isEdgeOf, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hedge
          obtain ⟨e, he, hmatch⟩ := hedge
          have heT : e ∈ T := by
            rw [List.mem_filter]
            refine ⟨he, List.any_eq_true.mpr ⟨row, hrow, ?_⟩⟩
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact hmatch
          obtain ⟨hu, hv, hne, _⟩ := hesValid e he
          rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨h1 ▸ hu, h2 ▸ hv, fun heq => hne (by
              have := congrArg Fin.val heq; simp only at this; omega),
              Or.inl (List.mem_map.mpr ⟨e, heT, Prod.ext h1 h2⟩)⟩
          · refine ⟨h2 ▸ hv, h1 ▸ hu, fun heq => hne (by
              have := congrArg Fin.val heq; simp only at this; omega),
              Or.inr (List.mem_map.mpr ⟨e, heT, Prod.ext h1 h2⟩)⟩
        have hreach_row : ∀ d : ℕ, ∀ row ∈ tree, row.2.2 = d →
            ∀ hc : row.1 < n,
              (SteinerTree.Graph (n, es, r0 :: R', B) T).Reachable ⟨r0, hr0Lt⟩ ⟨row.1, hc⟩ := by
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ih =>
            intro row hrow hd hc
            obtain ⟨_, hp, hadj⟩ := hrow_adj row hrow
            rcases htClimb row hrow with heq | ⟨row', hrow', h1, hlt⟩
            · have hp_eq : (⟨row.2.1, hp⟩ : Fin n) = ⟨r0, hr0Lt⟩ := Fin.ext heq
              rw [hp_eq] at hadj
              exact hadj.symm.reachable
            · have hrec := ih row'.2.2 (hd ▸ hlt) row' hrow' rfl (h1 ▸ hp)
              have hfin : (⟨row'.1, h1 ▸ hp⟩ : Fin n) = ⟨row.2.1, hp⟩ := Fin.ext h1
              rw [hfin] at hrec
              exact hrec.trans hadj.symm.reachable
        have hreach_term : ∀ t ∈ r0 :: R', ∀ ht : t < n,
            (SteinerTree.Graph (n, es, r0 :: R', B) T).Reachable ⟨r0, hr0Lt⟩ ⟨t, ht⟩ := by
          intro t htMem ht
          rcases htCover t htMem with rfl | ⟨row, hrow, rfl⟩
          · exact SimpleGraph.Reachable.refl _
          · exact hreach_row row.2.2 row hrow rfl ht
        refine ⟨T, hTsub, hTsum, hRLt, fun a ha haLt b hb hbLt => ?_⟩
        exact (hreach_term a ha haLt).symm.trans (hreach_term b hb hbLt)
  exact ⟨⟨⟨hnodup_es, fun e he => ⟨(hesValid e he).1, (hesValid e he).2.1,
      (hesValid e he).2.2.1, by have := (hesValid e he).2.2.2; omega⟩,
      huniq_es, hnodup_R, hRLt⟩, fun e he => (hesValid e he).2.2.2, hcomp, hnPos, hBPos⟩, hfeas⟩

private theorem complete {x : Bits} (h : steinerTreeComparabilityDec x = true) :
    ∃ w : Bits, w.length ≤ 250 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  classical
  dsimp only [steinerTreeComparabilityDec] at h
  cases hx : bitDecode (α := SteinerTreeInstance) x with
  | none => simp [hx] at h
  | some inst =>
    rcases inst with ⟨n, es, R, B⟩
    simp only [hx, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hnodup_es, hesValid, huniq_es, hnodup_R, hRLt⟩, hesW1, ⟨r, hstrict, hrAdj⟩,
        hnPos, hBPos⟩, ⟨T, hTsub, hTsum, _, hTreach⟩⟩ := h
    let L := x.length
    obtain ⟨pN, rERB, hx_eq, hpN, _⟩ :=
      Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
    have hnsize : n.size ≤ L + 1 := by
      have h1 := Cslib.Complexity.FramedCNF.length_normalizeNat_le pN
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj hpN,
        BinaryNatEncoding.length_encodeNat] at h1
      have h2 : pN.length ≤ L := by
        have := congrArg List.length hx_eq
        simp only [List.length_append, length_delimit] at this
        omega
      omega
    have hvsize : ∀ v < n, v.size ≤ L + 1 :=
      fun v hv => (Nat.size_le_size (Nat.le_of_lt hv)).trans hnsize
    have hesLen : es.length ≤ L :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    -- 1. Build `ori : List (ℕ × Bool)` giving one orientation bit per edge of `es`.
    let ori : List (ℕ × Bool) := (List.range es.length).map fun k =>
      if h : k < es.length then
        let e := es[k]
        let u : Fin n := ⟨e.1, (hesValid e (List.getElem_mem h)).1⟩
        let v : Fin n := ⟨e.2.1, (hesValid e (List.getElem_mem h)).2.1⟩
        (k, decide (r v u))
      else (k, false)
    have hlen_ori : es.length = ori.length := by simp [ori]
    have hmap_ori : ori.map Prod.fst = List.range es.length := by
      dsimp only [ori]
      rw [List.map_map]
      have hf : (Prod.fst ∘ fun k =>
          if h : k < es.length then
            let e := es[k]
            (k, decide (r ⟨e.2.1, (hesValid e (List.getElem_mem h)).2.1⟩
              ⟨e.1, (hesValid e (List.getElem_mem h)).1⟩))
          else (k, false)) = id := by
        funext k; dsimp only [Function.comp, id]; split_ifs <;> rfl
      rw [hf, List.map_id]
    have hpw_ori : (ori.map Prod.fst).Pairwise (· < ·) := by
      rw [hmap_ori]; exact List.pairwise_lt_range
    have hbd_ori : ∀ p ∈ ori, p.1 < es.length := by
      intro p hp
      have : p.1 ∈ List.range es.length := hmap_ori ▸ List.mem_map_of_mem hp
      exact List.mem_range.mp this
    have hori_spec : ∀ p ∈ ori,
        ∃ (hu : (arcSrc (es[p.1]!) p.2) < n) (hv : (arcDst (es[p.1]!) p.2) < n),
          r ⟨arcSrc (es[p.1]!) p.2, hu⟩ ⟨arcDst (es[p.1]!) p.2, hv⟩ := by
      intro p hp
      obtain ⟨k, hkMem, hEq⟩ := List.mem_map.mp hp
      have hk : k < es.length := List.mem_range.mp hkMem
      simp only [hk, ↓reduceDIte] at hEq
      subst hEq
      have heMem : es[k] ∈ es := List.getElem_mem hk
      obtain ⟨hu, hv, hne, _⟩ := hesValid es[k] heMem
      have hadj : (SteinerTree.Graph (n, es, R, B) es).Adj ⟨es[k].1, hu⟩ ⟨es[k].2.1, hv⟩ :=
        ⟨fun h => hne (congrArg Fin.val h), Or.inl (List.mem_map.mpr ⟨es[k], heMem, rfl⟩)⟩
      have hcomp := (hrAdj _ _).mp hadj
      by_cases hrvu : r ⟨es[k].2.1, hv⟩ ⟨es[k].1, hu⟩
      · exact ⟨by simpa [arcSrc, hk, hrvu] using hv, by simpa [arcDst, hk, hrvu] using hu,
          by simp [arcSrc, arcDst, hk, hrvu]⟩
      · have hruv : r ⟨es[k].1, hu⟩ ⟨es[k].2.1, hv⟩ := hcomp.resolve_right hrvu
        exact ⟨by simpa [arcSrc, hk, hrvu] using hu, by simpa [arcDst, hk, hrvu] using hv,
          by simpa [arcSrc, arcDst, hk, hrvu] using hruv⟩
    have hedge_dist : ∀ p ∈ ori, ∀ q ∈ ori, p.1 < q.1 →
        sameUndir (es[p.1]!) (es[q.1]!) = false := by
      intro p hp q hq hpq
      have h1 := hbd_ori p hp
      have h2 := hbd_ori q hq
      simp only [h1, h2, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some,
        sameUndir, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_contra hnot
      push Not at hnot
      have heq : es[p.1] = es[q.1] :=
        huniq_es _ (List.getElem_mem h1) _ (List.getElem_mem h2) (by tauto)
      have := (List.nodup_iff_injective_getElem.mp hnodup_es)
        (a₁ := ⟨p.1, h1⟩) (a₂ := ⟨q.1, h2⟩) heq
      simp only [Fin.mk.injEq] at this
      omega
    have htr_ori : ∀ p ∈ ori, ∀ q ∈ ori,
        arcDst (es[p.1]!) p.2 = arcSrc (es[q.1]!) q.2 →
          ∃ r' ∈ ori, arcSrc (es[r'.1]!) r'.2 = arcSrc (es[p.1]!) p.2 ∧
            arcDst (es[r'.1]!) r'.2 = arcDst (es[q.1]!) q.2 := by
      intro p hp q hq heq
      obtain ⟨ha, hb, hrab⟩ := hori_spec p hp
      obtain ⟨hb', hc, hrbc⟩ := hori_spec q hq
      have hfin : (⟨arcDst (es[p.1]!) p.2, hb⟩ : Fin n) = ⟨arcSrc (es[q.1]!) q.2, hb'⟩ :=
        Fin.ext heq
      rw [← hfin] at hrbc
      have hrac : r ⟨arcSrc (es[p.1]!) p.2, ha⟩ ⟨arcDst (es[q.1]!) q.2, hc⟩ :=
        hstrict.trans _ _ _ hrab hrbc
      have hadj : (SteinerTree.Graph (n, es, R, B) es).Adj
          ⟨arcSrc (es[p.1]!) p.2, ha⟩ ⟨arcDst (es[q.1]!) q.2, hc⟩ :=
        (hrAdj _ _).mpr (Or.inl hrac)
      have hnot_rev : ¬ r ⟨arcDst (es[q.1]!) q.2, hc⟩ ⟨arcSrc (es[p.1]!) p.2, ha⟩ :=
        fun hca => hstrict.irrefl _ (hstrict.trans _ _ _ hrac hca)
      rcases hadj.2 with hmem | hmem
      · obtain ⟨e, he, heq'⟩ := List.mem_map.mp hmem
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
        rcases Prod.mk.inj heq' with ⟨h1, h2⟩
        have hr_mem : (k, decide (r ⟨es[k].2.1, (hesValid es[k] (List.getElem_mem hk)).2.1⟩
            ⟨es[k].1, (hesValid es[k] (List.getElem_mem hk)).1⟩)) ∈ ori := by
          refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
          simp [hk]
        have hfalse : ¬ r ⟨es[k].2.1, (hesValid es[k] (List.getElem_mem hk)).2.1⟩
            ⟨es[k].1, (hesValid es[k] (List.getElem_mem hk)).1⟩ := by
          simpa [show (⟨es[k].1, _⟩ : Fin n) = ⟨arcSrc (es[p.1]!) p.2, ha⟩ from Fin.ext h1,
            show (⟨es[k].2.1, _⟩ : Fin n) = ⟨arcDst (es[q.1]!) q.2, hc⟩ from Fin.ext h2]
            using hnot_rev
        refine ⟨(k, false), by simpa [hfalse] using hr_mem, ?_, ?_⟩
        · simp [arcSrc, hk, h1]
        · simp [arcDst, hk, h2]
      · obtain ⟨e, he, heq'⟩ := List.mem_map.mp hmem
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
        rcases Prod.mk.inj heq' with ⟨h1, h2⟩
        have hr_mem : (k, decide (r ⟨es[k].2.1, (hesValid es[k] (List.getElem_mem hk)).2.1⟩
            ⟨es[k].1, (hesValid es[k] (List.getElem_mem hk)).1⟩)) ∈ ori := by
          refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
          simp [hk]
        have htrue : r ⟨es[k].2.1, (hesValid es[k] (List.getElem_mem hk)).2.1⟩
            ⟨es[k].1, (hesValid es[k] (List.getElem_mem hk)).1⟩ := by
          simpa [show (⟨es[k].1, _⟩ : Fin n) = ⟨arcDst (es[q.1]!) q.2, hc⟩ from Fin.ext h1,
            show (⟨es[k].2.1, _⟩ : Fin n) = ⟨arcSrc (es[p.1]!) p.2, ha⟩ from Fin.ext h2]
            using hrac
        refine ⟨(k, true), by simpa [htrue] using hr_mem, ?_, ?_⟩
        · simp [arcSrc, hk, h2]
        · simp [arcDst, hk, h1]
    -- 2. Build BFS spanning tree `tree : List TreeArc` when `R` is nonempty.
    have hTlenB : T.length ≤ B := by
      have hmap1 : T.map (fun e => e.2.2) = List.replicate T.length 1 :=
        List.eq_replicate_iff.mpr ⟨List.length_map .., fun w hw => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw; exact hesW1 e (hTsub.subset he)⟩
      rw [hmap1, List.sum_replicate, smul_eq_mul, mul_one] at hTsum
      exact hTsum
    have hTlenL : T.length ≤ L := hTsub.length_le.trans hesLen
    have htree_exists : ∃ tree : List TreeArc,
        tree.length ≤ L ∧
        (∀ row ∈ tree, row.1 < n ∧ row.2.1 < n ∧ row.2.2 ≤ L) ∧
        (R = [] ∨
          (tree.length ≤ B ∧
            (∀ row ∈ tree, 0 < row.2.2 ∧ isEdgeOf es row.1 row.2.1 = true) ∧
            (∀ row ∈ tree, row.2.1 = R[0]! ∨
              ∃ row' ∈ tree, row'.1 = row.2.1 ∧ row'.2.2 < row.2.2) ∧
            ∀ t ∈ R, t = R[0]! ∨ ∃ row ∈ tree, row.1 = t)) := by
      cases hR : R with
      | nil => exact ⟨[], by simp, by simp, Or.inl rfl⟩
      | cons r0 R' =>
        rw [hR] at hRLt hTreach
        let G := SteinerTree.Graph (n, es, r0 :: R', B) T
        have hr0Lt : r0 < n := hRLt r0 (List.mem_cons_self ..)
        let r0F : Fin n := ⟨r0, hr0Lt⟩
        let C : Finset (Fin n) := Finset.univ.filter (G.Reachable r0F)
        let C' : Finset (Fin n) := C.erase r0F
        have hpar : ∀ v ∈ C', ∃ u : Fin n, u ∈ C ∧ G.Adj v u ∧ G.dist r0F u + 1 = G.dist r0F v := by
          intro v hv
          obtain ⟨hne, hvC⟩ := Finset.mem_erase.mp hv
          have hreach : G.Reachable r0F v := (Finset.mem_filter.mp hvC).2
          obtain ⟨p, hplen⟩ := hreach.exists_walk_length_eq_dist
          cases hpr : p.reverse with
          | nil => exact (hne rfl).elim
          | @cons _ u _ hvu q =>
            have huReach : G.Reachable r0F u := ⟨q.reverse⟩
            have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huReach⟩
            have hqlen : q.length + 1 = G.dist r0F v := by
              have := congrArg SimpleGraph.Walk.length hpr
              simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
              omega
            have hdu_le : G.dist r0F u ≤ q.length := by
              simpa [SimpleGraph.Walk.length_reverse] using G.dist_le q.reverse
            have hdv_le : G.dist r0F v ≤ G.dist r0F u + 1 := by
              obtain ⟨qu, hqulen⟩ := huReach.exists_walk_length_eq_dist
              have h1 := G.dist_le (qu.concat hvu.symm)
              rw [SimpleGraph.Walk.length_concat, hqulen] at h1
              exact h1
            exact ⟨u, huC, hvu, by omega⟩
        let par : {v // v ∈ C'} → Fin n := fun ⟨v, hv⟩ => (hpar v hv).choose
        -- Injectivity of `v ↦ s(v.val, (par v).val)` into `T` gives `C'.card ≤ T.length`.
        have hC'card : C'.card ≤ T.length := by
          let edgeOf : {v // v ∈ C'} → Sym2 ℕ := fun p => s(p.1.val, (par p).val)
          have hinj : Function.Injective edgeOf := by
            intro ⟨v1, hv1⟩ ⟨v2, hv2⟩ hEq
            have hp1 := (hpar v1 hv1).choose_spec
            have hp2 := (hpar v2 hv2).choose_spec
            change s(v1.val, (hpar v1 hv1).choose.val) = s(v2.val, (hpar v2 hv2).choose.val) at hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact Subtype.ext (Fin.ext h1)
            · have hv1u2 : v1 = (hpar v2 hv2).choose := Fin.ext h1
              have hv2u1 : (hpar v1 hv1).choose = v2 := Fin.ext h2
              rw [← hv1u2] at hp2
              rw [hv2u1] at hp1
              omega
          have hsub : (C'.attach.image edgeOf) ⊆ (T.map fun e => s(e.1, e.2.1)).toFinset := by
            intro s hs
            obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.mp hs
            have hadj : G.Adj v (hpar v hv).choose := (hpar v hv).choose_spec.2.1
            rw [List.mem_toFinset, List.mem_map]
            rcases hadj.2 with hmem | hmem
            · obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
              rcases Prod.mk.inj heq with ⟨h1, h2⟩
              refine ⟨e, he, ?_⟩
              change s(e.1, e.2.1) = s(v.val, (hpar v hv).choose.val)
              rw [h1, h2]
            · obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
              rcases Prod.mk.inj heq with ⟨h1, h2⟩
              refine ⟨e, he, ?_⟩
              change s(e.1, e.2.1) = s(v.val, (hpar v hv).choose.val)
              rw [h1, h2, Sym2.eq_swap]
          have hc1 := Finset.card_image_of_injective C'.attach hinj
          rw [Finset.card_attach] at hc1
          have hc2 := Finset.card_le_card hsub
          have hc3 := List.toFinset_card_le (T.map fun e => s(e.1, e.2.1))
          rw [List.length_map] at hc3
          omega
        have hdist_le : ∀ v ∈ C', G.dist r0F v ≤ T.length := by
          intro v hv
          have hreach : G.Reachable r0F v := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
          obtain ⟨p, hplen⟩ := hreach.exists_walk_length_eq_dist
          let q := p.bypass
          have hqlen : q.length = G.dist r0F v := by
            have h1 : G.dist r0F v ≤ q.length := G.dist_le q
            have h2 : q.length ≤ p.length := p.length_bypass_le_length
            omega
          have hsub : q.support.toFinset ⊆ C := fun w hw => by
            have hw' := List.mem_toFinset.mp hw
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q.takeUntil w hw'⟩⟩
          have h1 : q.support.toFinset.card = q.length + 1 := by
            rw [List.toFinset_card_of_nodup p.bypass_isPath.support_nodup, q.length_support]
          have h2 : C.card = C'.card + 1 := by
            have hr0C : r0F ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩
            exact (Finset.card_erase_add_one hr0C).symm
          have h3 := Finset.card_le_card hsub
          omega
        let tree : List TreeArc := C'.attach.toList.map fun p =>
          (p.1.val, (par p).val, G.dist r0F p.1)
        refine ⟨tree, ?_, ?_, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
        · simp only [tree, List.length_map, Finset.length_toList, Finset.card_attach]
          omega
        · intro row hrow
          obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp hrow
          exact ⟨v.isLt, (par ⟨v, hv⟩).isLt, (hdist_le v hv).trans hTlenL⟩
        · simp only [tree, List.length_map, Finset.length_toList, Finset.card_attach]
          omega
        · intro row hrow
          obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp hrow
          have hp := (hpar v hv).choose_spec
          have hpos : 0 < G.dist r0F v := by have := hp.2.2; omega
          refine ⟨hpos, ?_⟩
          simp only [isEdgeOf, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq]
          rcases hp.2.1.2 with hmem | hmem
          · obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
            rcases Prod.mk.inj heq with ⟨h1, h2⟩
            exact ⟨e, hTsub.subset he, Or.inl ⟨h1, h2⟩⟩
          · obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
            rcases Prod.mk.inj heq with ⟨h1, h2⟩
            exact ⟨e, hTsub.subset he, Or.inr ⟨h1, h2⟩⟩
        · intro row hrow
          obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp hrow
          simp only [List.getElem!_cons_zero]
          let u := (hpar v hv).choose
          have hp := (hpar v hv).choose_spec
          by_cases hur0 : u = r0F
          · exact Or.inl (congrArg Fin.val hur0)
          · right
            have huC' : u ∈ C' := Finset.mem_erase.mpr ⟨hur0, hp.1⟩
            have hstep : G.dist r0F u + 1 = G.dist r0F v := hp.2.2
            refine ⟨(u.val, (par ⟨u, huC'⟩).val, G.dist r0F u), ?_, rfl, by dsimp; omega⟩
            exact List.mem_map.mpr ⟨⟨u, huC'⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
        · intro t htMem
          simp only [List.getElem!_cons_zero]
          by_cases htr0 : t = r0
          · exact Or.inl htr0
          · right
            have htLt : t < n := hRLt t htMem
            have htReach : G.Reachable r0F ⟨t, htLt⟩ :=
              hTreach r0 (List.mem_cons_self ..) hr0Lt t htMem htLt
            have htC' : (⟨t, htLt⟩ : Fin n) ∈ C' :=
              Finset.mem_erase.mpr ⟨fun h => htr0 (congrArg Fin.val h),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, htReach⟩⟩
            refine ⟨(t, (par ⟨⟨t, htLt⟩, htC'⟩).val, G.dist r0F ⟨t, htLt⟩), ?_, rfl⟩
            exact List.mem_map.mpr
              ⟨⟨⟨t, htLt⟩, htC'⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    obtain ⟨tree, htree_lenL, htree_bd, htree_ok⟩ := htree_exists
    -- 3. Package certificate and bound its bit-length quadratically.
    let cert : Cert := ((es.length, ori), tree)
    refine ⟨bitEncode cert, ?_, ?_⟩
    · have hlen_mE : (bitEncode es.length).length ≤ L := by
        rw [BinaryNatEncoding.length_bitEncode]
        exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hesLen
      have hlen_ori_bits : (bitEncode ori).length ≤ L * (4 * L + 5) := by
        have h1 := length_encode_list_le ori (B := 2 * L + 2) fun p hp => by
          have hk : p.1.size ≤ L :=
            (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((Nat.le_of_lt (hbd_ori p hp)).trans hesLen)
          change (delimit (bitEncode p.1) ++ bitEncode p.2).length ≤ _
          have hbLen : (bitEncode p.2).length = 1 := by cases p.2 <;> rfl
          simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, hbLen]
          omega
        calc (bitEncode ori).length
          _ ≤ ori.length * (2 * (2 * L + 2) + 1) := h1
          _ = ori.length * (4 * L + 5) := by ring
          _ ≤ L * (4 * L + 5) := Nat.mul_le_mul_right _ (by omega)
      have hlen_tree_bits : (bitEncode tree).length ≤ L * (10 * L + 13) := by
        have h1 := length_encode_list_le tree (B := 5 * L + 6) fun row hrow => by
          obtain ⟨hc, hp, hd⟩ := htree_bd row hrow
          have hcs := hvsize row.1 hc
          have hps := hvsize row.2.1 hp
          have hds : row.2.2.size ≤ L := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hd
          change (delimit (bitEncode row.1) ++
            (delimit (bitEncode row.2.1) ++ bitEncode row.2.2)).length ≤ _
          simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
          omega
        calc (bitEncode tree).length
          _ ≤ tree.length * (2 * (5 * L + 6) + 1) := h1
          _ = tree.length * (10 * L + 13) := by ring
          _ ≤ L * (10 * L + 13) := Nat.mul_le_mul_right _ htree_lenL
      have htot : (bitEncode cert).length =
          4 * (bitEncode es.length).length + 2 * (bitEncode ori).length +
            (bitEncode tree).length + 3 := by
        change (delimit (delimit (bitEncode es.length) ++ bitEncode ori) ++
          bitEncode tree).length = _
        simp only [List.length_append, length_delimit]
        omega
      rw [htot]
      nlinarith only [hlen_mE, hlen_ori_bits, hlen_tree_bits]
    · exact (verify_decoded_iff hx (bitDecode_bitEncode cert)).mpr
        ⟨⟨hnPos, hBPos, fun e he => ⟨(hesValid e he).1, (hesValid e he).2.1,
            (hesValid e he).2.2.1, hesW1 e he⟩, hRLt⟩,
          ⟨rfl, hlen_ori, hpw_ori, hbd_ori⟩,
          hnodup_R, hedge_dist, htr_ori, htree_ok⟩

/-- **STEINER TREE IN GRAPHS (unit weights) on comparability graphs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem steinerTreeComparability_mem_NP :
    steinerTreeComparabilityDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 250 * (Polynomial.X + Polynomial.C 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X]
  exact ⟨fun h => complete h, fun ⟨_, _, hv⟩ => sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability
