/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetComparabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.Finset.Sort

/-!
# FEEDBACK VERTEX SET on comparability graphs belongs to NP

This module proves `feedbackVertexSetComparability_mem_NP`, establishing that
`feedbackVertexSetComparabilityDec` belongs to `Cslib.Complexity.NP`. The verifier and proof are
derived here.

## References

- [Garey and Johnson, *Computers and Intractability* (problem GT7)][garey1979computers]
  (not read; unverified): cited for problem `[GT7]` FEEDBACK VERTEX SET.
- [A. Brandstädt, S. Brito, S. Klein, L. T. Nogueira and F. Protti, *Cycle transversals in perfect
  graphs and cographs*][brandstadt2013cycle] (not read; unverified): cited for NP-hardness of
  cycle transversals on bipartite graphs of maximum degree four, which are comparability graphs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetComparability

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability BinaryNatEncoding
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
open MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphSandwich (IsComparabilityGraph)
open MetaMathlibExt.Complexity.NPComplete.ClosureCertificatesRaw
  (natMemRaw natMemRaw_eq polyNatMemRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

-- Encoding and certificate format: an instance `(n, es, K)` and a certificate `(dir, del, peel)`
-- use the repository's canonical `MetaMathlibExt.BitstringEncoding`, where `dir` lists a
-- transitive orientation of `es` in strictly increasing lexicographic order, `del` lists at most
-- `K` deleted vertices below `n`, and `peel` records `(v, t, p)` triples (vertex, elimination
-- rank, unique later neighbor) for the surviving edge endpoints.
private abbrev Bits := List Bool
private abbrev PeelRow := ℕ × ℕ × ℕ
private abbrev Cert := List (ℕ × ℕ) × List ℕ × List PeelRow

/-! ### Decoded predicates -/

private def arcLt (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 < b.2))

private def memPair (xs : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  xs.any fun e => decide (e.1 = u) && decide (e.2 = v)

/-! ### Executable bitstring verifier -/

private def ltB (a b : Bits) : Bool := decide (decodeNat a < decodeNat b)

private def eqB (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)

private def arcLtB (p q : Bits) : Bool :=
  ltB (firstFrame p) (firstFrame q) ||
    (eqB (firstFrame p) (firstFrame q) && ltB (afterFrame p) (afterFrame q))

private def memPairB (xsB uB vB : Bits) : Bool :=
  anyF (fun uv e => eqB (firstFrame uv) (firstFrame e) &&
    eqB (afterFrame uv) (afterFrame e)) (delimit uB ++ vB) xsB

private def decodeCheck (s : Bits) : Bool :=
  (bitDecode (α := FeedbackVertexSetInstance) (firstFrame s)).isSome &&
    (bitDecode (α := Cert) (afterFrame s)).isSome

private def simpleEdgesCheck (s : Bits) : Bool :=
  let x := firstFrame s
  let nB := firstFrame x
  let esB := firstFrame (afterFrame x)
  allF (fun ne e =>
    ltB (firstFrame e) (firstFrame ne) &&
    ltB (afterFrame e) (firstFrame ne) &&
    !eqB (firstFrame e) (afterFrame e) &&
    !memPairB (afterFrame ne) (afterFrame e) (firstFrame e))
    (delimit nB ++ esB) esB

private def dirCheck (s : Bits) : Bool :=
  let x := firstFrame s
  let w := afterFrame s
  let nB := firstFrame x
  let esB := firstFrame (afterFrame x)
  let dirB := firstFrame w
  all2 (fun _ _ _ => true) [] esB dirB &&
    (dirB.isEmpty ||
      all2 (fun _ p q => arcLtB p q) [] dirB
        (afterFrame dirB ++ delimit (delimit nB ++ nB))) &&
    allF (fun ed a =>
      (memPairB (firstFrame ed) (firstFrame a) (afterFrame a) ||
        memPairB (firstFrame ed) (afterFrame a) (firstFrame a)) &&
      !memPairB (afterFrame ed) (afterFrame a) (firstFrame a))
      (delimit esB ++ dirB) dirB &&
    allF (fun dB a =>
      allF (fun da b =>
        !eqB (afterFrame (afterFrame da)) (firstFrame b) ||
          memPairB (firstFrame da) (firstFrame (afterFrame da)) (afterFrame b))
        (delimit dB ++ a) dB)
      dirB dirB

private def delCheck (s : Bits) : Bool :=
  let x := firstFrame s
  let w := afterFrame s
  let nB := firstFrame x
  let kB := afterFrame (afterFrame x)
  let delB := firstFrame (afterFrame w)
  !frameLt kB delB && allF (fun nB' v => ltB v nB') nB delB

private def peelConsistentCheck (s : Bits) : Bool :=
  let peelB := afterFrame (afterFrame (afterFrame s))
  allF (fun pB r1 =>
    allF (fun r1' r2 =>
      !eqB (firstFrame r1') (firstFrame r2) ||
        (eqB (firstFrame (afterFrame r1')) (firstFrame (afterFrame r2)) &&
          eqB (afterFrame (afterFrame r1')) (afterFrame (afterFrame r2))))
      r1 pB)
    peelB peelB

private def peelEdgeCoveredB (peelB eB : Bits) : Bool :=
  let uB := firstFrame eB
  let vB := afterFrame eB
  anyF (fun pe r1 =>
    eqB (firstFrame (afterFrame pe)) (firstFrame r1) &&
      anyF (fun er1 r2 =>
        let e' := firstFrame er1
        let r1' := afterFrame er1
        let u' := firstFrame e'
        let v' := afterFrame e'
        let t1 := firstFrame (afterFrame r1')
        let p1 := afterFrame (afterFrame r1')
        let t2 := firstFrame (afterFrame r2)
        let p2 := afterFrame (afterFrame r2)
        eqB v' (firstFrame r2) &&
          ((eqB p1 v' && ltB t1 t2) || (eqB p2 u' && ltB t2 t1)))
        (delimit (afterFrame pe) ++ r1) (firstFrame pe))
    (delimit peelB ++ (delimit uB ++ vB)) peelB

private def forestCheck (s : Bits) : Bool :=
  let x := firstFrame s
  let w := afterFrame s
  let esB := firstFrame (afterFrame x)
  let delB := firstFrame (afterFrame w)
  let peelB := afterFrame (afterFrame w)
  allF (fun dp e =>
    natMemRaw (firstFrame dp) (firstFrame e) ||
      natMemRaw (firstFrame dp) (afterFrame e) ||
      peelEdgeCoveredB (afterFrame dp) e)
    (delimit delB ++ peelB) esB

private def verifyRaw (s : Bits) : Bool :=
  decodeCheck s && simpleEdgesCheck s && dirCheck s &&
    delCheck s && peelConsistentCheck s && forestCheck s

private def verify (p : Bits × Bits) : Bool :=
  verifyRaw (delimit p.1 ++ p.2)

/-! ### Polynomial-time computability of the verifier -/

private theorem polyArcLt {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => arcLtB (p s) (q s) :=
  IsPolyTime.combine Bool.or
    (polyNatLt (hp.comp polyFirstFrame) (hq.comp polyFirstFrame))
    (IsPolyTime.combine Bool.and
      (polyNatEq (hp.comp polyFirstFrame) (hq.comp polyFirstFrame))
      (polyNatLt (hp.comp polyAfterFrame) (hq.comp polyAfterFrame)))

private theorem polyMemPair {xs u v : Bits → Bits}
    (hxs : IsPolyTime xs) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => memPairB (xs s) (u s) (v s) :=
  polyAnyF
    (P := fun uv e => eqB (firstFrame uv) (firstFrame e) && eqB (afterFrame uv) (afterFrame e))
    (IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)))
    (polyPack hu hv) hxs

private theorem polyDecodeCheck : IsPolyTime decodeCheck := by
  have hPair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hInst : PolyDecodable FeedbackVertexSetInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hPair) polyDecodable_nat)
  have hRow : PolyDecodable PeelRow := polyDecodable_prod polyDecodable_nat hPair
  have hCert : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list hPair)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list hRow))
  exact IsPolyTime.combine Bool.and (hInst _ polyFirstFrame) (hCert _ polyAfterFrame)

private theorem polySimpleEdgesCheck : IsPolyTime simpleEdgesCheck := by
  have hn := polyFirstFrame.comp polyFirstFrame
  have hes := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hbody : IsPolyTime fun s =>
      ltB (firstFrame (afterFrame s)) (firstFrame (firstFrame s)) &&
      ltB (afterFrame (afterFrame s)) (firstFrame (firstFrame s)) &&
      !eqB (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) &&
      !memPairB (afterFrame (firstFrame s)) (afterFrame (afterFrame s))
        (firstFrame (afterFrame s)) :=
    IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and
          (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyFirstFrame))
          (polyNatLt (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyFirstFrame)))
        (polyNotB (polyNatEq (polyAfterFrame.comp polyFirstFrame)
          (polyAfterFrame.comp polyAfterFrame))))
      (polyNotB (polyMemPair (polyFirstFrame.comp polyAfterFrame)
        (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)))
  exact polyAllF
    (P := fun ne e =>
      ltB (firstFrame e) (firstFrame ne) &&
      ltB (afterFrame e) (firstFrame ne) &&
      !eqB (firstFrame e) (afterFrame e) &&
      !memPairB (afterFrame ne) (afterFrame e) (firstFrame e))
    hbody (polyPack hn hes) hes

private theorem polyDirCheck : IsPolyTime dirCheck := by
  have hn := polyFirstFrame.comp polyFirstFrame
  have hes := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hdir := polyAfterFrame.comp polyFirstFrame
  have hlen : IsPolyTime fun s => all2 (fun _ _ _ => true) []
      (firstFrame (afterFrame (firstFrame s))) (firstFrame (afterFrame s)) :=
    polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) hes hdir
  have hsent := polyAppend (hdir.comp polyAfterFrame) ((polyPack hn hn).comp polyDelimit)
  have hlt : IsPolyTime fun s => arcLtB (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyArcLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  have hinc := IsPolyTime.combine Bool.or (hdir.comp polyIsEmpty)
    (polyAll2 (P := fun _ p q => arcLtB p q) hlt (polyConst []) hdir hsent)
  have hsubBody : IsPolyTime fun s =>
      (memPairB (firstFrame (firstFrame s)) (firstFrame (afterFrame s))
          (afterFrame (afterFrame s)) ||
        memPairB (firstFrame (firstFrame s)) (afterFrame (afterFrame s))
          (firstFrame (afterFrame s))) &&
      !memPairB (afterFrame (firstFrame s)) (afterFrame (afterFrame s))
        (firstFrame (afterFrame s)) :=
    IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.or
        (polyMemPair (polyFirstFrame.comp polyFirstFrame)
          (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
        (polyMemPair (polyFirstFrame.comp polyFirstFrame)
          (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)))
      (polyNotB (polyMemPair (polyFirstFrame.comp polyAfterFrame)
        (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)))
  have hsub := polyAllF
    (P := fun ed a =>
      (memPairB (firstFrame ed) (firstFrame a) (afterFrame a) ||
        memPairB (firstFrame ed) (afterFrame a) (firstFrame a)) &&
      !memPairB (afterFrame ed) (afterFrame a) (firstFrame a))
    hsubBody (polyPack hes hdir) hdir
  have htrInner : IsPolyTime fun s =>
      !eqB (afterFrame (afterFrame (firstFrame s))) (firstFrame (afterFrame s)) ||
        memPairB (firstFrame (firstFrame s)) (firstFrame (afterFrame (firstFrame s)))
          (afterFrame (afterFrame s)) :=
    IsPolyTime.combine Bool.or
      (polyNotB (polyNatEq ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame)
        (polyAfterFrame.comp polyFirstFrame)))
      (polyMemPair (polyFirstFrame.comp polyFirstFrame)
        ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
        (polyAfterFrame.comp polyAfterFrame))
  have htr := polyAllF
    (P := fun dB a =>
      allF (fun da b =>
        !eqB (afterFrame (afterFrame da)) (firstFrame b) ||
          memPairB (firstFrame da) (firstFrame (afterFrame da)) (afterFrame b))
        (delimit dB ++ a) dB)
    (polyAllF
      (P := fun da b =>
        !eqB (afterFrame (afterFrame da)) (firstFrame b) ||
          memPairB (firstFrame da) (firstFrame (afterFrame da)) (afterFrame b))
      htrInner (polyPack polyFirstFrame polyAfterFrame) polyFirstFrame)
    hdir hdir
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and hlen hinc) hsub) htr

private theorem polyDelCheck : IsPolyTime delCheck := by
  have hn := polyFirstFrame.comp polyFirstFrame
  have hk := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have hdel := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  exact IsPolyTime.combine Bool.and
    (polyNotB (polyFrameLt hk hdel))
    (polyAllF (P := fun nB' v => ltB v nB') (polyNatLt polyAfterFrame polyFirstFrame) hn hdel)

private theorem polyPeelConsistentCheck : IsPolyTime peelConsistentCheck := by
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hinner : IsPolyTime fun s =>
      !eqB (firstFrame (firstFrame s)) (firstFrame (afterFrame s)) ||
        (eqB (firstFrame (afterFrame (firstFrame s))) (firstFrame (afterFrame (afterFrame s))) &&
          eqB (afterFrame (afterFrame (firstFrame s))) (afterFrame (afterFrame (afterFrame s)))) :=
    IsPolyTime.combine Bool.or
      (polyNotB (polyNatEq (polyFirstFrame.comp polyFirstFrame)
        (polyAfterFrame.comp polyFirstFrame)))
      (IsPolyTime.combine Bool.and
        (polyNatEq ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
          ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame))
        (polyNatEq ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame)
          ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)))
  exact polyAllF
    (P := fun pB r1 =>
      allF (fun r1' r2 =>
        !eqB (firstFrame r1') (firstFrame r2) ||
          (eqB (firstFrame (afterFrame r1')) (firstFrame (afterFrame r2)) &&
            eqB (afterFrame (afterFrame r1')) (afterFrame (afterFrame r2))))
        r1 pB)
    (polyAllF
      (P := fun r1' r2 =>
        !eqB (firstFrame r1') (firstFrame r2) ||
          (eqB (firstFrame (afterFrame r1')) (firstFrame (afterFrame r2)) &&
            eqB (afterFrame (afterFrame r1')) (afterFrame (afterFrame r2))))
      hinner polyAfterFrame polyFirstFrame)
    hp hp

private theorem polyPeelEdgeCovered {peelB eB : Bits → Bits}
    (hp : IsPolyTime peelB) (he : IsPolyTime eB) :
    IsPolyTime fun s => peelEdgeCoveredB (peelB s) (eB s) := by
  have hinner : IsPolyTime fun s =>
      eqB (afterFrame (firstFrame (firstFrame s))) (firstFrame (afterFrame s)) &&
        ((eqB (afterFrame (afterFrame (afterFrame (firstFrame s))))
            (afterFrame (firstFrame (firstFrame s))) &&
          ltB (firstFrame (afterFrame (afterFrame (firstFrame s))))
            (firstFrame (afterFrame (afterFrame s)))) ||
         (eqB (afterFrame (afterFrame (afterFrame s)))
            (firstFrame (firstFrame (firstFrame s))) &&
          ltB (firstFrame (afterFrame (afterFrame s)))
            (firstFrame (afterFrame (afterFrame (firstFrame s)))))) := by
    have he' := polyFirstFrame.comp polyFirstFrame
    have hr1' := polyFirstFrame.comp polyAfterFrame
    have hr2 := polyAfterFrame
    have hu' := he'.comp polyFirstFrame
    have hv' := he'.comp polyAfterFrame
    have ht1 := (hr1'.comp polyAfterFrame).comp polyFirstFrame
    have hp1 := (hr1'.comp polyAfterFrame).comp polyAfterFrame
    have ht2 := (hr2.comp polyAfterFrame).comp polyFirstFrame
    have hp2 := (hr2.comp polyAfterFrame).comp polyAfterFrame
    exact IsPolyTime.combine Bool.and
      (polyNatEq hv' (hr2.comp polyFirstFrame))
      (IsPolyTime.combine Bool.or
        (IsPolyTime.combine Bool.and (polyNatEq hp1 hv') (polyNatLt ht1 ht2))
        (IsPolyTime.combine Bool.and (polyNatEq hp2 hu') (polyNatLt ht2 ht1)))
  have hmid : IsPolyTime fun s =>
      eqB (firstFrame (afterFrame (firstFrame s))) (firstFrame (afterFrame s)) &&
        anyF (fun er1 r2 =>
          let e' := firstFrame er1
          let r1' := afterFrame er1
          let u' := firstFrame e'
          let v' := afterFrame e'
          let t1 := firstFrame (afterFrame r1')
          let p1 := afterFrame (afterFrame r1')
          let t2 := firstFrame (afterFrame r2)
          let p2 := afterFrame (afterFrame r2)
          eqB v' (firstFrame r2) &&
            ((eqB p1 v' && ltB t1 t2) || (eqB p2 u' && ltB t2 t1)))
          (delimit (afterFrame (firstFrame s)) ++ afterFrame s)
          (firstFrame (firstFrame s)) :=
    IsPolyTime.combine Bool.and
      (polyNatEq ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
        (polyAfterFrame.comp polyFirstFrame))
      (polyAnyF
        (P := fun er1 r2 =>
          let e' := firstFrame er1
          let r1' := afterFrame er1
          let u' := firstFrame e'
          let v' := afterFrame e'
          let t1 := firstFrame (afterFrame r1')
          let p1 := afterFrame (afterFrame r1')
          let t2 := firstFrame (afterFrame r2)
          let p2 := afterFrame (afterFrame r2)
          eqB v' (firstFrame r2) &&
            ((eqB p1 v' && ltB t1 t2) || (eqB p2 u' && ltB t2 t1)))
        hinner
        (polyPack (polyFirstFrame.comp polyAfterFrame) polyAfterFrame)
        (polyFirstFrame.comp polyFirstFrame))
  exact polyAnyF
    (P := fun pe r1 =>
      eqB (firstFrame (afterFrame pe)) (firstFrame r1) &&
        anyF (fun er1 r2 =>
          let e' := firstFrame er1
          let r1' := afterFrame er1
          let u' := firstFrame e'
          let v' := afterFrame e'
          let t1 := firstFrame (afterFrame r1')
          let p1 := afterFrame (afterFrame r1')
          let t2 := firstFrame (afterFrame r2)
          let p2 := afterFrame (afterFrame r2)
          eqB v' (firstFrame r2) &&
            ((eqB p1 v' && ltB t1 t2) || (eqB p2 u' && ltB t2 t1)))
          (delimit (afterFrame pe) ++ r1) (firstFrame pe))
    hmid (polyPack hp (polyPack (he.comp polyFirstFrame) (he.comp polyAfterFrame))) hp

private theorem polyForestCheck : IsPolyTime forestCheck := by
  have hes := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hdel := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hpeel := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hbody : IsPolyTime fun s =>
      natMemRaw (firstFrame (firstFrame s)) (firstFrame (afterFrame s)) ||
        natMemRaw (firstFrame (firstFrame s)) (afterFrame (afterFrame s)) ||
        peelEdgeCoveredB (afterFrame (firstFrame s)) (afterFrame s) :=
    IsPolyTime.combine Bool.or
      (IsPolyTime.combine Bool.or
        (polyNatMemRaw (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
        (polyNatMemRaw (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)))
      (polyPeelEdgeCovered (polyFirstFrame.comp polyAfterFrame) polyAfterFrame)
  exact polyAllF
    (P := fun dp e =>
      natMemRaw (firstFrame dp) (firstFrame e) ||
        natMemRaw (firstFrame dp) (afterFrame e) ||
        peelEdgeCoveredB (afterFrame dp) e)
    hbody (polyPack hdel hpeel) hes

private theorem polyVerifyRaw : IsPolyTime verifyRaw :=
  IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and
          (IsPolyTime.combine Bool.and polyDecodeCheck polySimpleEdgesCheck)
          polyDirCheck)
        polyDelCheck)
      polyPeelConsistentCheck)
    polyForestCheck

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

private theorem decode_pair_join {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {s t : Bits} {a : α} {b : β} (hs : bitDecode s = some a) (ht : bitDecode t = some b) :
    bitDecode (α := α × β) (delimit s ++ t) = some (a, b) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp [hs, ht]

private theorem list_isEmpty_of_decode {α : Type} [BitstringEncoding α] {s : Bits} {as : List α}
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

private theorem decode_tail_sentinel {α : Type} [BitstringEncoding α]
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

private theorem pairwise_zip_sentinel {α : Type} {R : α → α → Prop} [DecidableRel R]
    (htrans : ∀ {a b c}, R a b → R b c → R a c) {a : α} {as : List α} {z : α} :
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

private theorem memPairB_eq {xsB uB vB : Bits} {xs : List (ℕ × ℕ)} {u v : ℕ}
    (hxs : bitDecode xsB = some xs) (hu : bitDecode uB = some u) (hv : bitDecode vB = some v) :
    memPairB xsB uB vB = memPair xs u v := by
  unfold memPairB memPair
  rw [anyF_decode hxs (Q := fun e => decide (e.1 = u) && decide (e.2 = v))]
  intro eB e he
  obtain ⟨he1, he2⟩ := decode_pair_fields he
  simp [eqB, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu, Option.some.inj hv,
    Option.some.inj he1, Option.some.inj he2, eq_comm]

private theorem memPair_eq_true {xs : List (ℕ × ℕ)} {u v : ℕ} :
    memPair xs u v = true ↔ (u, v) ∈ xs := by
  simp [memPair]

private theorem peelEdgeCoveredB_eq {peelB eB : Bits} {peel : List PeelRow} {e : ℕ × ℕ}
    (hp : bitDecode peelB = some peel) (he : bitDecode eB = some e) :
    peelEdgeCoveredB peelB eB =
      peel.any (fun r1 =>
        decide (e.1 = r1.1) &&
          peel.any (fun r2 =>
            decide (e.2 = r2.1) &&
              ((decide (r1.2.2 = e.2) && decide (r1.2.1 < r2.2.1)) ||
               (decide (r2.2.2 = e.1) && decide (r2.2.1 < r1.2.1))))) := by
  obtain ⟨he1, he2⟩ := decode_pair_fields he
  dsimp only [peelEdgeCoveredB]
  rw [anyF_decode hp]
  intro r1B r1 hr1
  obtain ⟨hr1v, hr1tp⟩ := decode_pair_fields hr1
  obtain ⟨hr1t, hr1p⟩ := decode_pair_fields hr1tp
  rw [firstFrame_delimit, afterFrame_delimit, firstFrame_delimit]
  congr 1
  · simp [eqB, Option.some.inj he1, Option.some.inj hr1v]
  · rw [anyF_decode hp]
    intro r2B r2 hr2
    obtain ⟨hr2v, hr2tp⟩ := decode_pair_fields hr2
    obtain ⟨hr2t, hr2p⟩ := decode_pair_fields hr2tp
    simp [eqB, ltB, firstFrame_delimit, afterFrame_delimit,
      Option.some.inj he1, Option.some.inj he2, Option.some.inj hr1t, Option.some.inj hr1p,
      Option.some.inj hr2v, Option.some.inj hr2t, Option.some.inj hr2p]

private theorem verify_decoded_iff {x w : Bits} {n K : ℕ} {es dir : List (ℕ × ℕ)}
    {del : List ℕ} {peel : List PeelRow}
    (hx : bitDecode (α := FeedbackVertexSetInstance) x = some (n, es, K))
    (hw : bitDecode (α := Cert) w = some (dir, del, peel)) :
    verify (x, w) = true ↔
      (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) ∧
      (es.length = dir.length ∧
        dir.Pairwise (fun a b => arcLt a b = true) ∧
        (∀ a ∈ dir, arcLt a (n, n) = true) ∧
        (∀ a ∈ dir, ((a.1, a.2) ∈ es ∨ (a.2, a.1) ∈ es) ∧ (a.2, a.1) ∉ dir) ∧
        ∀ a ∈ dir, ∀ b ∈ dir, a.2 = b.1 → (a.1, b.2) ∈ dir) ∧
      (del.length ≤ K ∧ ∀ v ∈ del, v < n) ∧
      (∀ r1 ∈ peel, ∀ r2 ∈ peel, r1.1 = r2.1 → r1.2.1 = r2.2.1 ∧ r1.2.2 = r2.2.2) ∧
      (∀ e ∈ es, e.1 ∈ del ∨ e.2 ∈ del ∨
        ∃ r1 ∈ peel, ∃ r2 ∈ peel, r1.1 = e.1 ∧ r2.1 = e.2 ∧
          ((r1.2.2 = e.2 ∧ r1.2.1 < r2.2.1) ∨ (r2.2.2 = e.1 ∧ r2.2.1 < r1.2.1))) := by
  have h1 : firstFrame (delimit x ++ w) = x := firstFrame_delimit x w
  have h2 : afterFrame (delimit x ++ w) = w := afterFrame_delimit x w
  obtain ⟨hnB, hesK⟩ := decode_pair_fields hx
  obtain ⟨hesB, hkB⟩ := decode_pair_fields hesK
  obtain ⟨hdirB, hdelPeel⟩ := decode_pair_fields hw
  obtain ⟨hdelB, hpeelB⟩ := decode_pair_fields hdelPeel
  have hdec : decodeCheck (delimit x ++ w) = true := by simp [decodeCheck, h1, h2, hx, hw]
  have hsimp_iff : simpleEdgesCheck (delimit x ++ w) = true ↔
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
    dsimp only [simpleEdgesCheck]
    rw [h1, allF_decode hesB (Q := fun e =>
      decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) && !memPair es e.2 e.1)]
    · simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, Bool.eq_false_iff, ne_eq, memPair_eq_true]
      exact ⟨fun h e he => let ⟨⟨⟨a, b⟩, c⟩, d⟩ := h e he; ⟨a, b, c, d⟩,
        fun h e he => let ⟨a, b, c, d⟩ := h e he; ⟨⟨⟨a, b⟩, c⟩, d⟩⟩
    · intro eB e he
      obtain ⟨he1, he2⟩ := decode_pair_fields he
      simp [ltB, eqB, firstFrame_delimit, afterFrame_delimit, Option.some.inj hnB,
        Option.some.inj he1, Option.some.inj he2, memPairB_eq hesB he2 he1]
  have hdir_iff : dirCheck (delimit x ++ w) = true ↔
      es.length = dir.length ∧
      dir.Pairwise (fun a b => arcLt a b = true) ∧
      (∀ a ∈ dir, arcLt a (n, n) = true) ∧
      (∀ a ∈ dir, ((a.1, a.2) ∈ es ∨ (a.2, a.1) ∈ es) ∧ (a.2, a.1) ∉ dir) ∧
      ∀ a ∈ dir, ∀ b ∈ dir, a.2 = b.1 → (a.1, b.2) ∈ dir := by
    dsimp only [dirCheck]
    rw [h1, h2]
    have hlen : all2 (fun _ _ _ => true) [] (firstFrame (afterFrame x)) (firstFrame w) =
        decide (es.length = dir.length) := by
      rw [all2_decode hesB hdirB (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)]
      simp
    have harcTrans : ∀ {a b c : ℕ × ℕ}, arcLt a b = true → arcLt b c = true →
        arcLt a c = true := by
      intro a b c hab hbc
      simp only [arcLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
      omega
    have hinc : ((firstFrame w).isEmpty ||
        all2 (fun _ p q => arcLtB p q) [] (firstFrame w)
          (afterFrame (firstFrame w) ++
            delimit (delimit (firstFrame x) ++ firstFrame x))) = true ↔
        dir.Pairwise (fun a b => arcLt a b = true) ∧ ∀ a ∈ dir, arcLt a (n, n) = true := by
      cases dir with
      | nil =>
        rw [list_isEmpty_of_decode hdirB]
        simp
      | cons a0 dir' =>
        rw [list_isEmpty_of_decode hdirB]
        simp only [List.cons_ne_nil, decide_false, Bool.false_or]
        have hsent : bitDecode (α := List (ℕ × ℕ))
            (afterFrame (firstFrame w) ++ delimit (delimit (firstFrame x) ++ firstFrame x)) =
            some (dir' ++ [(n, n)]) :=
          decode_tail_sentinel hdirB (decode_pair_join hnB hnB)
        rw [all2_decode hdirB hsent (Q := arcLt)]
        · have hlen_eq : (a0 :: dir').length = (dir' ++ [(n, n)]).length := by simp
          rw [hlen_eq, decide_eq_true rfl, Bool.true_and]
          have hpw := pairwise_zip_sentinel (R := fun a b => arcLt a b = true) harcTrans
            (a := a0) (as := dir') (z := (n, n))
          simpa using hpw
        · intro pB qB p q hp hq
          obtain ⟨hp1, hp2⟩ := decode_pair_fields hp
          obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
          simp [arcLtB, arcLt, ltB, eqB, Option.some.inj hp1, Option.some.inj hp2,
            Option.some.inj hq1, Option.some.inj hq2]
    have hsub : allF (fun ed a =>
          (memPairB (firstFrame ed) (firstFrame a) (afterFrame a) ||
            memPairB (firstFrame ed) (afterFrame a) (firstFrame a)) &&
          !memPairB (afterFrame ed) (afterFrame a) (firstFrame a))
        (delimit (firstFrame (afterFrame x)) ++ firstFrame w) (firstFrame w) =
        dir.all fun a => (memPair es a.1 a.2 || memPair es a.2 a.1) && !memPair dir a.2 a.1 := by
      rw [allF_decode hdirB]
      intro aB a ha
      obtain ⟨ha1, ha2⟩ := decode_pair_fields ha
      simp [firstFrame_delimit, afterFrame_delimit, memPairB_eq hesB ha1 ha2,
        memPairB_eq hesB ha2 ha1, memPairB_eq hdirB ha2 ha1]
    have htr : allF (fun dB a =>
          allF (fun da b =>
            !eqB (afterFrame (afterFrame da)) (firstFrame b) ||
              memPairB (firstFrame da) (firstFrame (afterFrame da)) (afterFrame b))
            (delimit dB ++ a) dB)
        (firstFrame w) (firstFrame w) =
        dir.all fun a => dir.all fun b => !decide (a.2 = b.1) || memPair dir a.1 b.2 := by
      rw [allF_decode hdirB]
      intro aB a ha
      obtain ⟨ha1, ha2⟩ := decode_pair_fields ha
      rw [allF_decode hdirB]
      intro bB b hb
      obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
      simp [eqB, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha2, Option.some.inj hb1,
        memPairB_eq hdirB ha1 hb2]
    rw [hlen, hsub, htr]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hinc, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, memPair_eq_true]
    constructor
    · rintro ⟨⟨⟨h1', h2', h3'⟩, h4'⟩, h5'⟩
      refine ⟨h1', h2', h3', h4', fun a ha b hb heq => ?_⟩
      rcases h5' a ha b hb with hne | hmem
      · exact (hne heq).elim
      · exact hmem
    · rintro ⟨h1', h2', h3', h4', h5'⟩
      refine ⟨⟨⟨h1', h2', h3'⟩, h4'⟩, fun a ha b hb => ?_⟩
      by_cases heq : a.2 = b.1
      · exact Or.inr (h5' a ha b hb heq)
      · exact Or.inl heq
  have hdel_iff : delCheck (delimit x ++ w) = true ↔ del.length ≤ K ∧ ∀ v ∈ del, v < n := by
    dsimp only [delCheck]
    rw [h1, h2, frameLt_decode hdelB, Option.some.inj hkB,
      allF_decode hdelB (Q := fun v => decide (v < n))]
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt,
        List.all_eq_true, decide_eq_true_eq]
    · intro vB v hv
      simp [ltB, Option.some.inj hnB, Option.some.inj hv]
  have hpc_iff : peelConsistentCheck (delimit x ++ w) = true ↔
      ∀ r1 ∈ peel, ∀ r2 ∈ peel, r1.1 = r2.1 → r1.2.1 = r2.2.1 ∧ r1.2.2 = r2.2.2 := by
    dsimp only [peelConsistentCheck]
    rw [h2, allF_decode hpeelB (Q := fun r1 => peel.all fun r2 =>
      !decide (r1.1 = r2.1) || (decide (r1.2.1 = r2.2.1) && decide (r1.2.2 = r2.2.2)))]
    · simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h r1 hr1 r2 hr2 heq
        exact (h r1 hr1 r2 hr2).resolve_left (not_not.mpr heq)
      · intro h r1 hr1 r2 hr2
        by_cases heq : r1.1 = r2.1
        · exact Or.inr (h r1 hr1 r2 hr2 heq)
        · exact Or.inl heq
    · intro r1B r1 hr1
      obtain ⟨hr1v, hr1tp⟩ := decode_pair_fields hr1
      obtain ⟨hr1t, hr1p⟩ := decode_pair_fields hr1tp
      rw [allF_decode hpeelB]
      intro r2B r2 hr2
      obtain ⟨hr2v, hr2tp⟩ := decode_pair_fields hr2
      obtain ⟨hr2t, hr2p⟩ := decode_pair_fields hr2tp
      simp [eqB, Option.some.inj hr1v, Option.some.inj hr1t, Option.some.inj hr1p,
        Option.some.inj hr2v, Option.some.inj hr2t, Option.some.inj hr2p]
  have hfor_iff : forestCheck (delimit x ++ w) = true ↔
      ∀ e ∈ es, e.1 ∈ del ∨ e.2 ∈ del ∨
        ∃ r1 ∈ peel, ∃ r2 ∈ peel, r1.1 = e.1 ∧ r2.1 = e.2 ∧
          ((r1.2.2 = e.2 ∧ r1.2.1 < r2.2.1) ∨ (r2.2.2 = e.1 ∧ r2.2.1 < r1.2.1)) := by
    dsimp only [forestCheck]
    rw [h1, h2, allF_decode hesB (Q := fun e =>
      del.contains e.1 || del.contains e.2 ||
        peel.any (fun r1 => decide (e.1 = r1.1) &&
          peel.any (fun r2 => decide (e.2 = r2.1) &&
            ((decide (r1.2.2 = e.2) && decide (r1.2.1 < r2.2.1)) ||
             (decide (r2.2.2 = e.1) && decide (r2.2.1 < r1.2.1))))))]
    · simp only [List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h e he
        rcases h e he with (h1' | h2') | ⟨r1, hr1, he1, r2, hr2, he2, hord⟩
        · exact Or.inl h1'
        · exact Or.inr (Or.inl h2')
        · exact Or.inr (Or.inr ⟨r1, hr1, r2, hr2, he1.symm, he2.symm, hord⟩)
      · intro h e he
        rcases h e he with h1' | h2' | ⟨r1, hr1, r2, hr2, he1, he2, hord⟩
        · exact Or.inl (Or.inl h1')
        · exact Or.inl (Or.inr h2')
        · exact Or.inr ⟨r1, hr1, he1.symm, r2, hr2, he2.symm, hord⟩
    · intro eB e he
      obtain ⟨he1, he2⟩ := decode_pair_fields he
      rw [firstFrame_delimit, afterFrame_delimit, natMemRaw_eq hdelB, natMemRaw_eq hdelB,
        Option.some.inj he1, Option.some.inj he2, peelEdgeCoveredB_eq hpeelB he]
  unfold verify verifyRaw
  simp only [hdec, Bool.true_and, Bool.and_eq_true, hsimp_iff, hdir_iff, hdel_iff, hpc_iff,
    hfor_iff]
  exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => ⟨a, b, c, d, e⟩,
    fun ⟨a, b, c, d, e⟩ => ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩⟩

/-! ### Graph-theoretic soundness and completeness lemmas -/

private def canonEdge (e : ℕ × ℕ) : ℕ × ℕ := (min e.1 e.2, max e.1 e.2)

private theorem canonEdge_eq_iff {a b : ℕ × ℕ} :
    canonEdge a = canonEdge b ↔ a = b ∨ a = (b.2, b.1) := by
  simp only [canonEdge, Prod.ext_iff]
  omega

-- A simple cycle has two distinct neighbors of its starting vertex inside its support.
private theorem cycle_two_neighbors {V : Type} {H : SimpleGraph V} {x : V} {c : H.Walk x x}
    (hc : c.IsCycle) :
    ∃ a b : V, a ≠ b ∧ a ∈ c.support ∧ b ∈ c.support ∧ H.Adj x a ∧ H.Adj x b := by
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  let a := c.getVert 1
  let b := c.getVert (c.length - 1)
  have ha_mem : a ∈ c.support := c.getVert_mem_support 1
  have hb_mem : b ∈ c.support := c.getVert_mem_support (c.length - 1)
  have hxa : H.Adj x a := by
    have h := c.adj_getVert_succ (i := 0) (by omega)
    simpa [a] using h
  have hxb : H.Adj x b := by
    have h := c.adj_getVert_succ (i := c.length - 1) (by omega)
    have hlast : c.getVert (c.length - 1 + 1) = x := by
      rw [show c.length - 1 + 1 = c.length by omega, SimpleGraph.Walk.getVert_length]
    rw [hlast] at h
    exact h.symm
  have hne : a ≠ b := by
    have hlt1 : 0 < c.support.tail.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    have hlt2 : c.length - 2 < c.support.tail.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    have hg1 : c.support.tail[0]'hlt1 = a := by
      rw [List.getElem_tail]
      exact (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)).symm
    have hg2 : c.support.tail[c.length - 2]'hlt2 = b := by
      rw [List.getElem_tail]
      have hidx : c.length - 2 + 1 = c.length - 1 := by omega
      simp only [hidx, b]
      exact (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)).symm
    intro heq
    rw [← hg1, ← hg2] at heq
    have hidxEq := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨0, hlt1⟩) (a₂ := ⟨c.length - 2, hlt2⟩) heq
    simp only [Fin.mk.injEq] at hidxEq
    omega
  exact ⟨a, b, hne, ha_mem, hb_mem, hxa, hxb⟩

-- Soundness of the leaf-peeling forest certificate: on any cycle, a vertex of minimum elimination
-- rank would have its designated parent equal to two distinct cycle neighbors.
private theorem acyclic_of_peel {n : ℕ} {es : List (ℕ × ℕ)} {S : Finset (Fin n)}
    {peel : List PeelRow}
    (hcons : ∀ r1 ∈ peel, ∀ r2 ∈ peel, r1.1 = r2.1 → r1.2.1 = r2.2.1 ∧ r1.2.2 = r2.2.2)
    (hcov : ∀ u v : Fin n, u ∉ S → v ∉ S → ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) →
      ∃ r1 ∈ peel, ∃ r2 ∈ peel, r1.1 = u.val ∧ r2.1 = v.val ∧
        ((r1.2.2 = v.val ∧ r1.2.1 < r2.2.1) ∨ (r2.2.2 = u.val ∧ r2.2.1 < r1.2.1))) :
    ((Cslib.Complexity.Karp.edgeGraph n es).induce (↑Sᶜ : Set (Fin n))).IsAcyclic := by
  classical
  intro x c hc
  let C : Finset PeelRow := peel.toFinset.filter fun r => ∃ u ∈ c.support, r.1 = u.1.val
  have hmemC : ∀ r, r ∈ C ↔ r ∈ peel ∧ ∃ u ∈ c.support, r.1 = u.1.val := fun r => by
    simp [C]
  have hCne : C.Nonempty := by
    obtain ⟨a, _, _, _, _, hxa, _⟩ := cycle_two_neighbors hc
    have hxu : x.1 ∉ S := by simpa using x.2
    have hau : a.1 ∉ S := by simpa using a.2
    obtain ⟨rx, hrx, _, _, hrx1, _, _⟩ := hcov x.1 a.1 hxu hau hxa.2
    exact ⟨rx, (hmemC rx).mpr ⟨hrx, x, c.start_mem_support, hrx1⟩⟩
  obtain ⟨rMin, hrMinC, hmin⟩ := C.exists_min_image (fun r => r.2.1) hCne
  obtain ⟨hrMinP, u, hu_sup, hrMin_u⟩ := (hmemC rMin).mp hrMinC
  let c' := c.rotate u hu_sup
  have hc' : c'.IsCycle := hc.rotate hu_sup
  obtain ⟨a, b, hab, ha_sup', hb_sup', hua, hub⟩ := cycle_two_neighbors hc'
  have ha_sup : a ∈ c.support := (SimpleGraph.Walk.mem_support_rotate_iff c u hu_sup).mp ha_sup'
  have hb_sup : b ∈ c.support := (SimpleGraph.Walk.mem_support_rotate_iff c u hu_sup).mp hb_sup'
  have hparent : ∀ {w : (↑Sᶜ : Set (Fin n))}, w ∈ c.support →
      ((Cslib.Complexity.Karp.edgeGraph n es).induce (↑Sᶜ : Set (Fin n))).Adj u w →
      rMin.2.2 = w.1.val := by
    intro w hw_sup huw
    have huS : u.1 ∉ S := by simpa using u.2
    have hwS : w.1 ∉ S := by simpa using w.2
    obtain ⟨ru, hruP, rw', hrwP, hru1, hrw1, hord⟩ := hcov u.1 w.1 huS hwS huw.2
    have hruEq := hcons rMin hrMinP ru hruP (hrMin_u.trans hru1.symm)
    have hrwC : rw' ∈ C := (hmemC rw').mpr ⟨hrwP, w, hw_sup, hrw1⟩
    have hle : rMin.2.1 ≤ rw'.2.1 := hmin rw' hrwC
    rcases hord with ⟨hp, _⟩ | ⟨_, hlt⟩
    · rw [hruEq.2, hp]
    · omega
  have ha_eq := hparent ha_sup hua
  have hb_eq := hparent hb_sup hub
  have hval : a.1.val = b.1.val := ha_eq.symm.trans hb_eq
  exact hab (Subtype.ext (Fin.ext hval))

-- Every nonempty vertex subset of an acyclic graph contains a vertex with at most one neighbor
-- inside the subset (endpoint of a maximum-length path).
open Classical in
private theorem exists_leaf_in_subset {n : ℕ} {H : SimpleGraph (Fin n)} (hacyc : H.IsAcyclic)
    (U : Finset (Fin n)) (hU : U.Nonempty) :
    ∃ u ∈ U, (U.filter (H.Adj u)).card ≤ 1 := by
  let P : ℕ → Prop := fun m =>
    ∃ a b : Fin n, ∃ p : H.Walk a b, p.IsPath ∧ (∀ w ∈ p.support, w ∈ U) ∧ p.length = m
  have hP0 : P 0 := by
    obtain ⟨u0, hu0⟩ := hU
    exact ⟨u0, u0, .nil, SimpleGraph.Walk.IsPath.nil, by simpa using hu0, rfl⟩
  have hnot : ¬ P U.card := by
    rintro ⟨a, b, p, hp, hsub, hlen⟩
    have h1 : p.support.toFinset ⊆ U := fun w hw => hsub w (List.mem_toFinset.mp hw)
    have h2 : p.support.toFinset.card = p.support.length :=
      List.toFinset_card_of_nodup hp.support_nodup
    have h3 : p.support.length = p.length + 1 := p.length_support
    have h4 : p.support.toFinset.card ≤ U.card := Finset.card_le_card h1
    omega
  have hex : ∃ m, ¬ P m := ⟨U.card, hnot⟩
  let M := Nat.find hex
  have hMnot : ¬ P M := Nat.find_spec hex
  have hMpos : 0 < M := by
    by_contra h0
    have hMeq : M = 0 := by omega
    exact hMnot (hMeq ▸ hP0)
  have hPprev : P (M - 1) := by
    by_contra hnp
    exact Nat.find_min hex (show M - 1 < M by omega) hnp
  obtain ⟨a, b, p, hp, hsub, hlen⟩ := hPprev
  refine ⟨b, hsub b p.end_mem_support, ?_⟩
  by_contra hgt
  have h2 : 1 < (U.filter (H.Adj b)).card := by omega
  obtain ⟨w1, hw1, w2, hw2, hne⟩ := Finset.one_lt_card.mp h2
  obtain ⟨hw1U, hbw1⟩ := Finset.mem_filter.mp hw1
  obtain ⟨hw2U, hbw2⟩ := Finset.mem_filter.mp hw2
  have hmem_sup : ∀ {w : Fin n}, w ∈ U → H.Adj b w → w ∈ p.support := by
    intro w hwU hbw
    by_contra hnotm
    apply hMnot
    refine ⟨a, w, p.concat hbw, hp.concat hnotm hbw, ?_, ?_⟩
    · intro z hz
      simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hsub z hz
      · exact hwU
    · rw [SimpleGraph.Walk.length_concat]; omega
  have hw1_sup : w1 ∈ p.support := hmem_sup hw1U hbw1
  have hw2_sup : w2 ∈ p.support := hmem_sup hw2U hbw2
  have hrev_path : p.reverse.IsPath := hp.reverse
  have hw1_rev : w1 ∈ p.reverse.support := by simpa using hw1_sup
  have hw2_rev : w2 ∈ p.reverse.support := by simpa using hw2_sup
  cases hpr : p.reverse with
  | nil =>
    rw [hpr] at hw1_rev
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw1_rev
    exact H.ne_of_adj hbw1 hw1_rev.symm
  | @cons _ c _ hbc q =>
    rw [hpr] at hrev_path hw1_rev hw2_rev
    have hq_path : q.IsPath := hrev_path.of_cons
    have hb_not_q : b ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff hbc q).mp hrev_path |>.2
    have hw1_q : w1 ∈ q.support := (List.mem_cons.mp hw1_rev).resolve_left (H.ne_of_adj hbw1).symm
    have hw2_q : w2 ∈ q.support := (List.mem_cons.mp hw2_rev).resolve_left (H.ne_of_adj hbw2).symm
    obtain ⟨w, hw_q, hbw, hwc⟩ : ∃ w, w ∈ q.support ∧ H.Adj b w ∧ w ≠ c :=
      if h1c : w1 = c then ⟨w2, hw2_q, hbw2, h1c ▸ hne.symm⟩ else ⟨w1, hw1_q, hbw1, h1c⟩
    let q' : H.Walk c w := q.takeUntil w hw_q
    have hq'_path : q'.IsPath := hq_path.takeUntil hw_q
    have hb_not_q' : b ∉ q'.support :=
      fun hb => hb_not_q (q.support_takeUntil_subset_support hw_q hb)
    have hpath_bw : (SimpleGraph.Walk.cons hbc q').IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hbc q').mpr ⟨hq'_path, hb_not_q'⟩
    have hnot_mem : s(w, b) ∉ (SimpleGraph.Walk.cons hbc q').edges := by
      intro hmem
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact H.ne_of_adj hbw h1.symm
        · exact hwc h1
      · exact hb_not_q' (q'.snd_mem_support_of_mem_edges hmem)
    have hcyc : (SimpleGraph.Walk.cons hbw.symm (SimpleGraph.Walk.cons hbc q')).IsCycle :=
      ⟨⟨⟨List.nodup_cons.mpr ⟨hnot_mem, hpath_bw.edges_nodup⟩⟩, by simp⟩, hpath_bw.support_nodup⟩
    exact hacyc _ hcyc

-- Completeness of the leaf-peeling forest certificate by induction on `U.card`.
private theorem exists_peel_of_isAcyclic {n : ℕ} {H : SimpleGraph (Fin n)} (hacyc : H.IsAcyclic) :
    ∀ (k : ℕ) (U : Finset (Fin n)), U.card = k →
      ∃ (t p : Fin n → ℕ), (∀ u ∈ U, t u < k ∧ p u ≤ n) ∧
        ∀ u ∈ U, ∀ v ∈ U, H.Adj u v →
          (p u = v.val ∧ t u < t v) ∨ (p v = u.val ∧ t v < t u) := by
  classical
  intro k
  induction k with
  | zero =>
    intro U hcard
    have hU : U = ∅ := Finset.card_eq_zero.mp hcard
    subst hU
    exact ⟨fun _ => 0, fun _ => n, by simp, by simp⟩
  | succ k ih =>
    intro U hcard
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huU, hdeg⟩ := exists_leaf_in_subset hacyc U hUne
    let U' := U.erase u
    have hU'card : U'.card = k := by
      rw [Finset.card_erase_of_mem huU, hcard]; omega
    obtain ⟨t', p', hbd', hadj'⟩ := ih U' hU'card
    let nbrs := U.filter (H.Adj u)
    let t : Fin n → ℕ := fun x => if x = u then 0 else t' x + 1
    let p : Fin n → ℕ := fun x =>
      if x = u then
        if h : nbrs.Nonempty then h.choose.val else n
      else p' x
    refine ⟨t, p, ?_, ?_⟩
    · intro x hx
      by_cases hxu : x = u
      · subst hxu
        simp only [t, p, ↓reduceIte]
        refine ⟨Nat.zero_lt_succ k, ?_⟩
        split_ifs with hne
        · exact Nat.le_of_lt hne.choose.isLt
        · exact le_rfl
      · have hx' : x ∈ U' := Finset.mem_erase.mpr ⟨hxu, hx⟩
        obtain ⟨htx, hpx⟩ := hbd' x hx'
        simp only [t, p, hxu, ↓reduceIte]
        exact ⟨Nat.succ_lt_succ htx, hpx⟩
    · intro x hx y hy hxy
      by_cases hxu : x = u
      · subst hxu
        have hyu : y ≠ x := (H.ne_of_adj hxy).symm
        have hyn : y ∈ nbrs := Finset.mem_filter.mpr ⟨hy, hxy⟩
        have hne : nbrs.Nonempty := ⟨y, hyn⟩
        have hch : hne.choose = y := by
          have hmem : hne.choose ∈ nbrs := hne.choose_spec
          by_contra hne'
          have h2 : 1 < nbrs.card := Finset.one_lt_card.mpr ⟨hne.choose, hmem, y, hyn, hne'⟩
          exact absurd h2 (Nat.not_lt.mpr hdeg)
        left
        simp only [t, p, ↓reduceIte, hyu, hne, hch]
        exact ⟨rfl, Nat.zero_lt_succ _⟩
      · by_cases hyu : y = u
        · subst hyu
          have hxn : x ∈ nbrs := Finset.mem_filter.mpr ⟨hx, hxy.symm⟩
          have hne : nbrs.Nonempty := ⟨x, hxn⟩
          have hch : hne.choose = x := by
            have hmem : hne.choose ∈ nbrs := hne.choose_spec
            by_contra hne'
            have h2 : 1 < nbrs.card := Finset.one_lt_card.mpr ⟨hne.choose, hmem, x, hxn, hne'⟩
            exact absurd h2 (Nat.not_lt.mpr hdeg)
          right
          simp only [t, p, ↓reduceIte, hxu, hne, hch]
          exact ⟨rfl, Nat.zero_lt_succ _⟩
        · have hx' : x ∈ U' := Finset.mem_erase.mpr ⟨hxu, hx⟩
          have hy' : y ∈ U' := Finset.mem_erase.mpr ⟨hyu, hy⟩
          simp only [t, p, hxu, hyu, ↓reduceIte]
          rcases hadj' x hx' y hy' hxy with ⟨hp, ht⟩ | ⟨hp, ht⟩
          · exact Or.inl ⟨hp, Nat.succ_lt_succ ht⟩
          · exact Or.inr ⟨hp, Nat.succ_lt_succ ht⟩

/-! ### Soundness and completeness of the full verifier -/

private theorem sound {x w : Bits} (h : verify (x, w) = true) :
    feedbackVertexSetComparabilityDec x = true := by
  classical
  have hdec : decodeCheck (delimit x ++ w) = true := by
    have h' := h
    simp only [verify, verifyRaw, Bool.and_eq_true] at h'
    exact h'.1.1.1.1.1
  simp only [decodeCheck, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Option.isSome_iff_exists] at hdec
  obtain ⟨⟨⟨n, es, K⟩, hx⟩, ⟨⟨dir, del, peel⟩, hw⟩⟩ := hdec
  obtain ⟨hsimp, ⟨hlenD, hpwD, -, hsubD, htrD⟩, ⟨hdelK, hdelLt⟩, hcons, hcov⟩ :=
    (verify_decoded_iff hx hw).mp h
  simp only [feedbackVertexSetComparabilityDec, hx, decide_eq_true_eq]
  -- Deduce `es.Nodup` and exact undirected edge coverage from `dir` via `canonEdge`.
  have hnodupD : dir.Nodup :=
    hpwD.imp fun {a b} hab heq => by subst heq; simp [arcLt] at hab
  have hcanon_nodup : (dir.map canonEdge).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodupD]
    intro a ha b hb hceq
    rcases canonEdge_eq_iff.mp hceq with rfl | rfl
    · rfl
    · exact ((hsubD b hb).2 ha).elim
  have hcanon_sub : (dir.map canonEdge).toFinset ⊆ (es.map canonEdge).toFinset := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    rw [List.mem_toFinset, List.mem_map]
    rcases (hsubD a ha).1 with hmem | hmem
    · exact ⟨a, hmem, rfl⟩
    · exact ⟨(a.2, a.1), hmem, canonEdge_eq_iff.mpr (Or.inr rfl)⟩
  have hcardD : (dir.map canonEdge).toFinset.card = es.length := by
    rw [List.toFinset_card_of_nodup hcanon_nodup, List.length_map, ← hlenD]
  have hcardE_le : (es.map canonEdge).toFinset.card ≤ es.length := by
    have := List.toFinset_card_le (es.map canonEdge)
    simpa [List.length_map] using this
  have hcardE : (es.map canonEdge).toFinset.card = es.length := by
    have := Finset.card_le_card hcanon_sub
    omega
  have hcanon_eq : (dir.map canonEdge).toFinset = (es.map canonEdge).toFinset :=
    Finset.eq_of_subset_of_card_le hcanon_sub (by omega)
  have hnodup_es : es.Nodup := by
    have hnd_map : (es.map canonEdge).Nodup := by
      have hcard_dedup : (es.map canonEdge).dedup.length = (es.map canonEdge).length := by
        have h4 : (es.map canonEdge).toFinset.card = (es.map canonEdge).dedup.length := by
          rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
        simp only [List.length_map]
        omega
      have heq := (List.dedup_sublist (es.map canonEdge)).eq_of_length hcard_dedup
      rw [← heq]
      exact List.nodup_dedup _
    exact List.Nodup.of_map canonEdge hnd_map
  -- Comparability witness `r u v := (u.val, v.val) ∈ dir`.
  have hcomp : IsComparabilityGraph (Graph (n, es, K)) := by
    let r : Fin n → Fin n → Prop := fun u v => (u.val, v.val) ∈ dir
    have hirr : Std.Irrefl r := ⟨fun u hu => by
      rcases (hsubD (u.val, u.val) hu).1 with hmem | hmem <;> exact (hsimp _ hmem).2.2.1 rfl⟩
    have htr : IsTrans (Fin n) r := ⟨fun a b c hab hbc => htrD _ hab _ hbc rfl⟩
    refine ⟨r, ⟨⟩, fun u v => ?_⟩
    change (u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es)) ↔
      (u.val, v.val) ∈ dir ∨ (v.val, u.val) ∈ dir
    constructor
    · rintro ⟨_, hmem | hmem⟩
      · have hc : canonEdge (u.val, v.val) ∈ (dir.map canonEdge).toFinset := by
          rw [hcanon_eq, List.mem_toFinset]
          exact List.mem_map_of_mem hmem
        obtain ⟨a, ha, hceq⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
        rcases canonEdge_eq_iff.mp hceq.symm with hEq | hEq
        · left; exact hEq ▸ ha
        · right; rcases Prod.mk.inj hEq with ⟨h1, h2⟩; rw [h1, h2]; exact ha
      · have hc : canonEdge (v.val, u.val) ∈ (dir.map canonEdge).toFinset := by
          rw [hcanon_eq, List.mem_toFinset]
          exact List.mem_map_of_mem hmem
        obtain ⟨a, ha, hceq⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
        rcases canonEdge_eq_iff.mp hceq.symm with hEq | hEq
        · right; exact hEq ▸ ha
        · left; rcases Prod.mk.inj hEq with ⟨h1, h2⟩; rw [h1, h2]; exact ha
    · rintro (hmem | hmem)
      · refine ⟨fun heq => hirr.irrefl u (heq ▸ hmem), (hsubD _ hmem).1⟩
      · refine ⟨fun heq => hirr.irrefl u (heq ▸ hmem), (hsubD _ hmem).1.symm⟩
  -- Feedback vertex set witness `S` from `del`.
  let S : Finset (Fin n) := (del.attach.map fun ⟨v, hv⟩ => (⟨v, hdelLt v hv⟩ : Fin n)).toFinset
  have hmemS : ∀ u : Fin n, u ∈ S ↔ u.val ∈ del := fun u => by
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨v, hv, hEq⟩ => by cases hEq; exact hv, fun hu => ⟨u.val, hu, rfl⟩⟩
  have hScard : S.card ≤ K := by
    dsimp only [S]
    have h1 := List.toFinset_card_le (del.attach.map fun ⟨v, hv⟩ => (⟨v, hdelLt v hv⟩ : Fin n))
    simp only [List.length_map, List.length_attach] at h1
    omega
  have hacyc : ((Graph (n, es, K)).induce (↑Sᶜ : Set (Fin n))).IsAcyclic := by
    refine acyclic_of_peel (S := S) hcons fun u v huS hvS hmem => ?_
    have huD : u.val ∉ del := fun h => huS ((hmemS u).mpr h)
    have hvD : v.val ∉ del := fun h => hvS ((hmemS v).mpr h)
    rcases hmem with hmem | hmem
    · rcases hcov (u.val, v.val) hmem with h1 | h2 | ⟨r1, hr1, r2, hr2, h1, h2, hord⟩
      · exact (huD h1).elim
      · exact (hvD h2).elim
      · exact ⟨r1, hr1, r2, hr2, h1, h2, hord⟩
    · rcases hcov (v.val, u.val) hmem with h1 | h2 | ⟨r1, hr1, r2, hr2, h1, h2, hord⟩
      · exact (hvD h1).elim
      · exact (huD h2).elim
      · exact ⟨r2, hr2, r1, hr1, h2, h1, hord.symm⟩
  exact ⟨⟨⟨hnodup_es, hsimp⟩, hcomp⟩, ⟨S, hScard, hacyc⟩⟩

private theorem list_encode_len_le {α : Type} [BitstringEncoding α]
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

private theorem complete {x : Bits} (h : feedbackVertexSetComparabilityDec x = true) :
    ∃ w : Bits, w.length ≤ 100 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  classical
  dsimp only [feedbackVertexSetComparabilityDec] at h
  cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
  | none => simp [hx] at h
  | some inst =>
    rcases inst with ⟨n, es, K⟩
    simp only [hx, decide_eq_true_eq] at h
    obtain ⟨hwf, hfeas⟩ := h
    obtain ⟨⟨hnodup_es, hsimp⟩, ⟨r, hstrict, hrAdj⟩⟩ := hwf
    obtain ⟨S, hScard, hacyc⟩ := hfeas
    let L := x.length
    obtain ⟨pN, rEK, hx_eq, hpN, _⟩ :=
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
    have hvsize : ∀ v ≤ n, v.size ≤ L + 1 := fun v hv => (Nat.size_le_size hv).trans hnsize
    have hesLen : es.length ≤ L :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    -- 1. Build transitive lex-sorted orientation `dir` of `es`.
    let orient : (e : ℕ × ℕ) → e ∈ es → ℕ × ℕ := fun e he =>
      let u : Fin n := ⟨e.1, (hsimp e he).1⟩
      let v : Fin n := ⟨e.2, (hsimp e he).2.1⟩
      if r u v then (e.1, e.2) else (e.2, e.1)
    let dirSet : Finset (ℕ × ℕ) := (es.attach.map fun ⟨e, he⟩ => orient e he).toFinset
    have hmem_dirSet : ∀ a b : ℕ, (a, b) ∈ dirSet ↔
        ∃ (ha : a < n) (hb : b < n), r ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b
      simp only [dirSet, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨e, he, hEq⟩
        dsimp only [orient] at hEq
        have hadj : (Graph (n, es, K)).Adj ⟨e.1, (hsimp e he).1⟩ ⟨e.2, (hsimp e he).2.1⟩ :=
          ⟨fun h => (hsimp e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
        have hcomp := (hrAdj _ _).mp hadj
        split_ifs at hEq with hr
        · cases hEq; exact ⟨(hsimp e he).1, (hsimp e he).2.1, hr⟩
        · cases hEq; exact ⟨(hsimp e he).2.1, (hsimp e he).1, hcomp.resolve_left hr⟩
      · rintro ⟨ha, hb, hrab⟩
        have hadj : (Graph (n, es, K)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := (hrAdj _ _).mpr (Or.inl hrab)
        rcases hadj.2 with hmem | hmem
        · refine ⟨(a, b), hmem, ?_⟩
          simp [orient, hrab]
        · refine ⟨(b, a), hmem, ?_⟩
          have hnot : ¬ r ⟨b, hb⟩ ⟨a, ha⟩ :=
            fun hba => hstrict.irrefl _ (hstrict.trans _ _ _ hrab hba)
          simp [orient, hnot]
    let lexLe : ℕ × ℕ → ℕ × ℕ → Prop := fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)
    have hlexTrans : IsTrans (ℕ × ℕ) lexLe :=
      ⟨fun _ _ _ h1 h2 => by dsimp only [lexLe] at h1 h2 ⊢; omega⟩
    have hlexAntisymm : Std.Antisymm lexLe :=
      ⟨fun a b h1 h2 => by dsimp only [lexLe] at h1 h2; exact Prod.ext (by omega) (by omega)⟩
    have hlexTotal : Std.Total lexLe :=
      ⟨fun a b => by dsimp only [lexLe]; omega⟩
    let dir : List (ℕ × ℕ) := dirSet.sort lexLe
    have hmem_dir : ∀ a b : ℕ, (a, b) ∈ dir ↔
        ∃ (ha : a < n) (hb : b < n), r ⟨a, ha⟩ ⟨b, hb⟩ := fun a b => by
      rw [Finset.mem_sort, hmem_dirSet]
    have hlen_dir : es.length = dir.length := by
      have hinj : Function.Injective (fun p : {e // e ∈ es} => orient p.1 p.2) := by
        intro ⟨e1, he1⟩ ⟨e2, he2⟩ hEq
        have hce : canonEdge (orient e1 he1) = canonEdge (orient e2 he2) :=
          congrArg canonEdge hEq
        have hce1 : canonEdge (orient e1 he1) = canonEdge e1 := by
          dsimp only [orient]; split_ifs <;> exact canonEdge_eq_iff.mpr (by tauto)
        have hce2 : canonEdge (orient e2 he2) = canonEdge e2 := by
          dsimp only [orient]; split_ifs <;> exact canonEdge_eq_iff.mpr (by tauto)
        rw [hce1, hce2, canonEdge_eq_iff] at hce
        rcases hce with hEq' | hEq'
        · exact Subtype.ext hEq'
        · exact ((hsimp e2 he2).2.2.2 (hEq' ▸ he1)).elim
      have hnd : (es.attach.map fun ⟨e, he⟩ => orient e he).Nodup :=
        (List.nodup_attach.mpr hnodup_es).map hinj
      rw [Finset.length_sort]
      dsimp only [dirSet]
      rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_attach]
    have hpw_dir : dir.Pairwise (fun a b => arcLt a b = true) := by
      have h1 := Finset.pairwise_sort dirSet lexLe
      have h2 := Finset.sort_nodup dirSet lexLe
      refine (h1.and h2).imp fun {a b} ⟨hle, hne⟩ => ?_
      simp only [arcLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      dsimp only [lexLe] at hle
      rcases hle with hlt | ⟨heq, hle2⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, lt_of_le_of_ne hle2 fun h2 => hne (Prod.ext heq h2)⟩
    have hbound_dir : ∀ a ∈ dir, arcLt a (n, n) = true := fun a ha => by
      obtain ⟨ha1, _, _⟩ := (hmem_dir a.1 a.2).mp ha
      simp [arcLt, ha1]
    have hsub_dir : ∀ a ∈ dir, ((a.1, a.2) ∈ es ∨ (a.2, a.1) ∈ es) ∧ (a.2, a.1) ∉ dir := by
      intro a ha
      obtain ⟨ha1, ha2, hrab⟩ := (hmem_dir a.1 a.2).mp ha
      have hadj : (Graph (n, es, K)).Adj ⟨a.1, ha1⟩ ⟨a.2, ha2⟩ := (hrAdj _ _).mpr (Or.inl hrab)
      refine ⟨hadj.2, fun hrev => ?_⟩
      obtain ⟨_, _, hrba⟩ := (hmem_dir a.2 a.1).mp hrev
      exact hstrict.irrefl _ (hstrict.trans _ _ _ hrab hrba)
    have htr_dir : ∀ a ∈ dir, ∀ b ∈ dir, a.2 = b.1 → (a.1, b.2) ∈ dir := by
      intro a ha b hb heq
      obtain ⟨ha1, ha2, hrab⟩ := (hmem_dir a.1 a.2).mp ha
      obtain ⟨hb1, hb2, hrbc⟩ := (hmem_dir b.1 b.2).mp hb
      have hfin : (⟨a.2, ha2⟩ : Fin n) = ⟨b.1, hb1⟩ := Fin.ext heq
      rw [← hfin] at hrbc
      exact (hmem_dir a.1 b.2).mpr ⟨ha1, hb2, hstrict.trans _ _ _ hrab hrbc⟩
    -- 2. Active vertices, active deleted set `del`, and leaf-peeling order `peel`.
    let activeNat : Finset ℕ := (es.flatMap fun e => [e.1, e.2]).toFinset
    have hact_mem : ∀ v, v ∈ activeNat ↔ ∃ e ∈ es, e.1 = v ∨ e.2 = v := fun v => by
      simp only [activeNat, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false]
      exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, h.imp Eq.symm Eq.symm⟩,
        fun ⟨e, he, h⟩ => ⟨e, he, h.imp Eq.symm Eq.symm⟩⟩
    have hact_lt : ∀ v ∈ activeNat, v < n := fun v hv => by
      obtain ⟨e, he, rfl | rfl⟩ := (hact_mem v).mp hv
      · exact (hsimp e he).1
      · exact (hsimp e he).2.1
    have hact_card : activeNat.card ≤ 2 * es.length := by
      dsimp only [activeNat]
      have h1 := List.toFinset_card_le (es.flatMap fun e => [e.1, e.2])
      have h2 : (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
        induction es with
        | nil => rfl
        | cons e es' ih => simp [List.flatMap_cons]; omega
      omega
    let S' : Finset (Fin n) := S.filter fun v => v.val ∈ activeNat
    let delSet : Finset ℕ := S'.image Fin.val
    let del : List ℕ := delSet.sort (· ≤ ·)
    have hdel_mem : ∀ v, v ∈ del ↔ ∃ u ∈ S, u.val = v ∧ v ∈ activeNat := fun v => by
      simp only [del, delSet, S', Finset.mem_sort, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨u, ⟨huS, huA⟩, hEq⟩ => ⟨u, huS, hEq, hEq ▸ huA⟩,
        fun ⟨u, huS, hEq, huA⟩ => ⟨u, ⟨huS, hEq ▸ huA⟩, hEq⟩⟩
    have hdel_len_K : del.length ≤ K := by
      rw [Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective]
      exact (Finset.card_le_card (Finset.filter_subset _ S)).trans hScard
    have hdel_len_act : del.length ≤ 2 * L := by
      rw [Finset.length_sort]
      have hsub : delSet ⊆ activeNat := fun v hv => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hu).2
      have := Finset.card_le_card hsub
      omega
    have hdel_lt : ∀ v ∈ del, v < n := fun v hv => by
      obtain ⟨u, _, rfl, _⟩ := (hdel_mem v).mp hv
      exact u.isLt
    -- Active surviving vertices `U ⊆ Sᶜ` inside `Fin n`.
    let activeFin : Finset (Fin n) :=
      activeNat.attach.image fun p => (⟨p.1, hact_lt p.1 p.2⟩ : Fin n)
    let U : Finset (Fin n) := activeFin.filter (· ∉ S)
    have hmemU : ∀ u : Fin n, u ∈ U ↔ u.val ∈ activeNat ∧ u ∉ S := fun u => by
      simp only [U, activeFin, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists]
      exact ⟨fun ⟨⟨v, hv, hEq⟩, huS⟩ => ⟨by cases hEq; exact hv, huS⟩,
        fun ⟨huA, huS⟩ => ⟨⟨u.val, huA, rfl⟩, huS⟩⟩
    have hU_card : U.card ≤ 2 * L := by
      have h1 : U.card ≤ activeFin.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : activeFin.card ≤ activeNat.card := by
        simpa [Finset.card_attach] using Finset.card_image_le (s := activeNat.attach)
          (f := fun p : {v // v ∈ activeNat} => (⟨p.1, hact_lt p.1 p.2⟩ : Fin n))
      omega
    -- Transfer `hacyc` from `(Graph).induce (↑Sᶜ)` to the subgraph on `Fin n` inside `U`.
    let Hsub : SimpleGraph (Fin n) :=
      { Adj := fun u v => u ∈ U ∧ v ∈ U ∧ (Graph (n, es, K)).Adj u v
        symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
        loopless := ⟨fun _ ⟨_, _, h⟩ => (Graph (n, es, K)).loopless.irrefl _ h⟩ }
    have hHsub_acyc : Hsub.IsAcyclic := by
      intro u c hc
      have hnotS : ∀ w ∈ c.support, w ∉ S := fun w hw => by
        obtain ⟨a, _, _, _, _, hwa, _⟩ := cycle_two_neighbors (hc.rotate hw)
        exact ((hmemU w).mp hwa.1).2
      let liftV : (w : Fin n) → w ∈ c.support → (↑Sᶜ : Set (Fin n)) :=
        fun w hw => ⟨w, by simpa using hnotS w hw⟩
      have liftWalk : ∀ {a b : Fin n} (p : Hsub.Walk a b) (ha : a ∈ c.support) (hb : b ∈ c.support),
          (∀ w ∈ p.support, w ∈ c.support) →
          ∃ q : ((Graph (n, es, K)).induce (↑Sᶜ : Set (Fin n))).Walk
              (liftV a ha) (liftV b hb),
            q.support.map Subtype.val = p.support ∧
              q.edges.map (Sym2.map Subtype.val) = p.edges := by
        intro a b p
        induction p with
        | nil =>
          intro ha hb _
          exact ⟨.nil, rfl, rfl⟩
        | @cons a d b had q ih =>
          intro ha hb hsub
          have hd : d ∈ c.support := hsub d (by simp)
          obtain ⟨q', hq's, hq'e⟩ := ih hd hb fun w hw => hsub w (List.mem_cons_of_mem _ hw)
          have had' : ((Graph (n, es, K)).induce (↑Sᶜ : Set (Fin n))).Adj
              (liftV a ha) (liftV d hd) := had.2.2
          exact ⟨.cons had' q', by simp [hq's, liftV], by simp [hq'e, liftV]⟩
      obtain ⟨q, hq_sup, hq_edg⟩ :=
        liftWalk c c.start_mem_support c.start_mem_support (fun _ h => h)
      have hq_cyc : q.IsCycle := by
        have hlen : q.length = c.length := by
          have := congrArg List.length hq_sup
          simp only [List.length_map, SimpleGraph.Walk.length_support] at this
          omega
        have htrail : q.IsTrail :=
          SimpleGraph.Walk.IsTrail.mk (List.Nodup.of_map _ (hq_edg ▸ hc.edges_nodup))
        have hne_nil : q ≠ .nil := by
          intro hnil; rw [hnil] at hlen; have := hc.three_le_length; simp at hlen; omega
        have hsup_nd : q.support.tail.Nodup := by
          have htl : q.support.tail.map Subtype.val = c.support.tail := by
            rw [List.map_tail, hq_sup]
          exact List.Nodup.of_map Subtype.val (htl ▸ hc.support_nodup)
        exact ⟨⟨htrail, hne_nil⟩, hsup_nd⟩
      exact hacyc _ hq_cyc
    obtain ⟨t, p, hbd, hadjU⟩ := exists_peel_of_isAcyclic hHsub_acyc U.card U rfl
    let peelList : List (Fin n) := U.sort (· ≤ ·)
    let peel : List PeelRow := peelList.map fun u => (u.val, t u, p u)
    have hpeel_len : peel.length ≤ 2 * L := by
      simp only [peel, peelList, List.length_map, Finset.length_sort]
      exact hU_card
    have hpeel_cons : ∀ r1 ∈ peel, ∀ r2 ∈ peel, r1.1 = r2.1 →
        r1.2.1 = r2.2.1 ∧ r1.2.2 = r2.2.2 := by
      intro r1 hr1 r2 hr2 heq
      obtain ⟨u1, _, rfl⟩ := List.mem_map.mp hr1
      obtain ⟨u2, _, rfl⟩ := List.mem_map.mp hr2
      have : u1 = u2 := Fin.ext heq
      subst this
      exact ⟨rfl, rfl⟩
    have hpeel_cov : ∀ e ∈ es, e.1 ∈ del ∨ e.2 ∈ del ∨
        ∃ r1 ∈ peel, ∃ r2 ∈ peel, r1.1 = e.1 ∧ r2.1 = e.2 ∧
          ((r1.2.2 = e.2 ∧ r1.2.1 < r2.2.1) ∨ (r2.2.2 = e.1 ∧ r2.2.1 < r1.2.1)) := by
      intro e he
      let u : Fin n := ⟨e.1, (hsimp e he).1⟩
      let v : Fin n := ⟨e.2, (hsimp e he).2.1⟩
      have huA : u.val ∈ activeNat := (hact_mem e.1).mpr ⟨e, he, Or.inl rfl⟩
      have hvA : v.val ∈ activeNat := (hact_mem e.2).mpr ⟨e, he, Or.inr rfl⟩
      by_cases huS : u ∈ S
      · exact Or.inl ((hdel_mem e.1).mpr ⟨u, huS, rfl, huA⟩)
      · by_cases hvS : v ∈ S
        · exact Or.inr (Or.inl ((hdel_mem e.2).mpr ⟨v, hvS, rfl, hvA⟩))
        · right; right
          have huU : u ∈ U := (hmemU u).mpr ⟨huA, huS⟩
          have hvU : v ∈ U := (hmemU v).mpr ⟨hvA, hvS⟩
          have huvH : Hsub.Adj u v :=
            ⟨huU, hvU, ⟨fun h => (hsimp e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩⟩
          refine ⟨(u.val, t u, p u), List.mem_map_of_mem ((Finset.mem_sort _).mpr huU),
            (v.val, t v, p v), List.mem_map_of_mem ((Finset.mem_sort _).mpr hvU), rfl, rfl,
            hadjU u huU v hvU huvH⟩
    -- 3. Package certificate and prove quadratic bit-length bound.
    let cert : Cert := (dir, del, peel)
    refine ⟨bitEncode cert, ?_, ?_⟩
    · have hlen_dir_bits : (bitEncode dir).length ≤ L * (6 * L + 9) := by
        have h1 := list_encode_len_le dir (3 * L + 4) fun a ha => by
          obtain ⟨ha1, ha2, _⟩ := (hmem_dir a.1 a.2).mp ha
          have h1' := hvsize a.1 (Nat.le_of_lt ha1)
          have h2' := hvsize a.2 (Nat.le_of_lt ha2)
          rw [BinaryNatEncoding.bitEncode_pair_nat_length]
          omega
        have h2 : dir.length ≤ L := by omega
        calc (bitEncode dir).length
          _ ≤ dir.length * (2 * (3 * L + 4) + 1) := h1
          _ = dir.length * (6 * L + 9) := by ring
          _ ≤ L * (6 * L + 9) := Nat.mul_le_mul_right _ h2
      have hlen_del_bits : (bitEncode del).length ≤ (2 * L) * (2 * L + 3) := by
        have h1 := list_encode_len_le del (L + 1) fun v hv => by
          rw [BinaryNatEncoding.length_bitEncode]
          exact hvsize v (Nat.le_of_lt (hdel_lt v hv))
        calc (bitEncode del).length
          _ ≤ del.length * (2 * (L + 1) + 1) := h1
          _ = del.length * (2 * L + 3) := by ring
          _ ≤ (2 * L) * (2 * L + 3) := Nat.mul_le_mul_right _ hdel_len_act
      have hlen_peel_bits : (bitEncode peel).length ≤ (2 * L) * (14 * L + 11) := by
        have h1 := list_encode_len_le peel (7 * L + 5) fun row hrow => by
          obtain ⟨u, huL, rfl⟩ := List.mem_map.mp hrow
          have huU : u ∈ U := (Finset.mem_sort _).mp huL
          obtain ⟨htu, hpu⟩ := hbd u huU
          have hvsz : u.val.size ≤ L + 1 := hvsize u.val (Nat.le_of_lt u.isLt)
          have htsz : (t u).size ≤ 2 * L :=
            (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
          have hpsz : (p u).size ≤ L + 1 := hvsize (p u) hpu
          change (delimit (bitEncode u.val) ++
            (delimit (bitEncode (t u)) ++ bitEncode (p u))).length ≤ _
          simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
          omega
        calc (bitEncode peel).length
          _ ≤ peel.length * (2 * (7 * L + 5) + 1) := h1
          _ = peel.length * (14 * L + 11) := by ring
          _ ≤ (2 * L) * (14 * L + 11) := Nat.mul_le_mul_right _ hpeel_len
      have htot : (bitEncode cert).length =
          2 * (bitEncode dir).length + 2 * (bitEncode del).length +
            (bitEncode peel).length + 2 := by
        change (delimit (bitEncode dir) ++
          (delimit (bitEncode del) ++ bitEncode peel)).length = _
        simp only [List.length_append, length_delimit]
        omega
      rw [htot]
      nlinarith only [hlen_dir_bits, hlen_del_bits, hlen_peel_bits]
    · exact (verify_decoded_iff hx (bitDecode_bitEncode cert)).mpr
        ⟨hsimp, ⟨hlen_dir, hpw_dir, hbound_dir, hsub_dir, htr_dir⟩,
          ⟨hdel_len_K, hdel_lt⟩, hpeel_cons, hpeel_cov⟩

/-- **FEEDBACK VERTEX SET on comparability graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetComparability_mem_NP :
    feedbackVertexSetComparabilityDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 100 * (Polynomial.X + Polynomial.C 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X]
  exact ⟨fun h => complete h, fun ⟨_, _, hv⟩ => sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetComparability
