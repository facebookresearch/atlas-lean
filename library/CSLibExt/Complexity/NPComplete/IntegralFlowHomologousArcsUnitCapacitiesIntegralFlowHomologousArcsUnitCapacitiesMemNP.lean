/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacitiesDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Unit-capacity integral flow with homologous arcs belongs to NP

`integralFlowHomologousArcsUnitCapacities_mem_NP` uses a certificate listing the arcs carrying
one unit of flow, together with a unary count of the net inflow at the sink. The verifier checks
that the listed arcs are distinct arcs of the graph, that the two arcs of every homologous pair
are both listed or both unlisted, and balance at the endpoints of the arcs. Isolated vertices
contribute zero, even when the binary vertex count is large.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities

open IntegralFlowHomologousArcs
  (IntegralFlowHomologousArcsInstance IntegralFlowHomologousArcsFeasible arcs capacity)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend unframeBits unframeBits_encode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open scoped BigOperators

section Helpers

private abbrev Bits := List Bool
private abbrev Arc := ℕ × ℕ
private abbrev Rec := ℕ × ℕ × ℕ
private abbrev Certificate := List Arc × List ℕ

private theorem polyAnd {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => f x && g x := combine Bool.and hf hg

private theorem polyOr {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => f x || g x := combine Bool.or hf hg

private theorem polyFirst {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime fun s => firstFrame (f s) := h.comp polyFirstFrame

private theorem polyAfter {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime fun s => afterFrame (f s) := h.comp polyAfterFrame

private theorem polyEmpty {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime fun s => (f s).isEmpty := h.comp polyIsEmpty

private theorem polyTrue : IsPolyTime (fun _ : Bits => true) := polyHead (polyConst [true])

/-- One scan step over a list of frames. A matching payload adds one empty frame to the count. -/
private def countStep (P : Bits → Bits → Bool) (s : Bits) : Bits :=
  let c := firstFrame s
  let count := firstFrame (afterFrame s)
  let xs := afterFrame (afterFrame s)
  delimit c ++ (delimit
    (if !xs.isEmpty && P c (firstFrame xs) then false :: count else count) ++ afterFrame xs)

private def countFrames (P : Bits → Bits → Bool) (c xs : Bits) : Bits :=
  let s := delimit c ++ (delimit [] ++ xs)
  firstFrame (afterFrame ((countStep P) ^[(bitEncode s).length + 1] s))

private theorem polyCountFrames {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {c xs : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime xs) :
    IsPolyTime fun s => countFrames P (c s) (xs s) := by
  have hC := polyFirstFrame
  have hTail := polyAfter polyAfterFrame
  have hCount := polyFirst polyAfterFrame
  have hP' := (polyPack hC (polyFirst hTail)).comp hP
  have hTest : IsPolyTime fun s =>
      !(afterFrame (afterFrame s)).isEmpty &&
        P (firstFrame s) (firstFrame (afterFrame (afterFrame s))) := by
    apply polyAnd (polyNotB (polyEmpty hTail))
    change IsPolyTime ((fun s => P (firstFrame s) (afterFrame s)) ∘
      fun s => delimit (firstFrame s) ++ firstFrame (afterFrame (afterFrame s))) at hP'
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using hP'
  have hStep : IsPolyTime (countStep P) :=
    polyPack hC (polyPack (polyIte hTest (polyAppend (polyConst [false]) hCount) hCount)
      (polyAfter hTail))
  have hIter := hStep.iterate 12 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h₁ := length_frames s
    have h₂ := length_frames (afterFrame s)
    have h₃ := length_afterFrame_le (afterFrame (afterFrame s))
    simp only [countStep, List.length_append, length_delimit]
    split <;> (try simp only [List.length_cons]) <;> omega)
  exact ((polyPack hc (polyPack (polyConst []) hx)).comp hIter).comp (polyFirst polyAfterFrame)

private theorem countStep_iterate (P : Bits → Bits → Bool) (c : Bits)
    (xs : List Bits) (acc : Bits) (k : ℕ) (hk : xs.length ≤ k) :
    (countStep P) ^[k] (delimit c ++ (delimit acc ++ (xs.map delimit).flatten)) =
      delimit c ++ (delimit (List.replicate (xs.countP (P c)) false ++ acc) ++ []) := by
  induction k generalizing xs acc with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      have he : countStep P (delimit c ++ (delimit acc ++ [])) =
          delimit c ++ (delimit acc ++ []) := by
        simp only [countStep, firstFrame_delimit, afterFrame_delimit]
        rfl
      rw [show (([] : List Bits).map delimit).flatten = [] from rfl, he]
      simpa using ih [] acc (by simp)
    | cons p xs =>
      have hl : xs.length ≤ k := by simpa using hk
      have he : (delimit p ++ (xs.map delimit).flatten).isEmpty = false := by
        cases p <;> rfl
      have hstep : countStep P (delimit c ++
          (delimit acc ++ (delimit p ++ (xs.map delimit).flatten))) =
          delimit c ++ (delimit (if P c p then false :: acc else acc) ++
            (xs.map delimit).flatten) := by
        simp only [countStep, firstFrame_delimit, afterFrame_delimit, he, Bool.not_false,
          Bool.true_and]
      simp only [List.map_cons, List.flatten_cons, hstep, List.countP_cons]
      cases hp : P c p with
      | false => simpa [hp] using ih xs acc hl
      | true =>
        simpa [hp, List.replicate_succ', List.append_assoc] using ih xs (false :: acc) hl

private theorem countFrames_decode {α : Type} [BitstringEncoding α]
    {P : Bits → Bits → Bool} {c xs : Bits} {as : List α} {Q : α → Bool}
    (hx : bitDecode xs = some as) (hP : ∀ p a, bitDecode p = some a → P c p = Q a) :
    countFrames P c xs = List.replicate (as.countP Q) false := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨ps, hp, hd⟩ := Option.bind_eq_some_iff.mp hx
  have hlen := blocks_length_le hp
  have hcount : ps.countP (P c) = as.countP Q := by
    have h := List.mapM_eq_some_iff_forall₂.mp hd
    clear hx hp hd hlen
    induction h with
    | nil => rfl
    | cons hpa _ ih => simp [List.countP_cons, hP _ _ hpa, ih]
  unfold countFrames
  dsimp only
  rw [blocks_decode_sound hp]
  rw [countStep_iterate _ _ _ _ _ (by
    rw [← blocks_decode_sound hp, length_bitEncode_bits]
    simp only [List.length_append, length_delimit, List.length_nil]
    omega)]
  rw [afterFrame_delimit, firstFrame_delimit]
  simp [hcount]

private def lengthEq (xs ys : Bits) : Bool :=
  all2 (fun _ _ _ => true) [] xs ys

private theorem polyLengthEq {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => lengthEq (f s) (g s) :=
  polyAll2 polyTrue (polyConst []) hf hg

private theorem zeroFrames (k : ℕ) :
    bitEncode (List.replicate k (0 : ℕ)) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change [false] ++ bitEncode (List.replicate k (0 : ℕ)) = _
    rw [ih, List.replicate_succ]
    rfl

private theorem decode_zero_append {w : Bits} {l : List ℕ} (h : bitDecode w = some l) (k : ℕ) :
    bitDecode (List.replicate k false ++ w) = some (List.replicate k 0 ++ l) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    change bitDecode (α := List ℕ) (delimit [] ++ (List.replicate k false ++ w)) = _
    rw [decode_list_delimit, ih]
    rfl

private theorem lengthEq_zero_append {w : Bits} {l : List ℕ} (h : bitDecode w = some l)
    (k j : ℕ) :
    lengthEq (List.replicate k false) (List.replicate j false ++ w) =
      decide (k = j + l.length) := by
  rw [← zeroFrames k]
  rw [lengthEq, all2_decode (bitDecode_bitEncode _) (decode_zero_append h j)
    (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)]
  simp

private theorem lengthEq_zero (k j : ℕ) :
    lengthEq (List.replicate k false) (List.replicate j false) = decide (k = j) := by
  simpa using lengthEq_zero_append (w := []) (l := []) rfl k j

private def arcEq (a b : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private theorem nat_decoded {b : Bits} {n : ℕ} (h : bitDecode b = some n) :
    decodeNat b = n := Option.some.inj h

private theorem arcEq_decode {a b : Bits} {u v : Arc}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v) :
    arcEq a b = decide (u = v) := by
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  simp [arcEq, nat_decoded ha₁, nat_decoded ha₂, nat_decoded hb₁, nat_decoded hb₂, Bool.decide_and]

private def arcIn (A a : Bits) : Bool := anyF arcEq a A

private theorem arcIn_decode {A a : Bits} {L : List Arc} {e : Arc}
    (hA : bitDecode A = some L) (ha : bitDecode a = some e) :
    arcIn A a = decide (e ∈ L) := by
  rw [arcIn, anyF_decode hA (fun _ _ hb => arcEq_decode ha hb)]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

private def onceRaw (A a : Bits) : Bool := lengthEq (countFrames arcEq a A) [false]

private theorem onceRaw_decode {A a : Bits} {L : List Arc} {e : Arc}
    (hA : bitDecode A = some L) (ha : bitDecode a = some e) :
    onceRaw A a = decide (L.count e = 1) := by
  rw [onceRaw, countFrames_decode hA (fun _ _ hb => arcEq_decode ha hb)]
  have hcount : L.countP (fun b => decide (e = b)) = L.count e := by
    rw [List.count_eq_countP]
    congr 1
    funext b
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    exact ⟨Eq.symm, Eq.symm⟩
  rw [hcount]
  exact lengthEq_zero (L.count e) 1

/-- Compares an encoded arc `(u, v)` with the endpoints of an encoded record `(u', v', c)`. -/
private def recArcEq (a r : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame r)) &&
    decide (decodeNat (afterFrame a) = decodeNat (firstFrame (afterFrame r)))

private theorem recArcEq_decode {a r : Bits} {e : Arc} {q : Rec}
    (ha : bitDecode a = some e) (hr : bitDecode r = some q) :
    recArcEq a r = decide (e = (q.1, q.2.1)) := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨q₁, q₂, q₃⟩ := q
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hr₁, hr'⟩ := decode_pair_fields hr
  obtain ⟨hr₂, -⟩ := decode_pair_fields hr'
  simp [recArcEq, nat_decoded ha₁, nat_decoded ha₂, nat_decoded hr₁, nat_decoded hr₂,
    Bool.decide_and]

private def recIn (A a : Bits) : Bool := anyF recArcEq a A

private theorem recIn_decode {A a : Bits} {L : List Rec} {e : Arc}
    (hA : bitDecode A = some L) (ha : bitDecode a = some e) :
    recIn A a = decide (e ∈ L.map fun q => (q.1, q.2.1)) := by
  rw [recIn, anyF_decode hA (fun _ _ hb => recArcEq_decode ha hb)]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]
  exact ⟨fun ⟨q, hq, he⟩ => ⟨q, hq, he.symm⟩, fun ⟨q, hq, he⟩ => ⟨q, hq, he.symm⟩⟩

/-- Compares the endpoints of two encoded records. -/
private def recRecEq (r r' : Bits) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame r')) &&
    decide (decodeNat (firstFrame (afterFrame r)) = decodeNat (firstFrame (afterFrame r')))

private theorem recRecEq_decode {r r' : Bits} {q q' : Rec}
    (hr : bitDecode r = some q) (hr' : bitDecode r' = some q') :
    recRecEq r r' = decide ((q.1, q.2.1) = (q'.1, q'.2.1)) := by
  obtain ⟨q₁, q₂, q₃⟩ := q
  obtain ⟨p₁, p₂, p₃⟩ := q'
  obtain ⟨hr₁, hrt⟩ := decode_pair_fields hr
  obtain ⟨hr₂, -⟩ := decode_pair_fields hrt
  obtain ⟨hp₁, hpt⟩ := decode_pair_fields hr'
  obtain ⟨hp₂, -⟩ := decode_pair_fields hpt
  simp [recRecEq, nat_decoded hr₁, nat_decoded hr₂, nat_decoded hp₁, nat_decoded hp₂,
    Bool.decide_and]

private def recOnce (A r : Bits) : Bool := lengthEq (countFrames recRecEq r A) [false]

private theorem recOnce_decode {A r : Bits} {L : List Rec} {q : Rec}
    (hA : bitDecode A = some L) (hr : bitDecode r = some q) :
    recOnce A r = decide ((L.map fun b => (b.1, b.2.1)).count (q.1, q.2.1) = 1) := by
  rw [recOnce, countFrames_decode hA (fun _ _ hb => recRecEq_decode hr hb)]
  have hcount : L.countP (fun b => decide ((q.1, q.2.1) = (b.1, b.2.1))) =
      (L.map fun b => (b.1, b.2.1)).count (q.1, q.2.1) := by
    rw [List.count_eq_countP, List.countP_map]
    congr 1
    funext b
    apply Bool.eq_iff_iff.mpr
    rw [Function.comp_apply, beq_iff_eq, decide_eq_true_eq]
    exact ⟨Eq.symm, Eq.symm⟩
  rw [hcount]
  exact lengthEq_zero _ 1

private def arcWellFormedRaw (c r : Bits) : Bool :=
  decide (decodeNat (firstFrame r) < decodeNat (firstFrame c)) &&
    decide (decodeNat (firstFrame (afterFrame r)) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (firstFrame r) = decodeNat (firstFrame (afterFrame r))) &&
    decide (decodeNat (afterFrame (afterFrame r)) = 1) &&
    recOnce (afterFrame c) r

private def homWellFormedRaw (A h : Bits) : Bool :=
  recIn A (firstFrame h) && recIn A (afterFrame h)

private def wellFormedRaw (N A S T R H : Bits) : Bool :=
  allF arcWellFormedRaw (delimit N ++ A) A &&
    decide (decodeNat S < decodeNat N) && decide (decodeNat T < decodeNat N) &&
    decide (0 < decodeNat R) && allF homWellFormedRaw A H

private def homFlowRaw (F h : Bits) : Bool :=
  (arcIn F (firstFrame h) && arcIn F (afterFrame h)) ||
    (!arcIn F (firstFrame h) && !arcIn F (afterFrame h))

private def endpointEq (incoming : Bool) (v a : Bits) : Bool :=
  decide (decodeNat v = decodeNat (if incoming then afterFrame a else firstFrame a))

private def balancedRaw (c v : Bits) : Bool :=
  let F := afterFrame (afterFrame c)
  decide (decodeNat v = decodeNat (firstFrame c)) ||
    decide (decodeNat v = decodeNat (firstFrame (afterFrame c))) ||
    lengthEq (countFrames (endpointEq true) v F) (countFrames (endpointEq false) v F)

private def arcBalancedRaw (c r : Bits) : Bool :=
  balancedRaw c (firstFrame r) && balancedRaw c (firstFrame (afterFrame r))

private def feasibleRaw (A S T R H F K : Bits) : Bool :=
  allF recIn A F && allF onceRaw F F && allF homFlowRaw F H &&
    allF arcBalancedRaw (delimit S ++ (delimit T ++ F)) A &&
    lengthEq (countFrames (endpointEq true) T F) (countFrames (endpointEq false) T F ++ K) &&
    frameLt R (false :: K)

private def tailFrames (k : ℕ) (x : Bits) : Bits := afterFrame^[k] x

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let N := firstFrame x
  let A := firstFrame (tailFrames 1 x)
  let S := firstFrame (tailFrames 2 x)
  let T := firstFrame (tailFrames 3 x)
  let R := firstFrame (tailFrames 4 x)
  let H := tailFrames 5 x
  (bitDecode (α := IntegralFlowHomologousArcsInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    wellFormedRaw N A S T R H && feasibleRaw A S T R H (firstFrame w) (afterFrame w)

private theorem polyArcEq : IsPolyTime fun s => arcEq (firstFrame s) (afterFrame s) :=
  polyAnd (polyNatEq (polyFirst polyFirstFrame) (polyFirst polyAfterFrame))
    (polyNatEq (polyAfter polyFirstFrame) (polyAfter polyAfterFrame))

private theorem polyArcIn {A a : Bits → Bits} (hA : IsPolyTime A) (ha : IsPolyTime a) :
    IsPolyTime fun s => arcIn (A s) (a s) := polyAnyF polyArcEq ha hA

private theorem polyOnce {A a : Bits → Bits} (hA : IsPolyTime A) (ha : IsPolyTime a) :
    IsPolyTime fun s => onceRaw (A s) (a s) :=
  polyLengthEq (polyCountFrames polyArcEq ha hA) (polyConst [false])

private theorem polyRecArcEq : IsPolyTime fun s => recArcEq (firstFrame s) (afterFrame s) :=
  polyAnd (polyNatEq (polyFirst polyFirstFrame) (polyFirst polyAfterFrame))
    (polyNatEq (polyAfter polyFirstFrame) (polyFirst (polyAfter polyAfterFrame)))

private theorem polyRecIn {A a : Bits → Bits} (hA : IsPolyTime A) (ha : IsPolyTime a) :
    IsPolyTime fun s => recIn (A s) (a s) := polyAnyF polyRecArcEq ha hA

private theorem polyRecRecEq : IsPolyTime fun s => recRecEq (firstFrame s) (afterFrame s) :=
  polyAnd (polyNatEq (polyFirst polyFirstFrame) (polyFirst polyAfterFrame))
    (polyNatEq (polyFirst (polyAfter polyFirstFrame)) (polyFirst (polyAfter polyAfterFrame)))

private theorem polyRecOnce {A r : Bits → Bits} (hA : IsPolyTime A) (hr : IsPolyTime r) :
    IsPolyTime fun s => recOnce (A s) (r s) :=
  polyLengthEq (polyCountFrames polyRecRecEq hr hA) (polyConst [false])

private theorem polyWellFormed {N A S T R H : Bits → Bits}
    (hN : IsPolyTime N) (hA : IsPolyTime A) (hS : IsPolyTime S) (hT : IsPolyTime T)
    (hR : IsPolyTime R) (hH : IsPolyTime H) :
    IsPolyTime fun s => wellFormedRaw (N s) (A s) (S s) (T s) (R s) (H s) := by
  have hF := polyFirstFrame
  have hD := polyAfterFrame
  have hArc : IsPolyTime fun s => arcWellFormedRaw (firstFrame s) (afterFrame s) :=
    polyAnd (polyAnd (polyAnd (polyAnd
      (polyNatLt (polyFirst hD) (polyFirst hF))
      (polyNatLt (polyFirst (polyAfter hD)) (polyFirst hF)))
      (polyNotB (polyNatEq (polyFirst hD) (polyFirst (polyAfter hD)))))
      (polyNatEq (polyAfter (polyAfter hD)) (polyConst (encodeNat 1))))
      (polyRecOnce (polyAfter hF) hD)
  have hHom : IsPolyTime fun s => homWellFormedRaw (firstFrame s) (afterFrame s) :=
    polyAnd (polyRecIn hF (polyFirst hD)) (polyRecIn hF (polyAfter hD))
  exact polyAnd (polyAnd (polyAnd (polyAnd
    (polyAllF hArc (polyPack hN hA) hA) (polyNatLt hS hN)) (polyNatLt hT hN))
    (polyNatLt (polyConst []) hR)) (polyAllF hHom hA hH)

private theorem polyEndpoint (incoming : Bool) :
    IsPolyTime fun s => endpointEq incoming (firstFrame s) (afterFrame s) := by
  cases incoming
  · exact polyNatEq polyFirstFrame (polyFirst polyAfterFrame)
  · exact polyNatEq polyFirstFrame (polyAfter polyAfterFrame)

private theorem polyBalanced {c v : Bits → Bits} (hc : IsPolyTime c) (hv : IsPolyTime v) :
    IsPolyTime fun s => balancedRaw (c s) (v s) :=
  polyOr (polyOr (polyNatEq hv (polyFirst hc)) (polyNatEq hv (polyFirst (polyAfter hc))))
    (polyLengthEq (polyCountFrames (polyEndpoint true) hv (polyAfter (polyAfter hc)))
      (polyCountFrames (polyEndpoint false) hv (polyAfter (polyAfter hc))))

private theorem polyFeasible {A S T R H F K : Bits → Bits}
    (hA : IsPolyTime A) (hS : IsPolyTime S) (hT : IsPolyTime T) (hR : IsPolyTime R)
    (hH : IsPolyTime H) (hF : IsPolyTime F) (hK : IsPolyTime K) :
    IsPolyTime fun s => feasibleRaw (A s) (S s) (T s) (R s) (H s) (F s) (K s) := by
  have hFirst := polyFirstFrame
  have hAfter := polyAfterFrame
  have hIn₁ := polyArcIn hFirst (polyFirst hAfter)
  have hIn₂ := polyArcIn hFirst (polyAfter hAfter)
  have hHom : IsPolyTime fun s => homFlowRaw (firstFrame s) (afterFrame s) :=
    polyOr (polyAnd hIn₁ hIn₂) (polyAnd (polyNotB hIn₁) (polyNotB hIn₂))
  have hBalanced : IsPolyTime fun s => arcBalancedRaw (firstFrame s) (afterFrame s) :=
    polyAnd (polyBalanced hFirst (polyFirst hAfter))
      (polyBalanced hFirst (polyFirst (polyAfter hAfter)))
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd
    (polyAllF (polyRecIn hFirst hAfter) hA hF) (polyAllF (polyOnce hFirst hAfter) hF hF))
    (polyAllF hHom hF hH)) (polyAllF hBalanced (polyPack hS (polyPack hT hF)) hA))
    (polyLengthEq (polyCountFrames (polyEndpoint true) hT hF)
      (polyAppend (polyCountFrames (polyEndpoint false) hT hF) hK)))
    (polyFrameLt hR (polyAppend (polyConst [false]) hK))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX : IsPolyTime fun s => unframeBits (firstFrame s) := polyFirstFrame.comp hu
  have hW : IsPolyTime fun s => unframeBits (afterFrame s) := polyAfterFrame.comp hu
  have h₁ := polyAfter hX
  have h₂ := polyAfter h₁
  have h₃ := polyAfter h₂
  have h₄ := polyAfter h₃
  have hH := polyAfter h₄
  have hArc : PolyDecodable Arc := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hRec : PolyDecodable Rec :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hInst : PolyDecodable IntegralFlowHomologousArcsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hRec)
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat
          (polyDecodable_list (polyDecodable_prod hArc hArc))))))
  have hCert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list hArc) (polyDecodable_list polyDecodable_nat)
  have h := polyAnd (polyAnd (polyAnd (hInst _ hX) (hCert _ hW))
    (polyWellFormed (polyFirst hX) (polyFirst h₁) (polyFirst h₂) (polyFirst h₃) (polyFirst h₄) hH))
    (polyFeasible (polyFirst h₁) (polyFirst h₂) (polyFirst h₃) (polyFirst h₄) hH
      (polyFirst hW) (polyAfter hW))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem nodup_iff_once (A : List Arc) :
    A.Nodup ↔ ∀ a ∈ A, A.count a = 1 :=
  List.nodup_iff_count_of_mem

private theorem wellFormedRaw_correct {N A S T R H : Bits} {n s t r : ℕ}
    {recs : List Rec} {homs : List (Arc × Arc)}
    (hn : bitDecode N = some n) (ha : bitDecode A = some recs) (hs : bitDecode S = some s)
    (ht : bitDecode T = some t) (hr : bitDecode R = some r) (hh : bitDecode H = some homs) :
    wellFormedRaw N A S T R H = true ↔ WellFormed (n, recs, s, t, r, homs) := by
  have hArc (p : Bits) (q : Rec) (hp : bitDecode p = some q) :
      arcWellFormedRaw (delimit N ++ A) p =
        (decide (q.1 < n) && decide (q.2.1 < n) && !decide (q.1 = q.2.1) &&
          decide (q.2.2 = 1) &&
          decide ((recs.map fun b => (b.1, b.2.1)).count (q.1, q.2.1) = 1)) := by
    obtain ⟨q₁, q₂, q₃⟩ := q
    obtain ⟨h₁, h'⟩ := decode_pair_fields hp
    obtain ⟨h₂, h₃⟩ := decode_pair_fields h'
    simp only [arcWellFormedRaw, firstFrame_delimit, afterFrame_delimit, nat_decoded hn,
      nat_decoded h₁, nat_decoded h₂, nat_decoded h₃, recOnce_decode ha hp]
  have hHom (p : Bits) (h : Arc × Arc) (hp : bitDecode p = some h) :
      homWellFormedRaw A p =
        (decide (h.1 ∈ recs.map fun q => (q.1, q.2.1)) &&
          decide (h.2 ∈ recs.map fun q => (q.1, q.2.1))) := by
    obtain ⟨e₁, e₂⟩ := h
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    simp only [homWellFormedRaw, recIn_decode ha h₁, recIn_decode ha h₂]
  simp only [wellFormedRaw, allF_decode ha hArc, allF_decode hh hHom,
    nat_decoded hn, nat_decoded hs, nat_decoded ht, nat_decoded hr, Bool.and_eq_true,
    Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
    decide_eq_false_iff_not, WellFormed, IntegralFlowHomologousArcs.WellFormed, arcs,
    nodup_iff_once, List.forall_mem_map]
  constructor
  · rintro ⟨⟨⟨⟨hA, hS⟩, hT⟩, hR⟩, hH⟩
    refine ⟨⟨⟨fun q hq => (hA q hq).2, fun q hq => ?_⟩, fun q hq => ?_, hS, hT, hR, hH⟩,
      fun q hq => (hA q hq).1.2⟩
    · obtain ⟨⟨⟨⟨h₁, h₂⟩, hne⟩, -⟩, -⟩ := hA q hq
      exact ⟨h₁, h₂, hne⟩
    · rw [(hA q hq).1.2]
      exact Nat.one_pos
  · rintro ⟨⟨⟨hnodup, hA⟩, -, hS, hT, hR, hH⟩, hunit⟩
    refine ⟨⟨⟨⟨fun q hq => ?_, hS⟩, hT⟩, hR⟩, hH⟩
    obtain ⟨h₁, h₂, hne⟩ := hA q hq
    exact ⟨⟨⟨⟨h₁, h₂⟩, hne⟩, hunit q hq⟩, hnodup q hq⟩

private def inCount (F : List Arc) (v : ℕ) : ℕ := F.countP fun a => decide (v = a.2)

private def outCount (F : List Arc) (v : ℕ) : ℕ := F.countP fun a => decide (v = a.1)

private abbrev Balanced (F : List Arc) (s t v : ℕ) : Prop :=
  v = s ∨ v = t ∨ inCount F v = outCount F v

private def SparseFlow (i : IntegralFlowHomologousArcsInstance) (F : List Arc) (k : ℕ) : Prop :=
  F ⊆ arcs i ∧ F.Nodup ∧ (∀ h ∈ i.2.2.2.2.2, (h.1 ∈ F ↔ h.2 ∈ F)) ∧
    (∀ a ∈ i.2.1, Balanced F i.2.2.1 i.2.2.2.1 a.1 ∧
      Balanced F i.2.2.1 i.2.2.2.1 a.2.1) ∧
    inCount F i.2.2.2.1 = outCount F i.2.2.2.1 + k ∧ i.2.2.2.2.1 ≤ k

private theorem inCount_decode {F v : Bits} {arcs : List Arc} {n : ℕ}
    (hF : bitDecode F = some arcs) (hv : bitDecode v = some n) :
    countFrames (endpointEq true) v F = List.replicate (inCount arcs n) false := by
  apply countFrames_decode hF
  intro p a hp
  obtain ⟨u, w⟩ := a
  simp [endpointEq, nat_decoded hv, nat_decoded (decode_pair_fields hp).2]

private theorem outCount_decode {F v : Bits} {arcs : List Arc} {n : ℕ}
    (hF : bitDecode F = some arcs) (hv : bitDecode v = some n) :
    countFrames (endpointEq false) v F = List.replicate (outCount arcs n) false := by
  apply countFrames_decode hF
  intro p a hp
  obtain ⟨u, w⟩ := a
  simp [endpointEq, nat_decoded hv, nat_decoded (decode_pair_fields hp).1]

private def indicator {n : ℕ} (F : List Arc) (u v : Fin n) : ℕ :=
  if (u.val, v.val) ∈ F then 1 else 0

private theorem sum_eq_count {α : Type} [Fintype α] (e : α ↪ Arc)
    {F : List Arc} (hF : F.Nodup) (P : Arc → Bool)
    (hP : ∀ a ∈ F, P a = true → ∃ u, e u = a) :
    (∑ u, if e u ∈ F ∧ P (e u) = true then 1 else 0 : ℕ) = F.countP P := by
  classical
  rw [← Finset.sum_filter, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hF.filter P)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  refine Finset.card_bij (fun u _ => e u) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro u hu
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter]
      using hu
  · intro a ha
    have hm := List.mem_filter.mp (List.mem_toFinset.mp ha)
    obtain ⟨u, rfl⟩ := hP a hm.1 hm.2
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩

private theorem inCount_eq_sum {n : ℕ} {F : List Arc} (hF : F.Nodup)
    (hrange : ∀ a ∈ F, a.1 < n ∧ a.2 < n) (v : Fin n) :
    (∑ u, indicator F u v) = inCount F v.val := by
  let e : Fin n ↪ Arc := ⟨fun u => (u.val, v.val), fun _ _ h => Fin.ext (congrArg Prod.fst h)⟩
  refine Eq.trans ?_ (sum_eq_count e hF _ ?_)
  · apply Finset.sum_congr rfl
    intro u _
    change (if (u.val, v.val) ∈ F then (1 : ℕ) else 0) =
      (if (u.val, v.val) ∈ F ∧ decide (v.val = v.val) = true then 1 else 0)
    simp
  · rintro ⟨u, w⟩ ha he
    have hv : v.val = w := of_decide_eq_true he
    exact ⟨⟨u, (hrange _ ha).1⟩, Prod.ext rfl hv⟩

private theorem outCount_eq_sum {n : ℕ} {F : List Arc} (hF : F.Nodup)
    (hrange : ∀ a ∈ F, a.1 < n ∧ a.2 < n) (v : Fin n) :
    (∑ u, indicator F v u) = outCount F v.val := by
  let e : Fin n ↪ Arc := ⟨fun u => (v.val, u.val), fun _ _ h => Fin.ext (congrArg Prod.snd h)⟩
  refine Eq.trans ?_ (sum_eq_count e hF _ ?_)
  · apply Finset.sum_congr rfl
    intro u _
    change (if (v.val, u.val) ∈ F then (1 : ℕ) else 0) =
      (if (v.val, u.val) ∈ F ∧ decide (v.val = v.val) = true then 1 else 0)
    simp
  · rintro ⟨u, w⟩ ha he
    have hv : v.val = u := of_decide_eq_true he
    exact ⟨⟨w, (hrange _ ha).2⟩, Prod.ext hv rfl⟩

private theorem bool_iff (p q : Prop) [Decidable p] [Decidable q] :
    (decide p && decide q || !decide p && !decide q) = decide (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem feasibleRaw_correct {A S T R H F K : Bits} {n s t r : ℕ}
    {recs : List Rec} {homs : List (Arc × Arc)} {flow : List Arc} {net : List ℕ}
    (ha : bitDecode A = some recs) (hs : bitDecode S = some s)
    (ht : bitDecode T = some t) (hr : bitDecode R = some r) (hh : bitDecode H = some homs)
    (hf : bitDecode F = some flow) (hk : bitDecode K = some net) :
    feasibleRaw A S T R H F K = true ↔
      SparseFlow (n, recs, s, t, r, homs) flow net.length := by
  have hHom (p : Bits) (h : Arc × Arc) (hp : bitDecode p = some h) :
      homFlowRaw F p = decide (h.1 ∈ flow ↔ h.2 ∈ flow) := by
    obtain ⟨e₁, e₂⟩ := h
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    rw [homFlowRaw, arcIn_decode hf h₁, arcIn_decode hf h₂, bool_iff]
  have hBalance (p : Bits) (v : ℕ) (hp : bitDecode p = some v) :
      balancedRaw (delimit S ++ (delimit T ++ F)) p = decide (Balanced flow s t v) := by
    simp only [balancedRaw, firstFrame_delimit, afterFrame_delimit, nat_decoded hp,
      nat_decoded hs, nat_decoded ht, inCount_decode hf hp, outCount_decode hf hp,
      lengthEq_zero]
    exact Bool.or_assoc _ _ _
  have hArc (p : Bits) (q : Rec) (hp : bitDecode p = some q) :
      arcBalancedRaw (delimit S ++ (delimit T ++ F)) p =
        (decide (Balanced flow s t q.1) && decide (Balanced flow s t q.2.1)) := by
    obtain ⟨u, v, c⟩ := q
    obtain ⟨h₁, h'⟩ := decode_pair_fields hp
    obtain ⟨h₂, -⟩ := decode_pair_fields h'
    exact congrArg₂ (· && ·) (hBalance _ _ h₁) (hBalance _ _ h₂)
  have hReq : frameLt R (false :: K) = decide (r ≤ net.length) := by
    change frameLt R (List.replicate 1 false ++ K) = _
    rw [frameLt_decode (decode_zero_append hk 1), nat_decoded hr]
    simp
  simp only [feasibleRaw, allF_decode hf (fun _ _ he => recIn_decode ha he),
    allF_decode hf (fun _ _ he => onceRaw_decode hf he), allF_decode hh hHom,
    allF_decode ha hArc, inCount_decode hf ht, outCount_decode hf ht, lengthEq_zero_append hk,
    hReq, SparseFlow, arcs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    nodup_iff_once]
  tauto

private theorem verify_correct {x w : Bits} {i : IntegralFlowHomologousArcsInstance}
    {c : Certificate} (hi : bitDecode x = some i) (hc : bitDecode w = some c) :
    verify (x, w) = true ↔ WellFormed i ∧ SparseFlow i c.1 c.2.length := by
  obtain ⟨n, A, s, t, r, H⟩ := i
  obtain ⟨F, K⟩ := c
  obtain ⟨hn, hi₁⟩ := decode_pair_fields hi
  obtain ⟨ha, hi₂⟩ := decode_pair_fields hi₁
  obtain ⟨hs, hi₃⟩ := decode_pair_fields hi₂
  obtain ⟨ht, hi₄⟩ := decode_pair_fields hi₃
  obtain ⟨hr, hh⟩ := decode_pair_fields hi₄
  obtain ⟨hf, hk⟩ := decode_pair_fields hc
  simp only [verify, hi, hc, Option.isSome_some, Bool.true_and, Bool.and_eq_true]
  exact and_congr (wellFormedRaw_correct hn ha hs ht hr hh)
    (feasibleRaw_correct ha hs ht hr hh hf hk)

private theorem mem_arcs {i : IntegralFlowHomologousArcsInstance} {a : Arc} :
    a ∈ arcs i ↔ ∃ q ∈ i.2.1, (q.1, q.2.1) = a := List.mem_map

private theorem getD_find (L : List Rec) (p : Rec → Bool) (hu : ∀ a ∈ L, a.2.2 = 1) :
    ((L.find? p).map fun a => a.2.2).getD 0 = if ∃ a ∈ L, p a = true then 1 else 0 := by
  rcases h : L.find? p with _ | q
  · have hn : ¬∃ a ∈ L, p a = true := fun ⟨a, ha, hp⟩ => List.find?_eq_none.mp h a ha hp
    simp [hn]
  · have hmem := List.mem_of_find?_eq_some h
    have hp : ∃ a ∈ L, p a = true := ⟨q, hmem, List.find?_some h⟩
    simp [hp, hu q hmem]

/-- With unit capacities, the capacity is the indicator of the arcs. -/
private theorem capacity_unit {i : IntegralFlowHomologousArcsInstance}
    (hu : ∀ a ∈ i.2.1, a.2.2 = 1) (u v : ℕ) :
    capacity i u v = if (u, v) ∈ arcs i then 1 else 0 := by
  have key : (∃ a ∈ i.2.1, a.1 = u ∧ a.2.1 = v) ↔ (u, v) ∈ arcs i := by
    rw [mem_arcs]
    simp only [Prod.mk.injEq]
  unfold capacity
  rw [getD_find _ _ hu]
  simp only [decide_eq_true_eq, key]

private theorem sparse_sound {i : IntegralFlowHomologousArcsInstance} {F : List Arc} {k : ℕ}
    (hw : WellFormed i) (h : SparseFlow i F k) : IntegralFlowHomologousArcsFeasible i := by
  obtain ⟨hsub, hnodup, hhom, hbal, hnet, hreq⟩ := h
  have hrange a (ha : a ∈ F) : a.1 < i.1 ∧ a.2 < i.1 :=
    ⟨(hw.1.1.2 a (hsub ha)).1, (hw.1.1.2 a (hsub ha)).2.1⟩
  let hs := hw.1.2.2.1
  let ht := hw.1.2.2.2.1
  refine ⟨hs, ht, indicator F, ⟨fun _ _ => Nat.cast_nonneg _, ?_, ?_⟩, ?_, ?_⟩
  · intro u v
    change ((indicator F u v : ℕ) : ℝ) ≤ (capacity i u v : ℝ)
    rw [capacity_unit hw.2]
    by_cases hm : ((u : ℕ), (v : ℕ)) ∈ F
    · simp [indicator, hm, hsub hm]
    · simp only [indicator, hm, ↓reduceIte, Nat.cast_zero]
      exact Nat.cast_nonneg _
  · intro v hvs hvt
    change (∑ u, ((indicator F u v : ℕ) : ℝ)) = ∑ w, ((indicator F v w : ℕ) : ℝ)
    rw [← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_inj]
    rw [inCount_eq_sum hnodup hrange, outCount_eq_sum hnodup hrange]
    have hv₁ : v.val ≠ i.2.2.1 := fun h => hvs (Fin.ext h)
    have hv₂ : v.val ≠ i.2.2.2.1 := fun h => hvt (Fin.ext h)
    have fromBalance : Balanced F i.2.2.1 i.2.2.2.1 v.val →
        inCount F v.val = outCount F v.val := by
      rintro (he | he | he)
      · exact (hv₁ he).elim
      · exact (hv₂ he).elim
      · exact he
    by_cases hEnd : ∃ a ∈ i.2.1, v.val = a.1 ∨ v.val = a.2.1
    · obtain ⟨a, ha, he | he⟩ := hEnd
      · exact fromBalance (he ▸ (hbal a ha).1)
      · exact fromBalance (he ▸ (hbal a ha).2)
    · have hn₁ : inCount F v.val = 0 := List.countP_eq_zero.mpr fun a ha he => by
        obtain ⟨q, hq, rfl⟩ := mem_arcs.mp (hsub ha)
        exact hEnd ⟨q, hq, Or.inr (of_decide_eq_true he)⟩
      have hn₂ : outCount F v.val = 0 := List.countP_eq_zero.mpr fun a ha he => by
        obtain ⟨q, hq, rfl⟩ := mem_arcs.mp (hsub ha)
        exact hEnd ⟨q, hq, Or.inl (of_decide_eq_true he)⟩
      rw [hn₁, hn₂]
  · intro h hh u v u' v' h₁ h₂
    have hiff := hhom h hh
    rw [← h₁, ← h₂] at hiff
    by_cases hm : ((u : ℕ), (v : ℕ)) ∈ F
    · simp only [indicator, hm, hiff.mp hm, ↓reduceIte]
    · have hm' : ((u' : ℕ), (v' : ℕ)) ∉ F := fun h => hm (hiff.mpr h)
      simp only [indicator, hm, hm', ↓reduceIte]
  · rw [← Nat.cast_sum, ← Nat.cast_sum, inCount_eq_sum hnodup hrange,
      outCount_eq_sum hnodup hrange]
    change (i.2.2.2.2.1 : ℝ) ≤ (inCount F i.2.2.2.1 : ℝ) - (outCount F i.2.2.2.1 : ℝ)
    have hk : (i.2.2.2.2.1 : ℝ) ≤ k := by exact_mod_cast hreq
    rw [hnet, Nat.cast_add]
    linarith

private theorem sparse_complete {i : IntegralFlowHomologousArcsInstance}
    (hw : WellFormed i) (h : IntegralFlowHomologousArcsFeasible i) :
    ∃ F k, SparseFlow i F k ∧ F.length ≤ i.2.1.length ∧ k ≤ F.length := by
  classical
  obtain ⟨hs, ht, f, ⟨-, hcap, hcons⟩, hhom, hnet⟩ := h
  have hoff (u v : Fin i.1) (ha : ((u : ℕ), (v : ℕ)) ∉ arcs i) : f u v = 0 := by
    have h : (f u v : ℝ) ≤ (capacity i u v : ℝ) := hcap u v
    simp only [capacity_unit hw.2, ha, ↓reduceIte, Nat.cast_zero] at h
    have h' : f u v ≤ 0 := by exact_mod_cast h
    omega
  have hbinary (u v : Fin i.1) : f u v ≤ 1 := by
    by_cases ha : ((u : ℕ), (v : ℕ)) ∈ arcs i
    · have h : (f u v : ℝ) ≤ (capacity i u v : ℝ) := hcap u v
      simp only [capacity_unit hw.2, ha, ↓reduceIte, Nat.cast_one] at h
      exact_mod_cast h
    · rw [hoff u v ha]
      exact Nat.zero_le _
  have hcons' (v : Fin i.1) (hvs : v ≠ ⟨i.2.2.1, hs⟩) (hvt : v ≠ ⟨i.2.2.2.1, ht⟩) :
      ∑ u, f u v = ∑ w, f v w := by
    have h : (∑ u, (f u v : ℝ)) = ∑ w, (f v w : ℝ) := hcons v hvs hvt
    rw [← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_inj] at h
    exact h
  rw [← Nat.cast_sum, ← Nat.cast_sum] at hnet
  let P (a : Arc) : Bool :=
    if h : a.1 < i.1 ∧ a.2 < i.1 then
      decide (f ⟨a.1, h.1⟩ ⟨a.2, h.2⟩ = 1)
    else false
  let F := (arcs i).filter P
  have hsub : F ⊆ arcs i := by
    intro a ha
    exact (List.mem_filter.mp ha).1
  have hnodup : F.Nodup := hw.1.1.1.filter P
  have hrange a (ha : a ∈ F) : a.1 < i.1 ∧ a.2 < i.1 :=
    ⟨(hw.1.1.2 a (hsub ha)).1, (hw.1.1.2 a (hsub ha)).2.1⟩
  have heq : f = indicator F := by
    funext u v
    have hu : u.val < i.1 ∧ v.val < i.1 := ⟨u.isLt, v.isLt⟩
    have hb := hbinary u v
    by_cases ha : (u.val, v.val) ∈ arcs i
    · have hmem : (u.val, v.val) ∈ F ↔ f u v = 1 := by
        simp only [F, List.mem_filter, ha, true_and, P, dite_eq_left hu, decide_eq_true_eq]
      rw [indicator]
      by_cases h₁ : f u v = 1
      · rw [ite_eq_left (hmem.mpr h₁), h₁]
      · rw [ite_eq_right (fun h => h₁ (hmem.mp h))]
        omega
    · simp [indicator, F, ha, hoff u v ha]
  rw [heq] at hcons' hhom hnet
  have hbal' (v : Fin i.1) : Balanced F i.2.2.1 i.2.2.2.1 v.val := by
    by_cases hv₁ : v.val = i.2.2.1
    · exact Or.inl hv₁
    by_cases hv₂ : v.val = i.2.2.2.1
    · exact Or.inr (Or.inl hv₂)
    · exact Or.inr (Or.inr (by
        rw [← inCount_eq_sum hnodup hrange v, ← outCount_eq_sum hnodup hrange v]
        exact hcons' v (fun h => hv₁ (congrArg Fin.val h)) (fun h => hv₂ (congrArg Fin.val h))))
  rw [inCount_eq_sum hnodup hrange, outCount_eq_sum hnodup hrange] at hnet
  change (i.2.2.2.2.1 : ℝ) ≤ (inCount F i.2.2.2.1 : ℝ) - (outCount F i.2.2.2.1 : ℝ) at hnet
  have hnet₁ : (i.2.2.2.2.1 : ℝ) + outCount F i.2.2.2.1 ≤ inCount F i.2.2.2.1 := by linarith
  have hnet₂ : i.2.2.2.2.1 + outCount F i.2.2.2.1 ≤ inCount F i.2.2.2.1 := by
    exact_mod_cast hnet₁
  let k := inCount F i.2.2.2.1 - outCount F i.2.2.2.1
  have hcount : inCount F i.2.2.2.1 ≤ F.length := List.countP_le_length
  refine ⟨F, k, ⟨hsub, hnodup, ?_, ?_, ?_, ?_⟩,
    (List.length_filter_le _ _).trans (by simp [arcs]), ?_⟩
  · intro h hh
    obtain ⟨⟨a, b⟩, ⟨a', b'⟩⟩ := h
    obtain ⟨h₁, h₂⟩ := hw.1.2.2.2.2.2 _ hh
    have r₁ := hw.1.1.2 _ h₁
    have r₂ := hw.1.1.2 _ h₂
    have he := hhom _ hh ⟨a, r₁.1⟩ ⟨b, r₁.2.1⟩ ⟨a', r₂.1⟩ ⟨b', r₂.2.1⟩ rfl rfl
    constructor
    · intro m₁
      by_contra m₂
      simp [indicator, m₁, m₂] at he
    · intro m₂
      by_contra m₁
      simp [indicator, m₁, m₂] at he
  · intro a ha
    have hr := hw.1.1.2 _ (mem_arcs.mpr ⟨a, ha, rfl⟩)
    exact ⟨hbal' ⟨a.1, hr.1⟩, hbal' ⟨a.2.1, hr.2.1⟩⟩
  · dsimp [k]
    omega
  · dsimp [k]
    omega
  · dsimp [k]
    omega

private theorem length_arcList (F : List Arc) (m : ℕ)
    (hm : ∀ a ∈ F, a.1.size ≤ m ∧ a.2.size ≤ m) :
    (bitEncode F).length ≤ F.length * (6 * m + 3) := by
  induction F with
  | nil =>
    change 0 ≤ 0 * (6 * m + 3)
    exact Nat.zero_le _
  | cons a F ih =>
    have ha := hm a (by simp)
    have hF := ih (fun b hb => hm b (by simp [hb]))
    change (delimit (bitEncode a) ++ bitEncode F).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private theorem certificate_length {x : Bits} {i : IntegralFlowHomologousArcsInstance}
    {F : List Arc} {k : ℕ} (hi : bitDecode x = some i) (hw : WellFormed i)
    (hs : SparseFlow i F k) (hF : F.length ≤ i.2.1.length) (hk : k ≤ F.length) :
    (bitEncode (F, List.replicate k (0 : ℕ))).length ≤ 20 * (x.length + 1) ^ 2 := by
  obtain ⟨n, A, s, t, r, H⟩ := i
  obtain ⟨hn, htail⟩ := decode_pair_fields hi
  have ha : A.length ≤ x.length :=
    (decoded_fst_list_length_le htail).trans (length_afterFrame_le x)
  have hn' : n.size ≤ x.length + 1 := by
    have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, nat_decoded hn,
      BinaryNatEncoding.length_encodeNat] at hb
    have := length_frames x
    omega
  have he (a : Arc) (ha' : a ∈ F) : a.1.size ≤ x.length + 1 ∧ a.2.size ≤ x.length + 1 := by
    have h := hw.1.1.2 a (hs.1 ha')
    exact ⟨(Nat.size_le_size h.1.le).trans hn', (Nat.size_le_size h.2.1.le).trans hn'⟩
  have hb := (length_arcList F (x.length + 1) he).trans
    (Nat.mul_le_mul_right (6 * (x.length + 1) + 3) (hF.trans ha))
  change (delimit (bitEncode F) ++ bitEncode (List.replicate k (0 : ℕ))).length ≤ _
  rw [List.length_append, length_delimit, zeroFrames, List.length_replicate]
  have hk' := hk.trans (hF.trans ha)
  nlinarith

end Helpers

/-- **INTEGRAL FLOW WITH HOMOLOGOUS ARCS with unit capacities belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem integralFlowHomologousArcsUnitCapacities_mem_NP :
    integralFlowHomologousArcsUnitCapacitiesDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hi : bitDecode (α := IntegralFlowHomologousArcsInstance) x with
  | none => simp [integralFlowHomologousArcsUnitCapacitiesDec, verify, hi]
  | some i =>
    simp only [integralFlowHomologousArcsUnitCapacitiesDec, hi, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨F, k, hs, hF, hk⟩ := sparse_complete hw hf
      refine ⟨bitEncode (F, List.replicate k (0 : ℕ)), ?_, ?_⟩
      · simpa using certificate_length hi hw hs hF hk
      · exact (verify_correct hi (bitDecode_bitEncode _)).mpr
          ⟨hw, by simpa using hs⟩
    · rintro ⟨w, -, h⟩
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [verify, hc] at h
      | some c =>
        obtain ⟨hw, hs⟩ := (verify_correct hi hc).mp h
        exact ⟨hw, sparse_sound hw hs⟩

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities
