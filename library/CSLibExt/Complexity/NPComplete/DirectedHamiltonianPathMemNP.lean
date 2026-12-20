/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DirectedHamiltonianPathDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Directed Hamiltonian path belongs to NP

The certificate lists the vertices in order. Compare it in lockstep with its tail followed by
`n`: the out-of-range sentinel exempts just the final vertex from needing an outgoing arc.
The lockstep length check rejects the empty list. Although the vertex count is binary, all but
the first vertex of a path are heads of distinct arcs, so the list is short.

The decoder need not be injective on raw words. For both vertices and arcs, check that the
frames are distinct and that decoding is injective on the frames present in the list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedHamiltonianPath

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP (polyListEq)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open HamiltonianCycleDirected (HamiltonianCycleDirectedInstance WellFormed)
open Cslib.Complexity.Karp (IsHamPath)
open Cslib.Complexity.Path (arc)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Word := List Bool

/-- No two frames have the same value under `f`, even with different spellings. -/
private def distinctBy {α : Type} [DecidableEq α] (f : Word → α) (xs : Word) : Bool :=
  FrameCount.countCheck false xs [true, true] &&
    allF (fun l a => allF (fun b c => !decide (f b = f c) || decide (b = c)) a l) xs xs

private theorem distinctBy_iff {α : Type} [DecidableEq α] (f : Word → α)
    {xs : Word} {ps : List Word} (h : undelimitBlocks xs = some ps) :
    distinctBy f xs = true ↔ (ps.map f).Nodup := by
  have hcount : FrameCount.countCheck false xs [true, true] = true ↔ ps.Nodup := by
    simp only [FrameCount.countCheck, h, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
      List.length_cons, List.length_nil, List.nodup_iff_count_eq_one]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    have := List.count_pos_iff.mpr ha
    omega
  rw [distinctBy, Bool.and_eq_true, hcount]
  simp only [allF, h, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, or_iff_not_imp_left, not_not]
  exact ⟨fun ⟨hd, hi⟩ => hd.map_on hi, fun hd => ⟨hd.of_map f, List.inj_on_of_nodup_map hd⟩⟩

private theorem polyDistinctBy {α : Type} [DecidableEq α] {f : Word → α}
    (hf : IsPolyTime fun s => decide (f (firstFrame s) = f (afterFrame s)))
    {xs : Word → Word} (hx : IsPolyTime xs) : IsPolyTime fun s => distinctBy f (xs s) := by
  have count := (polyPair hx (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  have same := (polyPair polyFirstFrame polyAfterFrame).comp polyListEq
  have inner : IsPolyTime fun s => !decide (f (firstFrame s) = f (afterFrame s)) ||
      decide (firstFrame s = afterFrame s) := combine Bool.or (polyNotB hf) same
  exact combine Bool.and count (polyAllF (P := fun l a =>
    allF (fun b c => !decide (f b = f c) || decide (b = c)) a l)
    (polyAllF inner polyAfterFrame polyFirstFrame) hx hx)

/-- The two endpoints read from an arc payload, used only after checking decodability. -/
private def endpoints (e : Word) : ℕ × ℕ := (decodeNat (firstFrame e), decodeNat (afterFrame e))

private theorem arcFrames {r : Word} {E : List (ℕ × ℕ)} (h : bitDecode r = some E) :
    ∃ ps, undelimitBlocks r = some ps ∧ ps.map endpoints = E := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some E at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨ps, hp, ?_⟩
  clear h hp
  replace hm := List.mapM_eq_some_iff_forall₂.mp hm
  induction hm with
  | nil => rfl
  | cons he _ ih =>
    obtain ⟨h₁, h₂⟩ := decode_pair_fields he
    simp only [List.map_cons, endpoints, Option.some.inj h₁, Option.some.inj h₂, ih, Prod.mk.eta]

/-- The second vertex is the sentinel, or the pair is an arc. -/
private def follows (x a b : Word) : Bool :=
  decide (decodeNat b = decodeNat (firstFrame x)) ||
    anyF (fun k e => decide (endpoints k = endpoints e)) (delimit a ++ b) (afterFrame x)

private theorem steps_iff {x : Word} {n : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E)) (ps : List Word)
    (hb : ∀ a ∈ ps, decodeNat a < n) :
    ((ps.zip (ps.tail ++ [firstFrame x])).all fun q => follows x q.1 q.2) = true ↔
      (ps.map decodeNat).IsChain (arc n E) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  obtain ⟨es, hEs, rfl⟩ := arcFrames he
  have hstep (a b : Word) : follows x a b = true ↔
      decodeNat b = n ∨ (decodeNat a, decodeNat b) ∈ es.map endpoints := by
    simp only [follows, Bool.or_eq_true, decide_eq_true_eq, Option.some.inj hn, anyF, hEs,
      List.any_eq_true, List.mem_map, endpoints, firstFrame_delimit, afterFrame_delimit]
    exact or_congr Iff.rfl (exists_congr fun _ => and_congr_right fun _ => eq_comm)
  clear hx he
  induction ps with
  | nil => simp
  | cons a ps ih =>
    cases ps with
    | nil => simp [hstep, Option.some.inj hn]
    | cons b ps =>
      have ha := hb a (by simp)
      have hb' := hb b (by simp)
      specialize ih (fun z hz => hb z (List.mem_cons_of_mem _ hz))
      simpa only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, hstep, hb'.ne, false_or, List.map_cons, List.isChain_cons_cons,
        arc, ha, hb', and_true] using and_congr_right (a := (decodeNat a, decodeNat b) ∈
          es.map endpoints) (fun _ => ih)

/-- Check the graph and the ordering, including the final sentinel comparison. -/
private def checkOrder (x w : Word) : Bool :=
  distinctBy endpoints (afterFrame x) &&
    allF (fun N e => decide ((endpoints e).1 < decodeNat N) &&
      decide ((endpoints e).2 < decodeNat N) && !decide ((endpoints e).1 = (endpoints e).2))
      (firstFrame x) (afterFrame x) &&
    distinctBy decodeNat w && frameCountEq (firstFrame x) w &&
    allF (fun N a => decide (decodeNat a < decodeNat N)) (firstFrame x) w &&
    all2 follows x w (afterFrame w ++ delimit (firstFrame x))

private theorem checkOrder_iff {x w : Word} {n : ℕ} {E : List (ℕ × ℕ)} {p : List ℕ}
    (hx : bitDecode x = some (n, E)) (hw : bitDecode w = some p) :
    checkOrder x w = true ↔ WellFormed (n, E) ∧ ∃ s t, IsHamPath n E s t p := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  obtain ⟨es, hEs, rfl⟩ := arcFrames he
  have hlen := frameCountEq_decode hw (firstFrame x)
  rw [decode_list_nat] at hw
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hshift : undelimitBlocks (afterFrame w ++ delimit (firstFrame x)) =
      some (ps.tail ++ [firstFrame x]) := by
    rw [blocks_decode_sound hps]
    convert undelimitBlocks_flatten_delimit (ps.tail ++ [firstFrame x]) using 2
    cases ps <;> simp
  rw [checkOrder, hlen]
  simp only [Bool.and_eq_true, distinctBy_iff endpoints hEs, distinctBy_iff decodeNat hps,
    allF, hEs, hps, List.all_eq_true, Option.some.inj hn, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, all2, hshift, List.length_map, WellFormed, List.forall_mem_map,
    IsHamPath, and_assoc]
  constructor
  · rintro ⟨hd, ha, hp, hl, hb, hs, hj⟩
    rw [List.length_append, List.length_tail, List.length_singleton] at hs
    have hne : ps.map decodeNat ≠ [] := List.length_pos_iff.mp (by rw [List.length_map]; omega)
    refine ⟨by omega, hd, ha, _, _, hp, hl, hb, List.head?_eq_some_head hne,
      List.getLast?_eq_some_getLast hne, (steps_iff hx ps hb).mp ?_⟩
    exact List.all_eq_true.mpr hj
  · rintro ⟨hpos, hd, ha, s, t, hp, hl, hb, _, _, hc⟩
    refine ⟨hd, ha, hp, hl, hb, ?_, List.all_eq_true.mp ((steps_iff hx ps hb).mpr hc)⟩
    rw [List.length_append, List.length_tail, List.length_singleton]
    omega

/-- Reject undecodable inputs and certificates before testing the order. -/
private def verifyOrder (q : Word × Word) : Bool :=
  (bitDecode (α := HamiltonianCycleDirectedInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && checkOrder q.1 q.2

private theorem polyCheckOrder {X W : Word → Word} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkOrder (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hEq : IsPolyTime fun s => decide (endpoints (firstFrame s) = endpoints (afterFrame s)) := by
    have h := combine Bool.and (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A))
    convert h using 2 with s
    rw [Bool.eq_iff_iff]
    simp only [endpoints, Function.comp_apply, decide_eq_true_eq, Bool.and_eq_true, Prod.mk.injEq]
  have hStep : IsPolyTime fun s => follows (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq (A.comp A) (F.comp F))
      (polyAnyF (P := fun k e => decide (endpoints k = endpoints e)) hEq
        (polyPack (A.comp F) (A.comp A)) (F.comp A))
  have valid := combine Bool.and
    (combine Bool.and (polyNatLt (A.comp F) F) (polyNatLt (A.comp A) F))
    (polyNotB (polyNatEq (A.comp F) (A.comp A)))
  have hn := hx.comp F
  have he := hx.comp A
  have hGraph := combine Bool.and (polyDistinctBy (f := endpoints) hEq he)
    (polyAllF (P := fun N e => decide ((endpoints e).1 < decodeNat N) &&
      decide ((endpoints e).2 < decodeNat N) && !decide ((endpoints e).1 = (endpoints e).2))
      valid hn he)
  have hVertices := combine Bool.and (combine Bool.and (combine Bool.and hGraph
    (polyDistinctBy (f := decodeNat) (polyNatEq F A) hw)) (polyFrameCountEq hn hw))
    (polyAllF (P := fun N a => decide (decodeNat a < decodeNat N)) (polyNatLt A F) hn hw)
  exact combine Bool.and hVertices
    (polyAll2 hStep hx hw (polyAppend (hw.comp A) (hn.comp polyDelimit)))

private theorem polyVerifyOrder : IsPolyTime verifyOrder := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have left := polyFirstFrame.comp unframe
  have right := polyAfterFrame.comp unframe
  have graph := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have decoded := combine Bool.and (graph _ left) (polyDecodable_list polyDecodable_nat _ right)
  refine polyFromRaw (combine Bool.and decoded (polyCheckOrder left right)) ?_
  rintro ⟨x, w⟩
  have pair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verifyOrder]

/-- The tail injects into the heads of the input arcs, even for a binary vertex count. -/
private theorem order_length_bound {x : Word} {n s t : ℕ} {E : List (ℕ × ℕ)} {p : List ℕ}
    (hx : bitDecode x = some (n, E)) (hp : IsHamPath n E s t p) :
    (bitEncode p).length ≤ (x.length + 1) * (2 * (x.length + 1) + 1) := by
  have hsub : p.tail ⊆ E.map Prod.snd := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hj' : j + 1 < p.length := by rw [List.length_tail] at hj; omega
    have edge := (List.isChain_iff_getElem.mp hp.2.2.2.2.2 j hj').1
    exact List.mem_map.mpr ⟨_, edge, (List.getElem_tail hj).symm⟩
  have h := (hp.1.tail.subperm hsub).length_le
  rw [List.length_tail, List.length_map] at h
  have hlen : p.length ≤ x.length + 1 := by have := decoded_snd_list_length_le hx; omega
  refine bounded_nat_list_encode_length_le p _ hlen fun a ha => ?_
  exact (hp.2.2.1 a ha).trans_le (hp.2.1 ▸ hlen)

/-- **DIRECTED HAMILTONIAN PATH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem directedHamiltonianPath_mem_NP :
    directedHamiltonianPathDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨(Polynomial.X + 1) * (2 * (Polynomial.X + 1) + 1), verifyOrder, polyVerifyOrder,
    fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleDirectedInstance) x with
  | none => simp [directedHamiltonianPathDec, verifyOrder, hx]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [directedHamiltonianPathDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hf, s, t, p, hp⟩
      refine ⟨bitEncode p, by simpa using order_length_bound hx hp, ?_⟩
      have hc := (checkOrder_iff hx (bitDecode_bitEncode p)).mpr ⟨hf, s, t, hp⟩
      simp [verifyOrder, hx, hc]
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verifyOrder, hw] at hv
      | some p =>
        have hc : checkOrder x w = true := by simpa [verifyOrder, hx, hw] using hv
        obtain ⟨hf, s, t, hp⟩ := (checkOrder_iff hx hw).mp hc
        exact ⟨hf, s, t, p, hp⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedHamiltonianPath
