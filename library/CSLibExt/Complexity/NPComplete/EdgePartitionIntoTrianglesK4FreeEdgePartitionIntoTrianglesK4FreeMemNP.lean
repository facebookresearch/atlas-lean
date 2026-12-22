/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4FreeDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# EDGE PARTITION INTO TRIANGLES for K₄-free graphs belongs to NP

This module proves `edgePartitionIntoTrianglesK4Free_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free

open EdgePartitionIntoTriangles (EdgePartitionIntoTrianglesInstance Graph
  EdgePartitionIntoTrianglesFeasible)

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding (decoded_pair_parts decoded_list_length_le
  decode_list_delimit blocks_decode_sound)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (polyAppend polyBlocks unframeBits unframeBits_encode)
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

private abbrev Edge := ℕ × ℕ

private abbrev Triple := ℕ × ℕ × ℕ

private theorem not_bits (b : Bool) : (!b : Bool) ↔ ¬ b :=
  (Bool.not_eq_true' b).to_iff.trans Bool.eq_false_iff

private theorem all_frames {α : Type} [BitstringEncoding α] {xs : Bits} {as : List α}
    (h : bitDecode xs = some as) {P : Bits → Bits → Bool} {c : Bits} {Q : α → Prop}
    (hs : ∀ b a, bitDecode b = some a → (P c b ↔ Q a)) :
    allF P c xs ↔ ∀ a ∈ as, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) h]
  · simp
  · intro b a hb
    apply Bool.eq_iff_iff.mpr
    simpa using hs b a hb

private theorem any_frames {α : Type} [BitstringEncoding α] {xs : Bits} {as : List α}
    (h : bitDecode xs = some as) {P : Bits → Bits → Bool} {c : Bits} {Q : α → Prop}
    (hs : ∀ b a, bitDecode b = some a → (P c b ↔ Q a)) :
    anyF P c xs ↔ ∃ a ∈ as, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) h]
  · simp
  · intro b a hb
    apply Bool.eq_iff_iff.mpr
    simpa using hs b a hb

-- The state starts with one verdict bit, followed by the unprocessed list of frames.
private def pairStep (P : Bits → Bits → Bool) (s : Bits) : Bits :=
  let xs := s.tail
  let ys := afterFrame xs
  [s.headD false && allF P (firstFrame xs) ys] ++ ys

private def pairwiseFrames (P : Bits → Bits → Bool) (xs : Bits) : Bool :=
  ((pairStep P)^[(bitEncode (true :: xs)).length + 1] (true :: xs)).headD false

private theorem polyPairwiseFrames {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {g : Bits → Bits} (hg : IsPolyTime g) :
    IsPolyTime fun s => pairwiseFrames P (g s) := by
  have hrest := polyTail.comp polyAfterFrame
  have hcheck := polyAllF hP (polyTail.comp polyFirstFrame) hrest
  have hhead := isPolyTime_dup.comp (isPolyTime_heads fun b _ => b)
  have hstep : IsPolyTime (pairStep P) :=
    polyAppend ((combine Bool.and hhead hcheck).comp isPolyTime_singleton) hrest
  have hi := IsPolyTime.iterate hstep 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h₁ := length_afterFrame_le s.tail
    rw [List.length_tail] at h₁
    simp only [pairStep, List.singleton_append, List.length_cons]
    omega)
  exact polyHead ((polyAppend (polyConst [true]) hg).comp hi)

private theorem pairwise_frames {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → α → Prop} {xs : Bits} {as : List α} (h : bitDecode xs = some as)
    (hs : ∀ b c a d, bitDecode b = some a → bitDecode c = some d → (P b c ↔ Q a d)) :
    pairwiseFrames P xs ↔ as.Pairwise Q := by
  have loop (as : List α) (xs : Bits) (hd : bitDecode xs = some as) (v : Bool) (k : ℕ)
      (hk : as.length ≤ k) :
      (((pairStep P)^[k] (v :: xs)).headD false = true) ↔ v = true ∧ as.Pairwise Q := by
    induction as generalizing xs v k with
    | nil =>
      have hx : xs = [] := by
        change (undelimitBlocks xs).bind (List.mapM bitDecode) = some [] at hd
        obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hd
        have hl := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some bitDecode hm
        have : bs = [] := List.eq_nil_of_length_eq_zero hl.symm
        simpa [this] using blocks_decode_sound hb
      subst xs
      have hfix : pairStep P [v] = [v] := by cases v <;> rfl
      simp [Function.iterate_fixed hfix]
    | cons a as ih =>
      obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp
        (show (undelimitBlocks xs).bind (List.mapM bitDecode) = some (a :: as) from hd)
      obtain ⟨b, bs, rfl⟩ : ∃ b bs', bs = b :: bs' := by
        cases bs with
        | nil => simp at hm
        | cons b bs => exact ⟨b, bs, rfl⟩
      let ys := (bs.map delimit).flatten
      have hx : xs = delimit b ++ ys := blocks_decode_sound hb
      subst xs
      rw [decode_list_delimit] at hd
      obtain ⟨a', ha, htail⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨ds, hd', he⟩ := Option.map_eq_some_iff.mp htail
      have hae : a' = a := (List.cons.inj he).1
      have hde : ds = as := (List.cons.inj he).2
      subst a' ds
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
      have hstep : pairStep P (v :: (delimit b ++ ys)) = (v && allF P b ys) :: ys := by
        simp only [pairStep, List.tail_cons, List.headD_cons, firstFrame_delimit,
          afterFrame_delimit, List.singleton_append]
      rw [Function.iterate_succ_apply, hstep, ih ys hd' _ k (by simpa using hk)]
      have hc : allF P b ys ↔ ∀ d ∈ as, Q a d :=
        all_frames hd' (fun c d hcd => hs b c a d ha hcd)
      simp only [Bool.and_eq_true, hc, List.pairwise_cons, and_assoc]
  exact loop as xs h true _ (by
    have hl := decoded_list_length_le h
    rw [length_bitEncode_bits, List.length_cons]
    omega) |>.trans (by simp)

private def adjBits (es a b : Bits) : Bool :=
  !decide (decodeNat a = decodeNat b) &&
    anyF (fun c e =>
      let u := firstFrame c
      let v := afterFrame c
      let x := firstFrame e
      let y := afterFrame e
      (decide (decodeNat u = decodeNat x) && decide (decodeNat v = decodeNat y)) ||
        (decide (decodeNat u = decodeNat y) && decide (decodeNat v = decodeNat x)))
      (delimit a ++ b) es

private theorem polyAdj {es a b : Bits → Bits} (he : IsPolyTime es)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s => adjBits (es s) (a s) (b s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  exact combine Bool.and (polyNotB (polyNatEq ha hb)) (polyAnyF
    (combine Bool.or
      (combine Bool.and (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A)))
      (combine Bool.and (polyNatEq (F.comp F) (A.comp A)) (polyNatEq (F.comp A) (A.comp F))))
    (polyPack ha hb) he)

private def edgeOK (n e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat n) &&
    decide (decodeNat (afterFrame e) < decodeNat n) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e))

private def differentEdges (e f : Bits) : Bool :=
  let a := decodeNat (firstFrame e)
  let b := decodeNat (afterFrame e)
  let c := decodeNat (firstFrame f)
  let d := decodeNat (afterFrame f)
  !((decide (a = c) && decide (b = d)) || (decide (a = d) && decide (b = c)))

private def noCrossClique (c f : Bits) : Bool :=
  let es := firstFrame c
  let e := afterFrame c
  let a := firstFrame e
  let b := afterFrame e
  let u := firstFrame f
  let v := afterFrame f
  !(adjBits es a u && adjBits es a v && adjBits es b u && adjBits es b v)

private def graphOK (n es : Bits) : Bool :=
  allF edgeOK n es && pairwiseFrames differentEdges es &&
    allF (fun es e => allF noCrossClique (delimit es ++ e) es) es es

private theorem polyGraphOK {n es : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime es) :
    IsPolyTime fun s => graphOK (n s) (es s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have h₁ := polyAllF (P := edgeOK)
    (combine Bool.and
      (combine Bool.and (polyNatLt (A.comp F) F) (polyNatLt (A.comp A) F))
      (polyNotB (polyNatEq (A.comp F) (A.comp A)))) hn he
  have h₂ := polyPairwiseFrames (P := differentEdges)
    (polyNotB (combine Bool.or
      (combine Bool.and (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A)))
      (combine Bool.and (polyNatEq (F.comp F) (A.comp A)) (polyNatEq (F.comp A) (A.comp F))))) he
  have hcross : IsPolyTime fun s => noCrossClique (firstFrame s) (afterFrame s) := by
    have hE := F.comp F
    have hL := F.comp A
    exact polyNotB (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAdj hE (hL.comp F) (A.comp F)) (polyAdj hE (hL.comp F) (A.comp A)))
      (polyAdj hE (hL.comp A) (A.comp F))) (polyAdj hE (hL.comp A) (A.comp A)))
  have hpair : IsPolyTime fun s =>
      allF noCrossClique (delimit (firstFrame s) ++ afterFrame s) (firstFrame s) :=
    polyAllF hcross (polyPack F A) F
  exact combine Bool.and (combine Bool.and h₁ h₂)
    (polyAllF (P := fun es e => allF noCrossClique (delimit es ++ e) es) hpair he he)

private def validTriangleBits (es t : Bits) : Bool :=
  let a := firstFrame t
  let b := firstFrame (afterFrame t)
  let c := afterFrame (afterFrame t)
  adjBits es a b && adjBits es a c && adjBits es b c

private def containsVertex (t a : Bits) : Bool :=
  let u := decodeNat a
  decide (u = decodeNat (firstFrame t)) || decide (u = decodeNat (firstFrame (afterFrame t))) ||
    decide (u = decodeNat (afterFrame (afterFrame t)))

private theorem polyContains {t a : Bits → Bits} (ht : IsPolyTime t) (ha : IsPolyTime a) :
    IsPolyTime fun s => containsVertex (t s) (a s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  exact combine Bool.or (combine Bool.or (polyNatEq ha (ht.comp F))
    (polyNatEq ha (ht.comp (A.comp F)))) (polyNatEq ha (ht.comp (A.comp A)))

private def coversBits (t a b : Bits) : Bool :=
  containsVertex t a && containsVertex t b

private def disjointBits (s t : Bits) : Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := afterFrame (afterFrame s)
  !(coversBits t a b || coversBits t a c || coversBits t b c)

private def partitionOK (es ts : Bits) : Bool :=
  allF validTriangleBits es ts &&
    allF (fun ts e => anyF (fun e t => coversBits t (firstFrame e) (afterFrame e)) e ts) ts es &&
    pairwiseFrames disjointBits ts

private theorem polyPartitionOK {es ts : Bits → Bits} (he : IsPolyTime es) (ht : IsPolyTime ts) :
    IsPolyTime fun s => partitionOK (es s) (ts s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have h₁ := polyAllF (P := validTriangleBits) (combine Bool.and (combine Bool.and
    (polyAdj F (A.comp F) (A.comp (A.comp F))) (polyAdj F (A.comp F) (A.comp (A.comp A))))
    (polyAdj F (A.comp (A.comp F)) (A.comp (A.comp A)))) he ht
  have h₂ := polyAllF
    (P := fun ts e => anyF (fun e t => coversBits t (firstFrame e) (afterFrame e)) e ts)
    (polyAnyF (P := fun e t => coversBits t (firstFrame e) (afterFrame e))
      (combine Bool.and (polyContains A (F.comp F)) (polyContains A (F.comp A))) A F) ht he
  have h₃ := polyPairwiseFrames (P := disjointBits) (polyNotB (combine Bool.or (combine Bool.or
    (combine Bool.and (polyContains A (F.comp F)) (polyContains A (F.comp (A.comp F))))
    (combine Bool.and (polyContains A (F.comp F)) (polyContains A (F.comp (A.comp A)))))
    (combine Bool.and (polyContains A (F.comp (A.comp F))) (polyContains A (F.comp (A.comp A))))))
    ht
  exact combine Bool.and (combine Bool.and h₁ h₂) h₃

private def verifyRaw (x w : Bits) : Bool :=
  (bitDecode (α := EdgePartitionIntoTrianglesInstance) x).isSome &&
    (bitDecode (α := List Triple) w).isSome &&
    graphOK (firstFrame x) (afterFrame x) && partitionOK (afterFrame x) w

private def verify (p : Bits × Bits) : Bool := verifyRaw p.1 p.2

private theorem polyVerify : IsPolyTime verify := by
  have h : IsPolyTime fun s => verifyRaw (firstFrame s) (afterFrame s) := by
    have F := polyFirstFrame
    have A := polyAfterFrame
    exact combine Bool.and (combine Bool.and (combine Bool.and
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) _ F)
      (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) _ A))
      (polyGraphOK (F.comp F) (F.comp A))) (polyPartitionOK (F.comp A) A)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  apply polyFromRaw ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp h)
  rintro ⟨x, w⟩
  change verifyRaw (firstFrame (delimit (unframeBits (firstFrame
    (delimit (bitEncode x) ++ bitEncode w))) ++ unframeBits (afterFrame
    (delimit (bitEncode x) ++ bitEncode w)))) (afterFrame (delimit
    (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)))) = verifyRaw x w
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

private def RawAdj (es : List Edge) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((a, b) ∈ es ∨ (b, a) ∈ es)

private theorem graph_adj (i : EdgePartitionIntoTrianglesInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ RawAdj i.2 u.val v.val := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, RawAdj, ne_eq,
    Fin.val_inj]

private theorem nat_field {b : Bits} {a : ℕ} (h : bitDecode b = some a) :
    decodeNat b = a :=
  Option.some.inj h

private theorem edge_fields {e : Bits} {p : Edge} (h : bitDecode e = some p) :
    decodeNat (firstFrame e) = p.1 ∧ decodeNat (afterFrame e) = p.2 := by
  obtain ⟨a, b⟩ := p
  exact ⟨nat_field (decode_pair_fields h).1, nat_field (decode_pair_fields h).2⟩

private theorem triple_fields {t : Bits} {p : Triple} (h : bitDecode t = some p) :
    decodeNat (firstFrame t) = p.1 ∧
    decodeNat (firstFrame (afterFrame t)) = p.2.1 ∧
    decodeNat (afterFrame (afterFrame t)) = p.2.2 := by
  obtain ⟨a, b, c⟩ := p
  exact ⟨nat_field (decode_pair_fields h).1, edge_fields (decode_pair_fields h).2⟩

private theorem adj_bits {es : Bits} {edges : List Edge} (he : bitDecode es = some edges)
    (a b : Bits) : adjBits es a b ↔ RawAdj edges (decodeNat a) (decodeNat b) := by
  unfold adjBits RawAdj
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  apply and_congr_right'
  rw [any_frames he (Q := fun e =>
    (decodeNat a = e.1 ∧ decodeNat b = e.2) ∨ (decodeNat a = e.2 ∧ decodeNat b = e.1))]
  · constructor
    · rintro ⟨⟨u, v⟩, hm, h | h⟩
      · left
        have heq : (decodeNat a, decodeNat b) = (u, v) := Prod.ext h.1 h.2
        rw [heq]
        exact hm
      · right
        have : (decodeNat b, decodeNat a) = (u, v) := Prod.ext h.2 h.1
        rw [this]
        exact hm
    · rintro (h | h)
      · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
  · intro e p hp
    obtain ⟨hp₁, hp₂⟩ := edge_fields hp
    simp [firstFrame_delimit, afterFrame_delimit, hp₁, hp₂]

private def EndsOK (n : ℕ) (es : List Edge) : Prop :=
  ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

private def NoCrossClique (es : List Edge) : Prop :=
  ∀ e ∈ es, ∀ f ∈ es,
    ¬ (RawAdj es e.1 f.1 ∧ RawAdj es e.1 f.2 ∧
      RawAdj es e.2 f.1 ∧ RawAdj es e.2 f.2)

private theorem separate_edges {es : List Edge} (hn : ∀ e ∈ es, e.1 ≠ e.2) :
    es.Pairwise (fun e f => e ≠ f ∧ e ≠ f.swap) ↔
      es.Nodup ∧ ∀ e ∈ es, e.swap ∉ es := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := hn e (by simp)
    have hs : e.swap ≠ e := fun h => he (congrArg Prod.snd h)
    have ht : ∀ f ∈ es, f.1 ≠ f.2 := fun f hf => hn f (by simp [hf])
    rw [List.pairwise_cons]
    constructor
    · rintro ⟨h, hp⟩
      obtain ⟨hd, hr⟩ := (ih ht).mp hp
      refine ⟨List.nodup_cons.mpr ⟨fun hm => (h e hm).1 rfl, hd⟩, ?_⟩
      intro f hf hg
      rcases List.mem_cons.mp hf with hfe | hf
      · subst f
        exact (List.mem_cons.mp hg).elim hs (fun hm => (h e.swap hm).2 (by simp))
      · exact (List.mem_cons.mp hg).elim (fun heq => (h f hf).2 heq.symm) (hr f hf)
    · rintro ⟨hd, hr⟩
      obtain ⟨he', hd'⟩ := List.nodup_cons.mp hd
      refine ⟨fun f hf => ⟨fun h => he' (h.symm ▸ hf), fun h => ?_⟩,
        (ih ht).mpr ⟨hd', fun f hf hm => hr f (by simp [hf]) (by simp [hm])⟩⟩
      exact hr f (by simp [hf]) (by simp [h])

private theorem noCrossClique_iff (i : EdgePartitionIntoTrianglesInstance)
    (hn : EndsOK i.1 i.2) : NoCrossClique i.2 ↔ (Graph i).CliqueFree 4 := by
  constructor
  · intro hc s hs
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hs.2
    have adj {u v : Fin i.1} (hu : u ∈ ({a, b, c, d} : Finset (Fin i.1)))
        (hv : v ∈ ({a, b, c, d} : Finset (Fin i.1))) (hne : u ≠ v) :
        RawAdj i.2 u.val v.val := (graph_adj i u v).mp (hs.1 hu hv hne)
    have hab' := adj (by simp : a ∈ _) (by simp : b ∈ _) hab
    have hcd' := adj (by simp : c ∈ _) (by simp : d ∈ _) hcd
    have hac' := adj (by simp : a ∈ _) (by simp : c ∈ _) hac
    have had' := adj (by simp : a ∈ _) (by simp : d ∈ _) had
    have hbc' := adj (by simp : b ∈ _) (by simp : c ∈ _) hbc
    have hbd' := adj (by simp : b ∈ _) (by simp : d ∈ _) hbd
    rcases hab'.2 with h | h <;> rcases hcd'.2 with h' | h' <;>
      exact hc _ h _ h' (by exact ⟨by assumption, by assumption, by assumption, by assumption⟩)
  · intro hc e he f hf ⟨hac, had, hbc, hbd⟩
    obtain ⟨ha, hb, hab⟩ := hn e he
    obtain ⟨hc', hd, hcd⟩ := hn f hf
    let a : Fin i.1 := ⟨e.1, ha⟩
    let b : Fin i.1 := ⟨e.2, hb⟩
    let c : Fin i.1 := ⟨f.1, hc'⟩
    let d : Fin i.1 := ⟨f.2, hd⟩
    have ab := (graph_adj i a b).mpr ⟨hab, Or.inl he⟩
    have cd := (graph_adj i c d).mpr ⟨hcd, Or.inl hf⟩
    have ac := (graph_adj i a c).mpr hac
    have ad := (graph_adj i a d).mpr had
    have bc := (graph_adj i b c).mpr hbc
    have bd := (graph_adj i b d).mpr hbd
    refine hc {a, b, c, d} ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first | contradiction | assumption | exact SimpleGraph.Adj.symm (by assumption)
    · exact Finset.card_eq_four.mpr ⟨a, b, c, d, ab.ne, ac.ne, ad.ne, bc.ne, bd.ne, cd.ne, rfl⟩

private theorem graph_ok {x : Bits} {i : EdgePartitionIntoTrianglesInstance}
    (hi : bitDecode x = some i) : graphOK (firstFrame x) (afterFrame x) ↔ WellFormed i := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, he⟩ := decode_pair_fields hi
  have h₁ : allF edgeOK (firstFrame x) (afterFrame x) ↔ EndsOK n es := by
    apply all_frames he
    intro e p hp
    obtain ⟨ha, hb⟩ := edge_fields hp
    simp [edgeOK, ha, hb, nat_field hn, and_assoc]
  have h₂ : pairwiseFrames differentEdges (afterFrame x) ↔
      es.Pairwise (fun e f => e ≠ f ∧ e ≠ f.swap) := by
    apply pairwise_frames he
    rintro e f ⟨a, b⟩ ⟨c, d⟩ hp hq
    obtain ⟨ha, hb⟩ := edge_fields hp
    obtain ⟨hc, hd⟩ := edge_fields hq
    simp only [differentEdges, not_bits, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      ha, hb, hc, hd, not_or, Prod.swap, ne_eq, Prod.mk.injEq]
  have h₃ : allF (fun es e => allF noCrossClique (delimit es ++ e) es)
      (afterFrame x) (afterFrame x) ↔ NoCrossClique es := by
    apply all_frames he
    intro e p hp
    apply all_frames he
    intro f q hq
    obtain ⟨ha, hb⟩ := edge_fields hp
    obtain ⟨hc, hd⟩ := edge_fields hq
    simp only [noCrossClique, firstFrame_delimit, afterFrame_delimit, not_bits, Bool.and_eq_true,
      adj_bits he, ha, hb, hc, hd, and_assoc]
  rw [graphOK, Bool.and_eq_true, Bool.and_eq_true, h₁, h₂, h₃]
  constructor
  · rintro ⟨⟨hv, hp⟩, hc⟩
    obtain ⟨hd, hr⟩ := (separate_edges (fun e he' => (hv e he').2.2)).mp hp
    exact ⟨⟨hd, fun e he' => ⟨(hv e he').1, (hv e he').2.1, (hv e he').2.2, hr e he'⟩⟩,
      (noCrossClique_iff (n, es) hv).mp hc⟩
  · rintro ⟨⟨hd, hr⟩, hc⟩
    have hv : EndsOK n es := fun e he' => ⟨(hr e he').1, (hr e he').2.1, (hr e he').2.2.1⟩
    exact ⟨⟨hv, (separate_edges (fun e he' => (hv e he').2.2)).mpr
      ⟨hd, fun e he' => (hr e he').2.2.2⟩⟩, (noCrossClique_iff (n, es) hv).mpr hc⟩

private def TriangleOK (es : List Edge) (t : Triple) : Prop :=
  RawAdj es t.1 t.2.1 ∧ RawAdj es t.1 t.2.2 ∧ RawAdj es t.2.1 t.2.2

private def HasVertex (t : Triple) (a : ℕ) : Prop :=
  a = t.1 ∨ a = t.2.1 ∨ a = t.2.2

private def Covers (t : Triple) (a b : ℕ) : Prop :=
  HasVertex t a ∧ HasVertex t b

private def SeparateTriangles (s t : Triple) : Prop :=
  ¬ Covers t s.1 s.2.1 ∧ ¬ Covers t s.1 s.2.2 ∧ ¬ Covers t s.2.1 s.2.2

private def Partition (es : List Edge) (ts : List Triple) : Prop :=
  (∀ t ∈ ts, TriangleOK es t) ∧
    (∀ e ∈ es, ∃ t ∈ ts, Covers t e.1 e.2) ∧ ts.Pairwise SeparateTriangles

private theorem covers_bits {s : Bits} {t : Triple} (ht : bitDecode s = some t) (a b : Bits) :
    coversBits s a b ↔ Covers t (decodeNat a) (decodeNat b) := by
  obtain ⟨h₁, h₂, h₃⟩ := triple_fields ht
  simp [coversBits, containsVertex, Covers, HasVertex, h₁, h₂, h₃, or_assoc]

private theorem partition_ok {es w : Bits} {edges : List Edge} {ts : List Triple}
    (he : bitDecode es = some edges) (hw : bitDecode w = some ts) :
    partitionOK es w ↔ Partition edges ts := by
  have h₁ : allF validTriangleBits es w ↔ ∀ t ∈ ts, TriangleOK edges t := by
    apply all_frames hw
    intro t p hp
    obtain ⟨ha, hb, hc⟩ := triple_fields hp
    simp [validTriangleBits, adj_bits he, ha, hb, hc, TriangleOK, and_assoc]
  have h₂ : allF (fun ts e => anyF (fun e t => coversBits t (firstFrame e) (afterFrame e)) e ts)
      w es ↔ ∀ e ∈ edges, ∃ t ∈ ts, Covers t e.1 e.2 := by
    apply all_frames he
    intro e p hp
    apply any_frames hw
    intro s t ht
    obtain ⟨ha, hb⟩ := edge_fields hp
    simp [covers_bits ht, ha, hb]
  have h₃ : pairwiseFrames disjointBits w ↔ ts.Pairwise SeparateTriangles := by
    apply pairwise_frames hw
    intro s t p q hp hq
    obtain ⟨ha, hb, hc⟩ := triple_fields hp
    simp only [disjointBits, not_bits, Bool.or_eq_true, covers_bits hq, ha, hb, hc,
      SeparateTriangles, not_or, and_assoc]
  simp only [partitionOK, Bool.and_eq_true, h₁, h₂, h₃, Partition, and_assoc]

private theorem rawAdj_bounds {n : ℕ} {es : List Edge} (hn : EndsOK n es)
    {a b : ℕ} (h : RawAdj es a b) : a < n ∧ b < n := by
  rcases h.2 with hab | hba
  · exact ⟨(hn _ hab).1, (hn _ hab).2.1⟩
  · exact ⟨(hn _ hba).2.1, (hn _ hba).1⟩

private theorem triangle_bounds {n : ℕ} {es : List Edge} (hn : EndsOK n es)
    {t : Triple} (h : TriangleOK es t) : t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n :=
  ⟨(rawAdj_bounds hn h.1).1, (rawAdj_bounds hn h.1).2, (rawAdj_bounds hn h.2.1).2⟩

private def vertices (n : ℕ) (t : Triple) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v.val = t.1 ∨ v.val = t.2.1 ∨ v.val = t.2.2)

private theorem mem_vertices {n : ℕ} {t : Triple} {v : Fin n} :
    v ∈ vertices n t ↔ HasVertex t v.val := by
  simp [vertices, HasVertex]

private theorem vertices_eq {n : ℕ} (a b c : Fin n) :
    vertices n (a.val, b.val, c.val) = {a, b, c} := by
  ext v
  simp [mem_vertices, HasVertex, Fin.ext_iff]

private theorem vertices_clique (i : EdgePartitionIntoTrianglesInstance) (hn : EndsOK i.1 i.2)
    {t : Triple} (h : TriangleOK i.2 t) : (Graph i).IsNClique 3 (vertices i.1 t) := by
  obtain ⟨ha, hb, hc⟩ := triangle_bounds hn h
  let a : Fin i.1 := ⟨t.1, ha⟩
  let b : Fin i.1 := ⟨t.2.1, hb⟩
  let c : Fin i.1 := ⟨t.2.2, hc⟩
  change (Graph i).IsNClique 3 (vertices i.1 (a.val, b.val, c.val))
  rw [vertices_eq]
  have hab := (graph_adj i a b).mpr h.1
  have hac := (graph_adj i a c).mpr h.2.1
  have hbc := (graph_adj i b c).mpr h.2.2
  refine ⟨?_, Finset.card_eq_three.mpr ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩⟩
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | contradiction | assumption | exact SimpleGraph.Adj.symm (by assumption)

private theorem triangle_of_clique {i : EdgePartitionIntoTrianglesInstance} {s : Finset (Fin i.1)}
    (h : (Graph i).IsNClique 3 s) :
    ∃ t, vertices i.1 t = s ∧ TriangleOK i.2 t := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h.2
  refine ⟨(a.val, b.val, c.val), vertices_eq _ _ _, ?_⟩
  exact ⟨(graph_adj i a b).mp (h.1 (by simp) (by simp) hab),
    (graph_adj i a c).mp (h.1 (by simp) (by simp) hac),
    (graph_adj i b c).mp (h.1 (by simp) (by simp) hbc)⟩

private theorem separate_triangles {s t : Triple} (h : SeparateTriangles s t)
    (a b : ℕ) (hne : a ≠ b) (hs : Covers s a b) (ht : Covers t a b) : False := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨ha, hb⟩ := hs
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact hne rfl | exact h₁ ht | exact h₂ ht | exact h₃ ht |
      exact h₁ ht.symm | exact h₂ ht.symm | exact h₃ ht.symm

private theorem unique_cover {ts : List Triple} (ht : ts.Pairwise SeparateTriangles)
    {a b : ℕ} (hab : a ≠ b) {s t : Triple} (hs : s ∈ ts) (ht' : t ∈ ts)
    (hsa : Covers s a b) (hta : Covers t a b) : s = t := by
  induction ts with
  | nil => simp at hs
  | cons z zs ih =>
    obtain ⟨hz, hp⟩ := List.pairwise_cons.mp ht
    rcases List.mem_cons.mp hs with hsz | hsz <;> rcases List.mem_cons.mp ht' with htz | htz
    · exact hsz.trans htz.symm
    · subst s
      exact (separate_triangles (hz t htz) _ _ hab hsa hta).elim
    · subst t
      exact (separate_triangles (hz s hsz) _ _ hab hta hsa).elim
    · exact ih hp hsz htz

private theorem feasible_of_partition (i : EdgePartitionIntoTrianglesInstance)
    (hn : EndsOK i.1 i.2) {ts : List Triple} (h : Partition i.2 ts) :
    EdgePartitionIntoTrianglesFeasible i := by
  classical
  refine ⟨ts.toFinset.image (vertices i.1), ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact vertices_clique i hn (h.1 _ (List.mem_toFinset.mp ht))
  · intro a b hab
    have hadj := (graph_adj i a b).mp hab
    obtain ⟨t, ht, hcov⟩ : ∃ t ∈ ts, Covers t a.val b.val := by
      rcases hadj.2 with h' | h'
      · exact h.2.1 _ h'
      · obtain ⟨t, ht, hcov⟩ := h.2.1 _ h'
        exact ⟨t, ht, hcov.symm⟩
    refine ⟨vertices i.1 t, ⟨Finset.mem_image.mpr ⟨t, List.mem_toFinset.mpr ht, rfl⟩,
      mem_vertices.mpr hcov.1, mem_vertices.mpr hcov.2⟩, ?_⟩
    rintro s ⟨hs, hsa, hsb⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    congr 1
    exact unique_cover h.2.2 hadj.1 (List.mem_toFinset.mp hq) ht
      ⟨mem_vertices.mp hsa, mem_vertices.mp hsb⟩ hcov

private theorem short_partition (i : EdgePartitionIntoTrianglesInstance) (hn : EndsOK i.1 i.2)
    (hf : EdgePartitionIntoTrianglesFeasible i) :
    ∃ ts : List Triple, Partition i.2 ts ∧ ts.length ≤ i.2.length := by
  classical
  obtain ⟨T, hT, hcov⟩ := hf
  choose pick hp hq using (fun s : {s // s ∈ T} => triangle_of_clique (hT s.val s.property))
  have same_triangle (s t : {s // s ∈ T}) {a b : ℕ} (h : RawAdj i.2 a b)
      (hs : Covers (pick s) a b) (ht : Covers (pick t) a b) : s = t := by
    obtain ⟨ha, hb⟩ := rawAdj_bounds hn h
    let u : Fin i.1 := ⟨a, ha⟩
    let v : Fin i.1 := ⟨b, hb⟩
    obtain ⟨z, -, hz⟩ := hcov u v ((graph_adj i u v).mpr h)
    have incl (s : {s // s ∈ T}) (hs : Covers (pick s) a b) :
        s.val ∈ T ∧ u ∈ s.val ∧ v ∈ s.val := by
      refine ⟨s.property, ?_⟩
      rw [← hp s]
      exact ⟨mem_vertices.mpr hs.1, mem_vertices.mpr hs.2⟩
    exact Subtype.ext ((hz _ (incl s hs)).trans (hz _ (incl t ht)).symm)
  refine ⟨T.attach.toList.map pick, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp ht
    exact hq s
  · intro e he
    obtain ⟨ha, hb, hab⟩ := hn e he
    let u : Fin i.1 := ⟨e.1, ha⟩
    let v : Fin i.1 := ⟨e.2, hb⟩
    obtain ⟨s, ⟨hs, hu, hv⟩, -⟩ :=
      hcov u v ((graph_adj i u v).mpr ⟨hab, Or.inl (by simpa using he)⟩)
    let a : {s // s ∈ T} := ⟨s, hs⟩
    refine ⟨pick a, List.mem_map.mpr ⟨a, by simp, rfl⟩, ?_⟩
    change u ∈ a.val at hu
    change v ∈ a.val at hv
    rw [← hp a] at hu hv
    exact ⟨mem_vertices.mp hu, mem_vertices.mp hv⟩
  · rw [List.pairwise_map]
    apply (Finset.nodup_toList T.attach).imp
    intro s t hne
    have exclusive {a b : ℕ} (h : RawAdj i.2 a b) (hs : Covers (pick s) a b) :
        ¬ Covers (pick t) a b :=
      fun ht => hne (same_triangle s t h hs ht)
    exact ⟨exclusive (hq s).1 ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩,
      exclusive (hq s).2.1 ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩,
      exclusive (hq s).2.2 ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩⟩
  · simp only [List.length_map, Finset.length_toList, Finset.card_attach]
    let edge (s : {s // s ∈ T}) : Edge :=
      if ((pick s).1, (pick s).2.1) ∈ i.2 then ((pick s).1, (pick s).2.1)
      else ((pick s).2.1, (pick s).1)
    have emem (s : {s // s ∈ T}) : edge s ∈ i.2 := by
      have hs := (hq s).1.2
      unfold edge
      split
      · assumption
      · exact hs.resolve_left ‹_›
    have ecov (s : {s // s ∈ T}) : Covers (pick s) (edge s).1 (edge s).2 := by
      unfold edge
      split
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
    have hcard : T.attach.card ≤ i.2.toFinset.card := by
      apply Finset.card_le_card_of_injOn edge
      · exact fun s _ => List.mem_toFinset.mpr (emem s)
      · intro s _ t _ he
        have hne := (hn _ (emem s)).2.2
        have ha : RawAdj i.2 (edge s).1 (edge s).2 :=
          ⟨hne, Or.inl (by simpa using emem s)⟩
        exact same_triangle s t ha (ecov s) (by rw [he]; exact ecov t)
    simpa using hcard.trans (List.toFinset_card_le i.2)

private theorem encode_triples_length (ts : List Triple) (m : ℕ)
    (hs : ∀ t ∈ ts, t.1.size ≤ m ∧ t.2.1.size ≤ m ∧ t.2.2.size ≤ m) :
    (bitEncode ts).length ≤ ts.length * (10 * m + 5) := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    obtain ⟨ha, hb, hc⟩ := hs t (by simp)
    have ht := ih (fun p hp => hs p (by simp [hp]))
    change (delimit (delimit (bitEncode t.1) ++ bitEncode t.2) ++ bitEncode ts).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem decoded_size_le {x : Bits} {i : EdgePartitionIntoTrianglesInstance}
    (hi : bitDecode x = some i) : i.1.size ≤ x.length + 1 := by
  obtain ⟨n, es⟩ := i
  obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hi
  have h : (decodeNat p).size ≤ p.length + 1 := by
    rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact length_normalizeNat_le p
  rw [nat_field hp] at h
  simp only [List.length_append, length_delimit]
  exact by omega

private theorem verify_correct (x : Bits) :
    edgePartitionIntoTrianglesK4FreeDec x ↔
      ∃ w : Bits, w.length ≤ 15 * (x.length + 1) ^ 2 ∧ verify (x, w) := by
  classical
  cases hi : bitDecode (α := EdgePartitionIntoTrianglesInstance) x with
  | none => simp [edgePartitionIntoTrianglesK4FreeDec, verify, verifyRaw, hi]
  | some i =>
    have hends (h : WellFormed i) : EndsOK i.1 i.2 :=
      fun e he => ⟨(h.1.2 e he).1, (h.1.2 e he).2.1, (h.1.2 e he).2.2.1⟩
    simp only [edgePartitionIntoTrianglesK4FreeDec, hi, decide_eq_true_eq]
    constructor
    · rintro ⟨hg, hf⟩
      obtain ⟨ts, ht, hl⟩ := short_partition i (hends hg) hf
      have he := (decode_pair_fields (a := i.1) (b := i.2) hi).2
      have hle := (hl.trans (decoded_list_length_le he)).trans (length_afterFrame_le x)
      have hm := decoded_size_le hi
      refine ⟨bitEncode ts, ?_, ?_⟩
      · have hlen := encode_triples_length ts (x.length + 1) (fun t hmem => by
          obtain ⟨ha, hb, hc⟩ := triangle_bounds (hends hg) (ht.1 t hmem)
          exact ⟨(Nat.size_le_size ha.le).trans hm, (Nat.size_le_size hb.le).trans hm,
            (Nat.size_le_size hc.le).trans hm⟩)
        refine hlen.trans ?_
        calc
          ts.length * (10 * (x.length + 1) + 5) ≤ (x.length + 1) * (15 * (x.length + 1)) :=
            Nat.mul_le_mul (hle.trans (Nat.le_succ _)) (by omega)
          _ = 15 * (x.length + 1) ^ 2 := by ring
      · simp [verify, verifyRaw, hi, (graph_ok hi).mpr hg,
          (partition_ok he (bitDecode_bitEncode ts)).mpr ht]
    · rintro ⟨w, -, hw⟩
      cases hd : bitDecode (α := List Triple) w with
      | none => simp [verify, verifyRaw, hd] at hw
      | some ts =>
        have hv : graphOK (firstFrame x) (afterFrame x) ∧ partitionOK (afterFrame x) w := by
          simpa [verify, verifyRaw, hi, hd] using hw
        have hg := (graph_ok hi).mp hv.1
        have he := (decode_pair_fields (a := i.1) (b := i.2) hi).2
        exact ⟨hg, feasible_of_partition i (hends hg) ((partition_ok he hd).mp hv.2)⟩

end Helpers

/-- **EDGE PARTITION INTO TRIANGLES for `K₄`-free graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem edgePartitionIntoTrianglesK4Free_mem_NP :
    edgePartitionIntoTrianglesK4FreeDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨Polynomial.C 15 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  simpa using verify_correct x

end MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free
