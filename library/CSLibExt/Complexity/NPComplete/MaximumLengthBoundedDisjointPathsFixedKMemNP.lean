/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedKDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedKMemNP
import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MAXIMUM LENGTH-BOUNDED DISJOINT PATHS with fixed `K ≥ 5` belongs to NP

A certificate lists the internal vertices of each path in order. An empty list represents the
single-edge path from `s` to `t`. The verifier uses the original binary vertex count and explicit
undirected edge list, and checks the bound on the number of edges in each path.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedK

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaximumLengthBoundedDisjointPaths
open MaximumFixedLengthDisjointPathsFixedK (flatten_decode join_codes)
open MaximumLengthBoundedEdgeDisjointPathsFixedK (containsArc containsArc_iff polyContainsArc)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameCount StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)
private abbrev Rows := List (List ℕ)

private def adjacent (E : Edges) (a b : ℕ) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

private def rowOk (K : ℕ) (E : Edges) (s t : ℕ) (r : List ℕ) : Prop :=
  r.length < K ∧ (s :: (r ++ [t])).IsChain (adjacent E)

private def rowsOk (K : ℕ) (E : Edges) (s t : ℕ) (C : Rows) : Prop :=
  C.Nodup ∧ C.flatten.Nodup ∧ s ∉ C.flatten ∧ t ∉ C.flatten ∧ ∀ r ∈ C, rowOk K E s t r

/-! ### Verification on framed lists -/

private def src (x : Bits) := firstFrame (afterFrame (afterFrame x))
private def dst (x : Bits) := firstFrame (afterFrame (afterFrame (afterFrame x)))
private def edgeBits (x : Bits) := firstFrame (afterFrame x)
private def demand (x : Bits) := afterFrame (afterFrame (afterFrame (afterFrame x)))

private def next (D a b : Bits) : Bool := containsArc D a b || containsArc D b a

private def checkRow (K : ℕ) (x r : Bits) : Bool :=
  !frameLt (encodeNat (K - 1)) r &&
    all2 next (edgeBits x) (delimit (src x) ++ r) (r ++ delimit (dst x))

private theorem checkRow_iff {x w : Bits} {K : ℕ} {E : Edges} {r : List ℕ}
    (hK : 0 < K) (he : bitDecode (edgeBits x) = some E) (hr : bitDecode w = some r) :
    checkRow K x w = true ↔ rowOk K E (decodeNat (src x)) (decodeNat (dst x)) r := by
  classical
  have hs : bitDecode (delimit (src x) ++ w) = some (decodeNat (src x) :: r) := by
    rw [decode_list_delimit, hr]
    rfl
  have ht : bitDecode (α := List ℕ) (delimit (dst x)) = some [decodeNat (dst x)] := by
    rw [← List.append_nil (delimit (dst x)), decode_list_delimit]
    rfl
  rw [checkRow, Bool.and_eq_true, frameLt_decode hr, decode_encodeNat,
    all2_decode (Q := fun a b => decide (adjacent E a b)) hs (join_codes hr ht)]
  · rw [rowOk, ← List.cons_append, List.isChain_cons_append_singleton_iff_forall₂,
      List.forall₂_iff_zip]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.all_eq_true,
      decide_eq_true_eq, Bool.and_eq_true, Prod.forall]
    exact and_congr_left' (by omega)
  · intro a b u v hu hv
    rw [Bool.eq_iff_iff]
    simp only [next, Bool.or_eq_true, containsArc_iff he, Option.some.inj hu,
      Option.some.inj hv]
    exact (@decide_eq_true_iff (adjacent E u v) (Classical.propDecidable _)).symm

private def avoids (p a : Bits) : Bool :=
  !decide (decodeNat (firstFrame p) = decodeNat a) &&
    !decide (decodeNat (afterFrame p) = decodeNat a)

private theorem avoids_iff {w : Bits} {l : List ℕ} (h : bitDecode w = some l) (S T : Bits) :
    allF avoids (delimit S ++ T) w = true ↔ decodeNat S ∉ l ∧ decodeNat T ∉ l := by
  rw [allF_decode (Q := fun a => !decide (decodeNat S = a) && !decide (decodeNat T = a)) h]
  · simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro h
      exact ⟨fun hs => (h _ hs).1 rfl, fun ht => (h _ ht).2 rfl⟩
    · exact fun ⟨hs, ht⟩ a ha => ⟨fun e => hs (e ▸ ha), fun e => ht (e ▸ ha)⟩
  · intro p a hp
    simp [avoids, Option.some.inj hp]

-- Flattening loses empty rows; reject repeated raw rows so the direct path is counted once.
private def rawDistinct (w : Bits) : Bool := countCheck false w [true, true]

private theorem rawDistinct_iff {w : Bits} {ps : List Bits} (h : undelimitBlocks w = some ps) :
    rawDistinct w = true ↔ ps.Nodup := by
  rw [rawDistinct, countCheck, h, List.all_eq_true, List.nodup_iff_count_eq_one]
  simp only [beq_iff_eq, decide_eq_false_iff_not, List.length_cons, List.length_nil]
  exact forall_congr' fun p => forall_congr' fun hp => by
    have := List.count_pos_iff.mpr hp
    omega

private theorem empty_row_code {p : Bits} (h : bitDecode p = some ([] : List ℕ)) : p = [] := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, hm⟩ := Option.map_eq_some_iff.mp h
  have : ps = [] := List.map_eq_nil_iff.mp hm
  simp [blocks_decode_sound hp, this]

private theorem rows_pairwise {C : Rows} (hC : C.flatten.Nodup) {i j : Fin C.length}
    (hij : i ≠ j) : (C.get i).Disjoint (C.get j) := by
  have h := (List.nodup_flatten.mp hC).2
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact h.rel_get_of_lt hlt
  · exact (h.rel_get_of_lt hlt).symm

private theorem rawDistinct_decode {w : Bits} {C : Rows} (hC : bitDecode w = some C)
    (hf : C.flatten.Nodup) : rawDistinct w = true ↔ C.Nodup := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at hC
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp hC
  have hdec := List.mapM_eq_some_iff_forall₂.mp hm
  rw [rawDistinct_iff hp, List.nodup_iff_injective_get, List.nodup_iff_injective_get]
  constructor
  · intro hraw i j he
    by_contra hn
    have hi : C.get i = [] := by
      by_contra h
      have hm' := List.head_mem h
      exact List.disjoint_left.mp (rows_pairwise hf hn) hm' (he ▸ hm')
    let a := i.cast hdec.length_eq.symm
    let b := j.cast hdec.length_eq.symm
    have ha := empty_row_code (hi ▸ hdec.get a.isLt i.isLt)
    have hb := empty_row_code ((he.symm.trans hi) ▸ hdec.get b.isLt j.isLt)
    exact hn (Fin.ext (congrArg (Fin.val : Fin ps.length → ℕ) (hraw (ha.trans hb.symm))))
  · intro hrows i j hij
    let a := i.cast hdec.length_eq
    let b := j.cast hdec.length_eq
    have ha := hdec.get i.isLt a.isLt
    have hb := hdec.get j.isLt b.isLt
    have heq : C.get a = C.get b := Option.some.inj (ha.symm.trans (hij ▸ hb))
    exact Fin.ext (congrArg (Fin.val : Fin C.length → ℕ) (hrows heq))

private def verify (K : ℕ) (q : Bits × Bits) : Bool :=
  let (x, w) := q
  let N := firstFrame x
  let S := src x
  let T := dst x
  let J := demand x
  let flat := unframeBits w
  (bitDecode (α := FixedBoundInstance) x).isSome && (bitDecode (α := Rows) w).isSome &&
    MaximumLengthBoundedEdgeDisjointPathsFixedK.simple N (edgeBits x) &&
    decide (decodeNat S < decodeNat N) && decide (decodeNat T < decodeNat N) &&
    !decide (decodeNat S = decodeNat T) && decide (decodeNat [] < decodeNat J) &&
    !decide (decodeNat N < decodeNat J) && !decide (decodeNat N < decodeNat (encodeNat K)) &&
    frameCountEq J w && allF (checkRow K) x w && rawDistinct w &&
    (bitDecode (α := List ℕ) flat).any (fun l => decide l.Nodup) &&
    allF avoids (delimit S ++ T) flat

private theorem verify_iff {x w : Bits} {n s t J K : ℕ} {E : Edges} {C : Rows}
    (hK : 0 < K) (hx : bitDecode x = some (n, E, s, t, J)) (hw : bitDecode w = some C) :
    verify K (x, w) = true ↔ WellFormed (n, E, s, t, J, K) ∧ C.length = J ∧ rowsOk K E s t C := by
  classical
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨he, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hs, h₃⟩ := decode_pair_fields h₂
  obtain ⟨ht, hj⟩ := decode_pair_fields h₃
  have hn' : decodeNat (firstFrame x) = n := Option.some.inj hn
  have he' : bitDecode (edgeBits x) = some E := he
  have hs' : decodeNat (src x) = s := Option.some.inj hs
  have ht' : decodeNat (dst x) = t := Option.some.inj ht
  have hj' : decodeNat (demand x) = J := Option.some.inj hj
  have hflat := flatten_decode hw
  have hall : allF (checkRow K) x w = true ↔ ∀ r ∈ C, rowOk K E s t r := by
    rw [allF_decode (Q := fun r => decide (rowOk K E s t r)) hw (fun a r ha => by
      rw [Bool.eq_iff_iff, checkRow_iff hK he' ha, hs', ht', decide_eq_true_iff])]
    simp
  simp only [verify, hx, hw, hflat, Option.isSome_some, Option.any_some, Bool.true_and,
    Bool.and_eq_true, MaximumLengthBoundedEdgeDisjointPathsFixedK.simple_iff he',
    avoids_iff hflat, hall, frameCountEq_decode hw, hn', hs', ht', hj', decode_encodeNat,
    show decodeNat [] = 0 from rfl, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq, WellFormed, hK, true_and, rowsOk, ne_eq, and_assoc]
  constructor
  · rintro ⟨hne, he, hs, ht, hst, hj, hjn, hkn, hl, hr, hd, hf, havs, havt⟩
    exact ⟨hne, he, hs, ht, hst, hj, hjn, hkn, hl, (rawDistinct_decode hw hf).mp hd,
      hf, havs, havt, hr⟩
  · rintro ⟨hne, he, hs, ht, hst, hj, hjn, hkn, hl, hc, hf, havs, havt, hr⟩
    exact ⟨hne, he, hs, ht, hst, hj, hjn, hkn, hl, hr, (rawDistinct_decode hw hf).mpr hc,
      hf, havs, havt⟩

private theorem polyVerify (K : ℕ) : IsPolyTime (verify K) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have st := a.comp a
  have hs := st.comp f
  have ht := (st.comp a).comp f
  have hj := (st.comp a).comp a
  have he := a.comp f
  have hnext : IsPolyTime fun z => next (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) :=
    combine Bool.or (polyContainsArc f (a.comp f) st) (polyContainsArc f st (a.comp f))
  have hrow : IsPolyTime fun z => checkRow K (firstFrame z) (afterFrame z) := by
    exact combine Bool.and (polyNotB (polyFrameLt (polyConst (encodeNat (K - 1))) a))
      (polyAll2 hnext (f.comp he) (polyPack (f.comp hs) a)
        (polyAppend a ((f.comp ht).comp polyDelimit)))
  have havoids : IsPolyTime fun z => avoids (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyNotB (polyNatEq (f.comp f) a)) (polyNotB (polyNatEq (f.comp a) a))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have n := x.comp f
  have e := x.comp he
  have s := x.comp hs
  have t := x.comp ht
  have j := x.comp hj
  have flat := w.comp hu
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have inst : PolyDecodable FixedBoundInstance := polyDecodable_prod nat
    (polyDecodable_prod (polyDecodable_list pair) (polyDecodable_prod nat pair))
  have cert : PolyDecodable Rows := polyDecodable_list (polyDecodable_list nat)
  have hg := MaximumLengthBoundedEdgeDisjointPathsFixedK.polySimple n e
  have h₀ := combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) hg
  have h₁ := combine Bool.and (combine Bool.and (combine Bool.and h₀ (polyNatLt s n))
    (polyNatLt t n)) (polyNotB (polyNatEq s t))
  have h₂ := combine Bool.and (combine Bool.and (combine Bool.and h₁ (polyNatLt (polyConst []) j))
    (polyNotB (polyNatLt n j))) (polyNotB (polyNatLt n (polyConst (encodeNat K))))
  have h₃ := combine Bool.and (combine Bool.and h₂ (polyFrameCountEq j w)) (polyAllF hrow x w)
  have hd : IsPolyTime fun z => rawDistinct (unframeBits (afterFrame z)) :=
    (polyPair w (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have h := combine Bool.and
    (combine Bool.and (combine Bool.and h₃ hd) (BanksWinner.polyNodupNat flat))
    (polyAllF havoids (polyPack s t) flat)
  refine polyFromRaw h ?_
  rintro ⟨u, v⟩
  simp only [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### From certificates to paths and back -/

open SimpleGraph in
private theorem walk_interior {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (w : G.Walk u v) (hne : u ≠ v) :
    w.support.map Fin.val = u.val :: (w.support.tail.dropLast.map Fin.val ++ [v.val]) := by
  have ht : w.support.tail ≠ [] := by
    have hlen := w.length_support
    have hp := w.not_nil_of_ne hne
    have hpos : 0 < w.length := Nat.pos_of_ne_zero (fun h => hp (Walk.length_eq_zero_iff.mp h))
    rw [← List.length_pos_iff, List.length_tail, hlen]
    omega
  have h := List.dropLast_append_getLast ht
  rw [List.getLast_tail, Walk.getLast_support] at h
  simpa only [List.map_cons, List.map_append, List.map_nil, Walk.cons_tail_support] using
    (congrArg (fun l => (u :: l).map Fin.val) h).symm

private theorem covered {E : Edges} {s t : ℕ} {r : List ℕ}
    (h : (s :: (r ++ [t])).IsChain (adjacent E)) : r ++ [t] ⊆ E.map Prod.fst ++ E.map Prod.snd := by
  rw [← List.cons_append, List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip] at h
  rw [← List.map_snd_zip (l₁ := s :: r) (l₂ := r ++ [t]) (by simp)]
  intro a ha
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp ha
  rcases h.2 huv with he | he
  · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) he)
  · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) he)

private theorem row_vertex_lt {n s t J K a : ℕ} {E : Edges} {r : List ℕ}
    (hw : WellFormed (n, E, s, t, J, K)) (hr : (s :: (r ++ [t])).IsChain (adjacent E))
    (ha : a ∈ r) : a < n := by
  rcases List.mem_append.mp (covered hr (List.mem_append_left _ ha)) with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact (hw.1.2 e he).1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact (hw.1.2 e he).2.1

private theorem path_of_row {n s t J K : ℕ} {E : Edges} {r : List ℕ}
    (hw : WellFormed (n, E, s, t, J, K)) (hr : rowOk K E s t r)
    (hd : (s :: (r ++ [t])).Nodup) :
    ∃ p : (Graph (n, E, s, t, J, K)).Path ⟨s, hw.2.1⟩ ⟨t, hw.2.2.1⟩,
      p.val.support.map Fin.val = s :: (r ++ [t]) ∧ p.val.length ≤ K := by
  let u : Fin n := ⟨s, hw.2.1⟩
  let v : Fin n := ⟨t, hw.2.2.1⟩
  have hb (a : ℕ) (ha : a ∈ r) : a < n := row_vertex_lt hw hr.2 ha
  let l := u :: (r.attach.map (fun a => (⟨a.val, hb a.val a.property⟩ : Fin n)) ++ [v])
  have hm : l.map Fin.val = s :: (r ++ [t]) := by simp [l, u, v, Function.comp_def]
  have hc : l.IsChain (Graph (n, E, s, t, J, K)).Adj := by
    have h := hr.2
    rw [← hm, List.isChain_map] at h
    refine h.imp fun a b hab => ⟨?_, hab⟩
    rcases hab with he | he
    · exact fun e => (hw.1.2 _ he).2.2.1 (congrArg Fin.val e)
    · exact fun e => (hw.1.2 _ he).2.2.1 (congrArg Fin.val e.symm)
  let p := SimpleGraph.Walk.ofSupport l (by simp [l]) hc
  let w := p.copy (show l.head _ = u by simp [l]) (show l.getLast _ = v by simp [l])
  have hs : w.support.map Fin.val = s :: (r ++ [t]) := by
    simp only [w, SimpleGraph.Walk.support_copy, p, SimpleGraph.Walk.support_ofSupport, hm]
  have hpath := SimpleGraph.Walk.IsPath.mk' (List.Nodup.of_map Fin.val (hs.symm ▸ hd))
  refine ⟨⟨w, hpath⟩, hs, ?_⟩
  change w.length ≤ K
  have hlen := congrArg List.length hs
  simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_cons,
    List.length_append, List.length_nil] at hlen
  have := hr.1
  omega

private theorem feasible_of_rows {n s t J K : ℕ} {E : Edges} {C : Rows}
    (hw : WellFormed (n, E, s, t, J, K)) (hl : C.length = J) (hc : rowsOk K E s t C) :
    MaximumLengthBoundedDisjointPathsFeasible (n, E, s, t, J, K) := by
  subst J
  obtain ⟨hC, hflat, hs, ht, hr⟩ := hc
  have hnd (r : List ℕ) (hm : r ∈ C) : (s :: (r ++ [t])).Nodup := by
    have h := (List.nodup_flatten.mp hflat).1 _ hm
    rw [List.nodup_cons, List.nodup_append']
    refine ⟨?_, h, by simp, List.disjoint_left.mpr ?_⟩
    · exact fun ha => (List.mem_append.mp ha).elim
        (fun hb => hs (List.mem_flatten.mpr ⟨r, hm, hb⟩))
        (fun hb => hw.2.2.2.1 (List.mem_singleton.mp hb))
    · intro a ha hm'
      exact ht (List.mem_flatten.mpr ⟨r, hm, List.mem_singleton.mp hm' ▸ ha⟩)
  choose paths hsupport hlength using fun j : Fin C.length =>
    path_of_row hw (hr _ (C.get_mem j)) (hnd _ (C.get_mem j))
  refine ⟨hw.2.1, hw.2.2.1, paths, ?_, ?_, hlength⟩
  · intro i j h
    apply hC.get_inj_iff.mp
    have he := congrArg (fun p : (Graph (n, E, s, t, C.length, K)).Path
      ⟨s, hw.2.1⟩ ⟨t, hw.2.2.1⟩ => p.val.support.map Fin.val) h
    rw [hsupport, hsupport] at he
    exact List.append_cancel_right (List.cons.inj he).2
  · intro i j hij a ha hb
    have hi := List.mem_map_of_mem (f := Fin.val) ha
    have hj := List.mem_map_of_mem (f := Fin.val) hb
    rw [hsupport] at hi hj
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi hj
    by_cases h : a.val = s ∨ a.val = t
    · exact h.imp Fin.ext Fin.ext
    · obtain ⟨hsa, hta⟩ := not_or.mp h
      exact False.elim (List.disjoint_left.mp (rows_pairwise hflat hij)
        ((hi.resolve_left hsa).resolve_right hta) ((hj.resolve_left hsa).resolve_right hta))

private theorem rows_of_feasible {n s t J K : ℕ} {E : Edges}
    (hst : s ≠ t) (hf : MaximumLengthBoundedDisjointPathsFeasible (n, E, s, t, J, K)) :
    ∃ C : Rows, C.length = J ∧ rowsOk K E s t C := by
  obtain ⟨hs, ht, paths, hinj, hd, hl⟩ := hf
  let row (j : Fin J) := (paths j).val.support.tail.dropLast.map Fin.val
  have hm (j) : (paths j).val.support.map Fin.val = s :: (row j ++ [t]) :=
    walk_interior _ (fun e => hst (congrArg Fin.val e))
  have hn (j) : (s :: (row j ++ [t])).Nodup :=
    hm j ▸ (paths j).property.support_nodup.map Fin.val_injective
  have hi (j) : (row j).Nodup ∧ s ∉ row j ∧ t ∉ row j := by
    have h := hn j
    rw [List.nodup_cons, List.nodup_append'] at h
    exact ⟨h.2.1, fun h' => h.1 (List.mem_append_left _ h'),
      fun h' => List.disjoint_left.mp h.2.2.2 h' (by simp)⟩
  refine ⟨List.ofFn row, List.length_ofFn, List.nodup_ofFn.mpr ?_,
    List.nodup_flatten.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    apply hinj
    apply Subtype.ext
    apply SimpleGraph.Walk.support_injective
    apply (List.map_injective_iff.mpr Fin.val_injective)
    rw [hm, hm, hij]
  · exact List.forall_mem_ofFn_iff.mpr fun j => (hi j).1
  · refine List.pairwise_ofFn.mpr fun i j hij => List.disjoint_left.mpr ?_
    intro a ha hb
    have hap : a ∈ (paths i).val.support.map Fin.val := by simp [hm, ha]
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hap
    have hvj : v ∈ (paths j).val.support := by
      rw [← List.mem_map_of_injective Fin.val_injective, hm]
      simp [hb]
    rcases hd i j hij.ne v hv hvj with h | h
    · exact (hi j).2.1 (by simpa [h] using hb)
    · exact (hi j).2.2 (by simpa [h] using hb)
  · intro h
    obtain ⟨r, hr, ha⟩ := List.mem_flatten.mp h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact (hi j).2.1 ha
  · intro h
    obtain ⟨r, hr, ha⟩ := List.mem_flatten.mp h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact (hi j).2.2 ha
  · refine List.forall_mem_ofFn_iff.mpr fun j => ⟨?_, ?_⟩
    · have he := congrArg List.length (hm j)
      simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_cons,
        List.length_append, List.length_nil] at he
      have hlj : (paths j).val.length ≤ K := hl j
      omega
    · rw [← hm]
      exact List.isChain_map_of_isChain Fin.val (fun _ _ h => h.2) (paths j).val.isChain_adj_support

/-! ### Bounding the certificate in bits -/

private theorem certificate_length {x : Bits} {n s t J K : ℕ} {E : Edges} {C : Rows}
    (hx : bitDecode x = some (n, E, s, t, J)) (hw : WellFormed (n, E, s, t, J, K))
    (hc : rowsOk K E s t C) :
    (bitEncode C).length ≤ (2 * x.length) * (2 * ((2 * x.length) * (2 * x.length + 1)) + 1) := by
  let vertices := E.map Prod.fst ++ E.map Prod.snd
  have key_mem (r : List ℕ) : r.headD t ∈ r ++ [t] := by cases r <;> simp
  have hk (r) (hr : r ∈ C) : r.headD t ∈ vertices := covered (hc.2.2.2.2 r hr).2 (key_mem r)
  have hd : (C.map (·.headD t)).Nodup := by
    rw [List.Nodup, List.pairwise_map, List.pairwise_iff_get]
    intro i j hij
    have hneq : C.get i ≠ C.get j := fun h => hij.ne (hc.1.get_inj_iff.mp h)
    have hdis := rows_pairwise hc.2.1 hij.ne
    have hs (a : Fin C.length) : t ∉ C.get a := fun h =>
      hc.2.2.2.1 (List.mem_flatten.mpr ⟨_, C.get_mem a, h⟩)
    have hsi := hs i
    have hsj := hs j
    cases hi : C.get i <;> cases hj : C.get j <;> simp_all [List.disjoint_left]
    all_goals grind
  have hj := hd.length_le_of_subset (show C.map (·.headD t) ⊆ vertices from
    fun a ha => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha; exact hk r hr)
  have hC : C.length ≤ 2 * x.length := by
    simp only [List.length_map, vertices, List.length_append] at hj
    have he := decoded_middle_list_length_le hx
    omega
  obtain ⟨N, r, hx', hn, _⟩ := decoded_pair_parts hx
  have hn' : n.size ≤ x.length := by
    have h := MinimumEquivalentDigraph.size_decodeNat_le N
    rw [Option.some.inj hn] at h
    rw [hx', List.length_append, length_delimit]
    omega
  refine (MinimumEquivalentDigraph.length_encode_list_le C ((2 * x.length) * (2 * x.length + 1))
    ?_).trans (Nat.mul_le_mul_right _ hC)
  intro l hl
  have h := (hc.2.2.2.2 l hl).2
  have hlen := (List.nodup_flatten.mp hc.2.1).1 l hl |>.length_le_of_subset
    (show l ⊆ vertices from fun _ ha => covered h (List.mem_append_left _ ha))
  have hlx : l.length ≤ 2 * x.length := by
    simp only [vertices, List.length_append, List.length_map] at hlen
    have he := decoded_middle_list_length_le hx
    omega
  exact (list_nat_encode_length_le l x.length fun a ha =>
    (Nat.size_le_size (row_vertex_lt hw h ha).le).trans hn').trans (Nat.mul_le_mul_right _ hlx)

/-- **MAXIMUM LENGTH-BOUNDED DISJOINT PATHS belongs to NP for every fixed `K ≥ 5`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumLengthBoundedDisjointPathsFixedK_mem_NP (K : ℕ) (hK : 5 ≤ K) :
    fixedBoundDec K ∈ Cslib.Complexity.NP := by
  classical
  have hp : 0 < K := by omega
  refine ⟨2 * Polynomial.X * (2 * ((2 * Polynomial.X) * (2 * Polynomial.X + 1)) + 1),
    verify K, polyVerify K, fun x => ?_⟩
  cases hx : bitDecode (α := FixedBoundInstance) x with
  | none => simp [fixedBoundDec, hx, verify]
  | some i =>
    obtain ⟨n, E, s, t, J⟩ := i
    simp only [fixedBoundDec, hx, decide_eq_true_eq, withBound]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hl, hc⟩ := rows_of_feasible hw.2.2.2.1 hf
      refine ⟨bitEncode C, ?_, (verify_iff hp hx (bitDecode_bitEncode C)).mpr ⟨hw, hl, hc⟩⟩
      simpa using certificate_length hx hw hc
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Rows) w with
      | none => simp [verify, hc] at hv
      | some C =>
        obtain ⟨hw, hl, hr⟩ := (verify_iff hp hx hc).mp hv
        exact ⟨hw, feasible_of_rows hw hl hr⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedK
