/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DisjointConnectingPathsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.List.OfFn

/-!
# DISJOINT CONNECTING PATHS belongs to NP

The certificate lists the vertex sequences in the order of the requested pairs. For each pair
`(s, t)` the verifier checks that its sequence `W` contains both endpoints and that each step
in `s :: W ++ [t]` stays put or follows an edge. This padding makes the step check a comparison
of two lists of equal length. Removing repetitions yields a path using only vertices of `W`.
A single distinctness test on the concatenation of the sequences ensures disjointness.

The verifier never enumerates the vertices. A simple path has at most one vertex plus the number
of endpoint occurrences in the edge list, even when the binary vertex count is very large.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MinimumEquivalentDigraph (list_frames length_encode_list_le size_decodeNat_le)

private abbrev Bits := List Bool
private abbrev Pairs := List (ℕ × ℕ)

private def steps (E : Pairs) (s t : ℕ) (W : List ℕ) : Bool :=
  ((s :: W).zip (W ++ [t])).all fun z =>
    decide (z.1 = z.2) || E.contains z || E.contains (z.2, z.1)

private def route (E : Pairs) (p : ℕ × ℕ) (W : List ℕ) : Bool :=
  !decide (p.1 = p.2) && W.any (fun a => decide (a = p.1)) &&
    W.any (fun a => decide (a = p.2)) && steps E p.1 p.2 W

private def check (i : DisjointConnectingPathsInstance) (C : List (List ℕ)) : Bool :=
  decide i.2.1.Nodup && (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
    !decide (e.1 = e.2) && !i.2.1.contains (e.2, e.1)) && decide C.flatten.Nodup &&
    C.flatten.all (fun a => decide (a < i.1)) && (decide (i.2.2.length = C.length) &&
      (i.2.2.zip C).all fun z => route i.2.1 z.1 z.2)

/-! ### From padded sequences to paths and back -/

private theorem walk_of_steps {i : DisjointConnectingPathsInstance} (u v : Fin i.1)
    (W : List ℕ) (hb : ∀ x ∈ W, x < i.1) (hs : steps i.2.1 u v W = true) :
    ∃ q : (Graph i).Walk u v, ∀ x ∈ q.support, x.val ∈ u.val :: W ++ [v.val] := by
  induction W generalizing u with
  | nil =>
    have hs : (u.val = v.val ∨ (u.val, v.val) ∈ i.2.1) ∨ (v.val, u.val) ∈ i.2.1 := by
      simpa [steps] using hs
    by_cases huv : u = v
    · subst u; exact ⟨.nil, by simp⟩
    have hadj : (Graph i).Adj u v := by
      refine ⟨huv, ?_⟩
      rcases hs with (h | h) | h
      · exact (huv (Fin.ext h)).elim
      · exact Or.inl h
      · exact Or.inr h
    refine ⟨.cons hadj .nil, fun x hx => ?_⟩
    change x ∈ [u, v] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp
  | cons a W ih =>
    let w : Fin i.1 := ⟨a, hb a (by simp)⟩
    simp only [steps, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hs
    obtain ⟨q, hq⟩ := ih w (fun x hx => hb x (by simp [hx])) hs.2
    by_cases huw : u = w
    · subst u
      exact ⟨q, fun x hx => List.mem_cons_of_mem _ (hq x hx)⟩
    have hadj : (Graph i).Adj u w := by
      refine ⟨huw, ?_⟩
      rcases hs.1 with (h | h) | h
      · exact (huw (Fin.ext h)).elim
      · exact Or.inl h
      · exact Or.inr h
    refine ⟨.cons hadj q, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · exact List.mem_cons_of_mem _ (hq x hx)

private theorem steps_support {i : DisjointConnectingPathsInstance} {u v : Fin i.1}
    (q : (Graph i).Walk u v) : steps i.2.1 u v (q.support.map Fin.val) = true := by
  suffices ∀ a : Fin i.1, a = u ∨ (Graph i).Adj a u →
      steps i.2.1 a v (q.support.map Fin.val) = true from this u (Or.inl rfl)
  induction q with
  | nil =>
    rintro a (rfl | ⟨-, h⟩)
    · simp [steps]
    · simp [steps]; tauto
  | cons h q ih =>
    intro a ha
    have ht := ih _ (Or.inr h)
    simp only [steps, SimpleGraph.Walk.support_cons, List.map_cons, List.cons_append,
      List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem]
    refine ⟨?_, ht⟩
    rcases ha with rfl | ⟨-, h'⟩
    · exact Or.inl (Or.inl rfl)
    · exact h'.imp_left Or.inr

private theorem check_sound {i : DisjointConnectingPathsInstance} {C : List (List ℕ)}
    (h : check i C = true) : WellFormed i ∧ DisjointConnectingPathsFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.contains_iff_mem, and_assoc] at h
  obtain ⟨he, ha, hnd, hb, hl, hr⟩ := h
  let W (j : Fin i.2.2.length) := C[j.val]'(hl ▸ j.isLt)
  have hd (j l : Fin i.2.2.length) (hne : j ≠ l) : (W j).Disjoint (W l) := by
    have hp := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hnd).2
    rcases lt_or_gt_of_ne hne with hj | hj
    · exact hp j l (hl ▸ j.isLt) (hl ▸ l.isLt) hj
    · exact (hp l j (hl ▸ l.isLt) (hl ▸ j.isLt) hj).symm
  have hR (j : Fin i.2.2.length) :
      (i.2.2.get j).1 ≠ (i.2.2.get j).2 ∧ (i.2.2.get j).1 ∈ W j ∧
      (i.2.2.get j).2 ∈ W j ∧ steps i.2.1 (i.2.2.get j).1 (i.2.2.get j).2 (W j) = true := by
    have hj : j.val < (i.2.2.zip C).length := by simp [List.length_zip, ← hl]
    have hh := hr _ (List.getElem_mem hj)
    rw [List.getElem_zip] at hh
    simpa [route, and_assoc, W] using hh
  have hB (j : Fin i.2.2.length) (x : ℕ) (hx : x ∈ W j) : x < i.1 :=
    hb x (List.mem_flatten.mpr ⟨W j, List.getElem_mem _, hx⟩)
  have hP (j : Fin i.2.2.length) :
      ∃ p : (u : Fin i.1) × (v : Fin i.1) × (Graph i).Walk u v,
        (p.1.val = (i.2.2.get j).1 ∧ p.2.1.val = (i.2.2.get j).2 ∧ p.2.2.IsPath) ∧
        ∀ x ∈ p.2.2.support, x.val ∈ W j := by
    obtain ⟨-, hs, ht, hstep⟩ := hR j
    let u : Fin i.1 := ⟨_, hB j _ hs⟩
    let v : Fin i.1 := ⟨_, hB j _ ht⟩
    obtain ⟨q, hq⟩ := walk_of_steps (i := i) u v (W j) (hB j) hstep
    refine ⟨⟨u, v, q.toPath.val⟩, ⟨rfl, rfl, q.toPath.property⟩, fun x hx => ?_⟩
    have := hq x (q.support_toPath_subset_support hx)
    simp only [List.mem_cons, List.mem_append, u, v] at this
    grind
  choose paths hp using hP
  refine ⟨⟨⟨he, ha⟩, ?_, List.nodup_flatMap.mpr ⟨?_, ?_⟩⟩, paths, fun j => (hp j).1, ?_⟩
  · intro p hmem
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hmem
    exact ⟨hB j _ (hR j).2.1, hB j _ (hR j).2.2.1⟩
  · intro p hmem
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hmem
    simpa using (hR j).1
  · rw [List.pairwise_iff_get]
    intro j l hjl
    have hsub (k : Fin i.2.2.length) : [(i.2.2.get k).1, (i.2.2.get k).2] ⊆ W k := by
      simpa using And.intro (hR k).2.1 (hR k).2.2.1
    exact fun _ hx hy => hd j l hjl.ne (hsub j hx) (hsub l hy)
  · exact fun j l hne x hx hy => hd j l hne ((hp j).2 x hx) ((hp l).2 x hy)

private theorem support_bound {i : DisjointConnectingPathsInstance} {u v : Fin i.1}
    {q : (Graph i).Walk u v} (hq : q.IsPath) :
    (q.support.map Fin.val).length ≤ 2 * i.2.1.length + 1 := by
  let L := u.val :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd)
  have hs : ∀ x ∈ q.support, x.val ∈ L := by
    refine q.isChain_adj_support.induction (fun x => x.val ∈ L) _ ?_ ?_
    · rintro a b ⟨-, h | h⟩ _
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩))
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))
    · intro _; simp [L]
  have hsub : q.support.map Fin.val ⊆ L := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hs a ha
  simpa [L, two_mul] using ((hq.support_nodup.map Fin.val_injective).subperm hsub).length_le

private theorem check_complete {i : DisjointConnectingPathsInstance} (hw : WellFormed i)
    (hf : DisjointConnectingPathsFeasible i) :
    ∃ C : List (List ℕ), check i C = true ∧ C.length = i.2.2.length ∧
      ∀ W ∈ C, W.length ≤ 2 * i.2.1.length + 1 ∧ ∀ a ∈ W, a < i.1 := by
  obtain ⟨paths, hp, hd⟩ := hf
  let W (j : Fin i.2.2.length) := (paths j).2.2.support.map Fin.val
  have hB (L) (hL : L ∈ List.ofFn W) : L.length ≤ 2 * i.2.1.length + 1 ∧ ∀ a ∈ L, a < i.1 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hL
    refine ⟨support_bound (hp j).2.2, fun a ha => ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    exact x.isLt
  refine ⟨List.ofFn W, ?_, List.length_ofFn, hB⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.contains_iff_mem, and_assoc]
  refine ⟨hw.1.1, hw.1.2, List.nodup_flatten.mpr ⟨?_, ?_⟩, ?_, List.length_ofFn.symm, ?_⟩
  · intro L hL
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hL
    exact (hp j).2.2.support_nodup.map Fin.val_injective
  · exact List.pairwise_ofFn.mpr fun j l hjl => List.disjoint_map Fin.val_injective (hd j l hjl.ne)
  · intro a ha
    obtain ⟨L, hL, ha⟩ := List.mem_flatten.mp ha
    exact (hB L hL).2 a ha
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hk' : k < i.2.2.length := by simpa [List.length_zip] using hk
    let j : Fin i.2.2.length := ⟨k, hk'⟩
    rw [List.getElem_zip, List.getElem_ofFn]
    change route i.2.1 (i.2.2.get j) (W j) = true
    have hne := (List.nodup_flatMap.mp hw.2.2).1 _ (List.get_mem i.2.2 j)
    have hs : (i.2.2.get j).1 ≠ (i.2.2.get j).2 := by simpa using hne
    simp only [route, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hs, ⟨_, List.mem_map_of_mem (paths j).2.2.start_mem_support, (hp j).1⟩⟩,
      ⟨_, List.mem_map_of_mem (paths j).2.2.end_mem_support, (hp j).2.1⟩⟩, ?_⟩
    rw [← (hp j).1, ← (hp j).2.1]
    exact steps_support (paths j).2.2

/-! ### Distinctness of decoded frames

`countCheck` rules out identical frames. To rule out different frames with the same value, check
that the key is injective on the payloads present. Appending a high bit before decoding gives an
injective *raw* comparison, unlike the ordinary natural-number decoder.
-/

private def distinctBy {α : Type} [DecidableEq α] (key : Bits → α) (r : Bits) : Bool :=
  FrameCount.countCheck false r [true, true] &&
    allF (fun c p => allF (fun a b => !decide (key a = key b) ||
      decide (decodeNat (a ++ [true]) = decodeNat (b ++ [true]))) p c) r r

private theorem distinctBy_eq {α : Type} [BitstringEncoding α] [DecidableEq α]
    {key : Bits → α} (hk : ∀ p a, bitDecode p = some a → key p = a)
    {r : Bits} {L : List α} (hr : bitDecode r = some L) :
    distinctBy key r = decide L.Nodup := by
  obtain ⟨ps, rfl, hf⟩ := list_frames hr
  have hm : ps.map key = L := by
    clear hr
    induction hf with
    | nil => rfl
    | cons h _ ih => simp [ih, hk _ _ h]
  have hi : Function.Injective (fun p : Bits => decodeNat (p ++ [true])) := by
    intro p q hpq
    have := congrArg encodeNat hpq
    simp only [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.FramedCNF.normalizeNat, List.getLast?_concat] at this
    simpa using this
  rw [← hm, Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [distinctBy, FrameCount.countCheck, allF, undelimitBlocks_flatten_delimit,
    Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨hn, hinj⟩
    apply List.Nodup.map_on
    · intro a ha b hb hab
      exact hi ((hinj a ha b hb).resolve_left (not_not.mpr hab))
    · rw [List.nodup_iff_count_le_one]
      intro a
      by_cases ha : a ∈ ps
      · have := hn a ha; omega
      · simp [List.count_eq_zero_of_not_mem ha]
  · intro h
    refine ⟨fun a _ => ?_, fun a ha b hb => ?_⟩
    · have := List.nodup_iff_count_le_one.mp (List.Nodup.of_map _ h) a
      omega
    · by_cases he : key a = key b
      · rw [List.inj_on_of_nodup_map h ha hb he]; exact Or.inr rfl
      · exact Or.inl he

private theorem polyDistinctBy {α : Type} [DecidableEq α] {key : Bits → α}
    (hk : IsPolyTime fun s => decide (key (firstFrame s) = key (afterFrame s)))
    {r : Bits → Bits} (hr : IsPolyTime r) : IsPolyTime fun s => distinctBy key (r s) := by
  have ht := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true]
  have hc := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true]
  have hp : IsPolyTime fun s => !decide (key (firstFrame s) = key (afterFrame s)) ||
      decide (decodeNat (firstFrame s ++ [true]) = decodeNat (afterFrame s ++ [true])) :=
    combine Bool.or (polyNotB hk) (polyNatEq (polyAppend polyFirstFrame ht)
      (polyAppend polyAfterFrame ht))
  have h := polyAllF (P := fun a b => !decide (key a = key b) ||
    decide (decodeNat (a ++ [true]) = decodeNat (b ++ [true]))) hp polyAfterFrame polyFirstFrame
  exact combine Bool.and ((polyPair hr hc).comp (FrameCount.isPolyTime_countCheck false))
    (polyAllF (P := fun c p => allF (fun a b => !decide (key a = key b) ||
      decide (decodeNat (a ++ [true]) = decodeNat (b ++ [true]))) p c) h hr hr)

/-! ### Reading the certificate and the instance -/

private theorem decode_join {x y : Bits} {X Y : List ℕ} (hx : bitDecode x = some X)
    (hy : bitDecode y = some Y) : bitDecode (x ++ y) = some (X ++ Y) := by
  rw [decode_list_nat] at hx hy ⊢
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨qs, hqs, rfl⟩ := Option.map_eq_some_iff.mp hy
  rw [blocks_decode_sound hps, blocks_decode_sound hqs, ← List.flatten_append,
    ← List.map_append, undelimitBlocks_flatten_delimit]
  simp

private theorem decode_unframe {w : Bits} {C : List (List ℕ)} (hw : bitDecode w = some C) :
    bitDecode (unframeBits w) = some C.flatten := by
  obtain ⟨ps, rfl, hf⟩ := list_frames hw
  clear hw
  induction hf with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, unframeBits, blocks_nil]
    rfl
  | @cons p L ps C hp _ ih =>
    have he : p.flatMap (fun b => [b]) = p := by induction p <;> simp_all
    simp only [List.map_cons, List.flatten_cons, unframeBits, blocks_frame, List.nil_append,
      List.append_nil, he]
    exact decode_join hp ih

private def ends (a : Bits) : ℕ × ℕ := (decodeNat (firstFrame a), decodeNat (afterFrame a))

private theorem ends_eq (a : Bits) (p : ℕ × ℕ) (h : bitDecode a = some p) : ends a = p := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private def hasEdge (E a b : Bits) : Bool :=
  anyF (fun e q => decide (ends q = ends e)) (delimit a ++ b) E

private theorem hasEdge_eq {r : Bits} {E : Pairs} (h : bitDecode r = some E) (a b : Bits) :
    hasEdge r a b = E.contains (decodeNat a, decodeNat b) := by
  rw [hasEdge, ← List.any_beq', anyF_decode h]
  intro q e hq
  rw [ends_eq q e hq, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
  simp [ends]

private def edgeTest (c e : Bits) : Bool :=
  decide ((ends e).1 < decodeNat (firstFrame c)) &&
    decide ((ends e).2 < decodeNat (firstFrame c)) && !decide ((ends e).1 = (ends e).2) &&
    !hasEdge (afterFrame c) (afterFrame e) (firstFrame e)

private def move (r a b : Bits) : Bool :=
  decide (decodeNat a = decodeNat b) || hasEdge r a b || hasEdge r b a

private def inRow (a b : Bits) : Bool := decide (decodeNat b = decodeNat a)

private def rowTest (r p w : Bits) : Bool :=
  !decide ((ends p).1 = (ends p).2) && anyF inRow (firstFrame p) w && anyF inRow (afterFrame p) w &&
    all2 move r (delimit (firstFrame p) ++ w) (w ++ delimit (afterFrame p))

private theorem rowTest_eq {r p w : Bits} {E : Pairs} {e : ℕ × ℕ} {W : List ℕ}
    (hr : bitDecode r = some E) (hp : bitDecode p = some e) (hw : bitDecode w = some W) :
    rowTest r p w = route E e W := by
  obtain ⟨hs, ht⟩ := decode_pair_fields hp
  have h₁ : bitDecode (delimit (firstFrame p) ++ w) = some (e.1 :: W) := by
    rw [decode_list_delimit, hs, hw]; rfl
  have h₂ : bitDecode (α := List ℕ) (delimit (afterFrame p)) = some [e.2] := by
    simpa using (decode_list_delimit (α := ℕ) (afterFrame p) []).trans (by rw [ht]; rfl :
      _ = some [e.2])
  have hsteps := all2_decode (P := move) (c := r)
    (Q := fun a b => decide (a = b) || E.contains (a, b) || E.contains (b, a))
    h₁ (decode_join hw h₂) (fun a b x y ha hb => by
      rw [move, hasEdge_eq hr, hasEdge_eq hr, Option.some.inj ha, Option.some.inj hb])
  have hm (a : Bits) : anyF inRow a w = W.any fun x => decide (x = decodeNat a) := by
    rw [anyF_decode hw]
    intro b x hb
    rw [inRow, Option.some.inj hb]
  simp only [rowTest, ends_eq p e hp, hm, Option.some.inj hs, Option.some.inj ht, hsteps,
    List.length_cons, List.length_append, List.length_nil, decide_true, Bool.true_and, route, steps]

private def raw (x w : Bits) : Bool :=
  let n := firstFrame x
  let r := firstFrame (afterFrame x)
  let ps := afterFrame (afterFrame x)
  distinctBy ends r && allF edgeTest (delimit n ++ r) r && distinctBy decodeNat (unframeBits w) &&
    allF (fun a b => decide (decodeNat b < decodeNat a)) n (unframeBits w) && all2 rowTest r ps w

private theorem raw_eq {x w : Bits} {i : DisjointConnectingPathsInstance} {C : List (List ℕ)}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : raw x w = check i C := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨hr, hp⟩ := decode_pair_fields ht
  have hu := decode_unframe hw
  dsimp only [raw, check]
  rw [distinctBy_eq ends_eq hr,
    distinctBy_eq (key := decodeNat) (fun _ _ h => Option.some.inj h) hu,
    all2_decode hp hw (fun a b e W ha hb => rowTest_eq hr ha hb)]
  congr 2
  · congr 2
    rw [allF_decode hr]
    intro e a he
    rw [edgeTest, firstFrame_delimit, afterFrame_delimit, hasEdge_eq hr, Option.some.inj hn,
      ends_eq e a he]
    obtain ⟨ha, hb⟩ := decode_pair_fields he
    rw [Option.some.inj ha, Option.some.inj hb]
  · rw [allF_decode hu]
    intro a b ha
    rw [Option.some.inj ha, Option.some.inj hn]

/-! ### Polynomial time on arbitrary input bit strings -/

private theorem polyEndsEq {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide (ends (f s) = ends (g s)) := by
  have h := combine Bool.and (polyNatEq (hf.comp polyFirstFrame) (hg.comp polyFirstFrame))
    (polyNatEq (hf.comp polyAfterFrame) (hg.comp polyAfterFrame))
  convert h using 1
  funext s
  rw [Bool.eq_iff_iff]
  simp [ends]

private theorem polyHasEdge {r a b : Bits → Bits} (hr : IsPolyTime r) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => hasEdge (r s) (a s) (b s) :=
  polyAnyF (P := fun e q => decide (ends q = ends e)) (polyEndsEq polyAfterFrame polyFirstFrame)
    (polyPack ha hb) hr

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => raw (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have p := a.comp f
  have q := a.comp a
  have he : IsPolyTime fun s => edgeTest (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt p (f.comp f))
      (polyNatLt q (f.comp f))) (polyNotB (polyNatEq p q))) (polyNotB (polyHasEdge (f.comp a) q p))
  have hm : IsPolyTime fun s => move (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.or (polyNatEq p q) (polyHasEdge f p q)) (polyHasEdge f q p)
  have hi : IsPolyTime fun s => inRow (firstFrame s) (afterFrame s) := polyNatEq a f
  have hrow : IsPolyTime fun s => rowTest (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNotB (polyNatEq (p.comp f) (p.comp a))) (polyAnyF hi (p.comp f) q))
      (polyAnyF hi (p.comp a) q)) (polyAll2 hm f (polyPack (p.comp f) q)
        (polyAppend q ((p.comp a).comp polyDelimit)))
  have hr := hx.comp p
  have hu : IsPolyTime (unframeBits ∘ w) := hw.comp (polyBlocks _ _ _)
  have hE := polyDistinctBy (key := ends) (polyEndsEq f a) hr
  have hG := polyAllF he (polyPack (hx.comp f) hr) hr
  have hV := polyDistinctBy (key := decodeNat) (polyNatEq f a) hu
  have hB := polyAllF (P := fun m b => decide (decodeNat b < decodeNat m)) (polyNatLt a f)
    (hx.comp f) hu
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hE hG) hV) hB)
    (polyAll2 hrow hr (hx.comp q) hw)

private def verify (s : Bits × Bits) : Bool :=
  (bitDecode (α := DisjointConnectingPathsInstance) s.1).isSome &&
    (bitDecode (α := List (List ℕ)) s.2).isSome && raw s.1 s.2

private theorem polyVerify : IsPolyTime verify := by
  have hU : IsPolyTime unframeBits := polyBlocks _ _ _
  have hP : PolyDecodable Pairs :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod hP hP)
  have hc := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have x := polyFirstFrame.comp hU
  have w := polyAfterFrame.comp hU
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (combine Bool.and (hi _ x) (hc _ w)) (polyRaw x w))
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Size and membership -/

private theorem certificate_bound {x : Bits} {i : DisjointConnectingPathsInstance}
    (hx : bitDecode x = some i) {C : List (List ℕ)} (hl : C.length = i.2.2.length)
    (hb : ∀ W ∈ C, W.length ≤ 2 * i.2.1.length + 1 ∧ ∀ a ∈ W, a < i.1) :
    (bitEncode C).length ≤ 16 * (x.length + 1) ^ 3 := by
  have he := decoded_middle_list_length_le hx
  have hk : C.length ≤ x.length := by
    rw [hl]
    obtain ⟨_, r, rfl, _, hr⟩ := decoded_pair_parts hx
    exact (decoded_snd_list_length_le hr).trans (by simp)
  have hn : i.1.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, _⟩ := decoded_pair_parts hx
    rw [← show decodeNat p = i.1 from Option.some.inj hp]
    exact (size_decodeNat_le p).trans (by simp [length_delimit]; omega)
  have hW (W) (h : W ∈ C) : (bitEncode W).length ≤ (2 * x.length + 1) * (2 * (x.length + 1) + 1) :=
    (list_nat_encode_length_le W (x.length + 1) fun a ha =>
      (Nat.size_le_size ((hb W h).2 a ha).le).trans hn).trans
        (Nat.mul_le_mul_right _ ((hb W h).1.trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 he) 1)))
  refine (length_encode_list_le C _ hW).trans ((Nat.mul_le_mul_right _ hk).trans ?_)
  generalize x.length = n
  nlinarith [Nat.zero_le (n ^ 3)]

/-- **DISJOINT CONNECTING PATHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem disjointConnectingPaths_mem_NP :
    disjointConnectingPathsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DisjointConnectingPathsInstance) x with
  | none => simp [disjointConnectingPathsDec, hx, verify]
  | some i =>
    simp only [disjointConnectingPathsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨C, hc, hl, hb⟩ := check_complete hi hf
      refine ⟨bitEncode C, by simpa using certificate_bound hx hl hb, ?_⟩
      simp [verify, hx, raw_eq hx (bitDecode_bitEncode C), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (List ℕ)) w with
      | none => simp [verify, hw] at hv
      | some C =>
        exact check_sound (i := i) (C := C) (by simpa [verify, hx, hw, raw_eq hx hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths
