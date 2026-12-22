/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DigraphDMorphismDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Digraph D-morphism belongs to NP

The vertex counts are binary, so even a table with one entry per source vertex can be too
long. Instead, list the images of the endpoints of source arcs, in increasing order of vertex.
If the table covers fewer than all vertices, the certificate also supplies a sink of the target
as a common image for the omitted vertices. Such a sink must exist: an isolated vertex has no
outgoing arc with which to lift an arc from its image.

The verifier searches the table for the two images of each source arc, allowing either
orientation in the target. For each row it also checks that every target arc leaving the
listed image lifts to a source arc. The searches range over frames of the input and certificate,
not over the vertex counts.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DigraphDMorphism

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le)
open MinimumEquivalentDigraph (size_decodeNat_le)

private abbrev Table := List (ℕ × ℕ)

/-- `T` gives distinct keys and in-range values. The fallback `d` is needed only when
some source vertex has no row. The last two clauses check the two arc conditions. -/
private def Valid (i : DigraphDMorphismInstance) (d : ℕ) (T : Table) : Prop :=
  WellFormed i ∧
  (T.map Prod.fst).Pairwise (· < ·) ∧ (∀ p ∈ T, p.1 < i.1) ∧ (∀ p ∈ T, p.2 < i.2.2.1) ∧
  (T.length = i.1 ∨ (d < i.2.2.1 ∧ ∀ b ∈ i.2.2.2, d ≠ b.1)) ∧
  (∀ a ∈ i.2.1, ∃ b ∈ i.2.2.2,
    ((a.1, b.1) ∈ T ∧ (a.2, b.2) ∈ T) ∨ ((a.1, b.2) ∈ T ∧ (a.2, b.1) ∈ T)) ∧
  ∀ p ∈ T, ∀ b ∈ i.2.2.2, p.2 = b.1 → ∃ q ∈ T, (p.1, q.1) ∈ i.2.1 ∧ q.2 = b.2

private theorem Valid.sound {i : DigraphDMorphismInstance} {d : ℕ} {T : Table}
    (h : Valid i d T) : WellFormed i ∧ DigraphDMorphismFeasible i := by
  obtain ⟨hw, hsort, hk, hv, hd, hmap, hlift⟩ := h
  have total (u : Fin i.1) : ∃ y : Fin i.2.2.1,
      ((u.val, y.val) ∈ T ∨ (u.val ∉ T.map Prod.fst ∧ ∀ b ∈ i.2.2.2, y.val ≠ b.1)) := by
    by_cases hu : u.val ∈ T.map Prod.fst
    · obtain ⟨p, hp, he⟩ := List.mem_map.mp hu
      exact ⟨⟨p.2, hv p hp⟩, Or.inl (by rw [← he]; exact hp)⟩
    · rcases hd with hlen | ⟨hlt, hsink⟩
      · exact (hu (mem_of_pairwise hsort (by simpa using hk) (by simpa using hlen) u.isLt)).elim
      · exact ⟨⟨d, hlt⟩, Or.inr ⟨hu, hsink⟩⟩
  choose f hf using total
  have readRow (u : Fin i.1) {y : ℕ} (hy : (u.val, y) ∈ T) : (f u).val = y := by
    rcases hf u with hp | ⟨hmiss, -⟩
    · exact congrArg Prod.snd (List.inj_on_of_nodup_map (hsort.imp ne_of_lt) hp hy rfl)
    · exact (hmiss (List.mem_map.mpr ⟨_, hy, rfl⟩)).elim
  refine ⟨hw, f, fun u v huv => ?_, fun u y huy => ?_⟩
  · obtain ⟨b, hb, h | h⟩ := hmap (u.val, v.val) huv
    · left
      change ((f u).val, (f v).val) ∈ i.2.2.2
      rw [readRow u h.1, readRow v h.2]
      exact hb
    · right
      change ((f v).val, (f u).val) ∈ i.2.2.2
      rw [readRow v h.2, readRow u h.1]
      exact hb
  · rcases hf u with hp | ⟨-, hsink⟩
    · obtain ⟨q, hq, ha, he⟩ := hlift _ hp ((f u).val, y.val) huy rfl
      let v : Fin i.1 := ⟨q.1, hk q hq⟩
      exact ⟨v, Fin.ext ((readRow v hq).trans he), ha⟩
    · exact (hsink ((f u).val, y.val) huy rfl).elim

/-- Restrict the map to the endpoints of listed arcs. An omitted vertex, if there is one,
provides the fallback through its image. -/
private theorem exists_table {i : DigraphDMorphismInstance} (hw : WellFormed i)
    (hf : DigraphDMorphismFeasible i) :
    ∃ d T, Valid i d T ∧ d ≤ i.2.2.1 ∧ T.length ≤ 2 * i.2.1.length := by
  obtain ⟨f, hmap, hlift⟩ := hf
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  let keys := (List.range i.1).filter fun u => ends.contains u
  let g (u : ℕ) := if hu : u < i.1 then (f ⟨u, hu⟩).val else 0
  let T := keys.map fun u => (u, g u)
  have hkeys : T.map Prod.fst = keys := by simp [T, List.map_map, Function.comp_def]
  have hk (u : ℕ) : u ∈ keys ↔ u < i.1 ∧ u ∈ ends := by simp [keys]
  have hrow (u : Fin i.1) (hu : u.val ∈ ends) : (u.val, (f u).val) ∈ T :=
    List.mem_map.mpr ⟨u.val, (hk _).mpr ⟨u.isLt, hu⟩, by simp [g]⟩
  have hlen : T.length ≤ 2 * i.2.1.length := by
    have hsub : keys ⊆ ends := fun u hu => ((hk u).mp hu).2
    have h := ((List.nodup_range.filter _).subperm hsub).length_le
    simpa [T, keys, ends, two_mul] using h
  have hd : ∃ d ≤ i.2.2.1, T.length = i.1 ∨ (d < i.2.2.1 ∧ ∀ b ∈ i.2.2.2, d ≠ b.1) := by
    by_cases h : ∀ u : Fin i.1, u.val ∈ ends
    · have he : keys = List.range i.1 := List.filter_eq_self.mpr fun u hu =>
        List.contains_iff_mem.mpr (h ⟨u, List.mem_range.mp hu⟩)
      exact ⟨0, Nat.zero_le _, Or.inl (by simp [T, he])⟩
    · obtain ⟨u, hu⟩ := not_forall.mp h
      refine ⟨(f u).val, (f u).isLt.le, Or.inr ⟨(f u).isLt, fun b hb he => ?_⟩⟩
      have ha : (DigraphH i).Adj (f u) ⟨b.2, (hw.2 b hb).2.1⟩ := by
        change ((f u).val, b.2) ∈ i.2.2.2
        rw [he]
        exact hb
      obtain ⟨v, -, huv⟩ := hlift u _ ha
      exact hu (List.mem_append_left _ (List.mem_map.mpr ⟨(u.val, v.val), huv, rfl⟩))
  obtain ⟨d, hd, hs⟩ := hd
  refine ⟨d, T, ⟨hw, ?_, ?_, ?_, hs, ?_, ?_⟩, hd, hlen⟩
  · rw [hkeys]
    exact List.pairwise_lt_range.filter _
  · intro p hp
    exact ((hk p.1).mp (hkeys ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)).1
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    simp only [g, dite_eq_left ((hk u).mp hu).1]
    exact (f _).isLt
  · intro a ha
    let u : Fin i.1 := ⟨a.1, (hw.1 a ha).1⟩
    let v : Fin i.1 := ⟨a.2, (hw.1 a ha).2.1⟩
    have hu := hrow u (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
    have hv := hrow v (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
    rcases hmap u v ha with hb | hb
    · exact ⟨((f u).val, (f v).val), hb, Or.inl ⟨hu, hv⟩⟩
    · exact ⟨((f v).val, (f u).val), hb, Or.inr ⟨hu, hv⟩⟩
  · intro p hp b hb he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    let u : Fin i.1 := ⟨a, ((hk a).mp ha).1⟩
    have hu : (f u).val = b.1 := by simpa [g, u, ((hk a).mp ha).1] using he
    have hy : (DigraphH i).Adj (f u) ⟨b.2, (hw.2 b hb).2.1⟩ := by
      change ((f u).val, b.2) ∈ i.2.2.2
      rw [hu]
      exact hb
    obtain ⟨v, hv, huv⟩ := hlift u _ hy
    exact ⟨(v.val, (f v).val), hrow v (List.mem_append_right _
      (List.mem_map.mpr ⟨(u.val, v.val), huv, rfl⟩)), huv, congrArg Fin.val hv⟩

/-! ### Verification on raw frames -/

private abbrev Bits := List Bool

/-- Read the two coordinates of a raw pair, without assuming canonical numeral codes. -/
private def row (r : Bits) : ℕ × ℕ := (decodeNat (firstFrame r), decodeNat (afterFrame r))

private theorem row_eq {r : Bits} {p : ℕ × ℕ} (h : bitDecode r = some p) : row r = p := by
  obtain ⟨hl, hr⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hl) (Option.some.inj hr)

private theorem allRows {x c : Bits} {L : Table} {P : Bits → Bits → Bool} {Q : ℕ × ℕ → Prop}
    (h : bitDecode x = some L) (hp : ∀ r, P c r = true ↔ Q (row r)) :
    allF P c x = true ↔ ∀ p ∈ L, Q p := by
  classical
  rw [allF_decode (Q := fun p => decide (Q p)) h, List.all_eq_true]
  · simp only [decide_eq_true_eq]
  · intro r p hr
    rw [Bool.eq_iff_iff, hp, row_eq hr, decide_eq_true_eq]

private theorem anyRow {x c : Bits} {L : Table} {P : Bits → Bits → Bool} {Q : ℕ × ℕ → Prop}
    (h : bitDecode x = some L) (hp : ∀ r, P c r = true ↔ Q (row r)) :
    anyF P c x = true ↔ ∃ p ∈ L, Q p := by
  classical
  rw [anyF_decode (Q := fun p => decide (Q p)) h, List.any_eq_true]
  · simp only [decide_eq_true_eq]
  · intro r p hr
    rw [Bool.eq_iff_iff, hp, row_eq hr, decide_eq_true_eq]

/-- Test for a row with the given key and value, comparing both coordinates numerically. -/
private def listed (L u v : Bits) : Bool :=
  anyF (fun c r => decide ((row c).1 = (row r).1) && decide ((row c).2 = (row r).2))
    (delimit u ++ v) L

private theorem listed_iff {x : Bits} {L : Table} (h : bitDecode x = some L) (u v : Bits) :
    listed x u v = true ↔ (decodeNat u, decodeNat v) ∈ L := by
  have he := anyRow (c := delimit u ++ v)
    (P := fun c r => decide ((row c).1 = (row r).1) && decide ((row c).2 = (row r).2))
    (Q := fun p => (decodeNat u, decodeNat v) = p) h (fun r => by simp [row])
  simpa [listed] using he

/-- For a source arc `a`, search the target arcs for its image in either direction.
The context holds the map and the target arcs. -/
private def mapped (c a : Bits) : Bool :=
  anyF (fun k b =>
    let T := firstFrame k
    let u := firstFrame (afterFrame k)
    let v := afterFrame (afterFrame k)
    (listed T u (firstFrame b) && listed T v (afterFrame b)) ||
      (listed T u (afterFrame b) && listed T v (firstFrame b)))
    (delimit (firstFrame c) ++ a) (afterFrame c)

/-- For a row `p`, lift each arc leaving its image. The context holds the source arcs,
the table and the target arcs. The innermost search is for the row of an out-neighbour. -/
private def lifted (c p : Bits) : Bool :=
  allF (fun k b =>
    let G := firstFrame k
    let T := firstFrame (afterFrame k)
    let r := afterFrame (afterFrame k)
    !decide ((row r).2 = (row b).1) ||
      anyF (fun j q => listed (firstFrame j) (firstFrame (afterFrame j)) (firstFrame q) &&
        decide ((row q).2 = (row (afterFrame j)).2))
        (delimit G ++ (delimit (firstFrame r) ++ afterFrame b)) T)
    (delimit (firstFrame c) ++ (delimit (firstFrame (afterFrame c)) ++ p))
    (afterFrame (afterFrame c))

private theorem mapped_iff {t y : Bits} {T H : Table} (ht : bitDecode t = some T)
    (hy : bitDecode y = some H) (a : Bits) :
    mapped (delimit t ++ y) a = true ↔ ∃ b ∈ H,
      (((row a).1, b.1) ∈ T ∧ ((row a).2, b.2) ∈ T) ∨
      (((row a).1, b.2) ∈ T ∧ ((row a).2, b.1) ∈ T) := by
  simp only [mapped, firstFrame_delimit, afterFrame_delimit]
  refine anyRow hy fun b => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, Bool.and_eq_true,
    listed_iff ht, row]

private theorem lifted_iff {x t y : Bits} {G T H : Table} (hx : bitDecode x = some G)
    (ht : bitDecode t = some T) (hy : bitDecode y = some H) (p : Bits) :
    lifted (delimit x ++ (delimit t ++ y)) p = true ↔
      ∀ b ∈ H, (row p).2 = b.1 → ∃ q ∈ T, ((row p).1, q.1) ∈ G ∧ q.2 = b.2 := by
  simp only [lifted, firstFrame_delimit, afterFrame_delimit]
  refine allRows hy fun b => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, ← imp_iff_not_or]
  refine imp_congr_right fun _ => anyRow ht fun q => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, listed_iff hx,
    decide_eq_true_eq, row]

/-- Compare consecutive keys, with a final sentinel whose key is the vertex count. -/
private def ordered (N t : Bits) : Bool :=
  frameCountEq [] t || all2 (fun _ p q => decide ((row p).1 < (row q).1)) [] t
    (afterFrame t ++ delimit (delimit N ++ []))

private theorem ordered_iff (N : Bits) {t : Bits} {T : Table} (ht : bitDecode t = some T) :
    ordered N t = true ↔ (T.map Prod.fst).Pairwise (· < ·) ∧ ∀ p ∈ T, p.1 < decodeNat N := by
  have hs : bitDecode (α := ℕ × ℕ) (delimit N ++ []) = some (decodeNat N, 0) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  have hshift : bitDecode (afterFrame t ++ delimit (delimit N ++ [])) =
      some (T.tail ++ [(decodeNat N, 0)]) := by
    obtain ⟨ps, rfl, hps⟩ := MinimumEquivalentDigraph.list_frames ht
    have he : afterFrame (ps.map delimit).flatten ++ delimit (delimit N ++ []) =
        ((ps.tail ++ [delimit N ++ []]).map delimit).flatten := by cases ps <;> simp
    rw [he]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    apply List.mapM_eq_some_iff_forall₂.mpr
    cases hps with
    | nil => exact List.Forall₂.cons hs .nil
    | cons _ hrest => exact List.rel_append hrest (List.Forall₂.cons hs .nil)
  have he : ordered N t = (decide (T.length = 0) || ascending Prod.fst T (decodeNat N, 0)) := by
    rw [ordered, frameCountEq_decode ht, all2_decode (Q := fun p q => decide (p.1 < q.1))
      ht hshift (fun p q a b hp hq => by rw [row_eq hp, row_eq hq])]
    rfl
  rw [he, Bool.or_eq_true, decide_eq_true_eq, List.length_eq_zero_iff, ascending_iff]
  by_cases h : T = [] <;> simp [h]

/-- Reject loops and endpoints outside the given vertex set. -/
private def arcsIn (N x : Bits) : Bool :=
  allF (fun n a => decide ((row a).1 < decodeNat n) &&
    (decide ((row a).2 < decodeNat n) && !decide ((row a).1 = (row a).2))) N x

/-- Run the checks on the six raw fields of an instance and a certificate. -/
private def checkFields (N G M H d T : Bits) : Bool :=
  (arcsIn N G && arcsIn M H) && (ordered N T &&
    (allF (fun m p => decide ((row p).2 < decodeNat m)) M T &&
    ((frameCountEq N T || (decide (decodeNat d < decodeNat M) &&
      allF (fun z b => !decide (decodeNat z = (row b).1)) d H)) &&
    (allF mapped (delimit T ++ H) G && allF lifted (delimit G ++ (delimit T ++ H)) T))))

private theorem arcsIn_iff (N : Bits) {x : Bits} {G : Table} (hx : bitDecode x = some G) :
    arcsIn N x = true ↔ ∀ a ∈ G, a.1 < decodeNat N ∧ a.2 < decodeNat N ∧ a.1 ≠ a.2 := by
  exact allRows hx fun _ => by simp

/-- Read the instance and certificate as framed pairs. Check decodability before interpreting
any of their fields. -/
private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let y := afterFrame (afterFrame x)
  (bitDecode (α := DigraphDMorphismInstance) x).isSome &&
    (bitDecode (α := ℕ × Table) w).isSome &&
    checkFields (firstFrame x) (firstFrame (afterFrame x)) (firstFrame y) (afterFrame y)
      (firstFrame w) (afterFrame w)

private theorem verify_iff {x w : Bits} {i : DigraphDMorphismInstance} {d : ℕ} {T : Table}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (d, T)) :
    verify (x, w) = true ↔ Valid i d T := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hg, hs⟩ := decode_pair_fields hr
  obtain ⟨hm, hh⟩ := decode_pair_fields hs
  obtain ⟨hd, ht⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkFields, Bool.and_eq_true,
    Bool.or_eq_true, arcsIn_iff _ hg, arcsIn_iff _ hh, ordered_iff _ ht, frameCountEq_decode ht,
    decide_eq_true_eq, Option.some.inj hn, Option.some.inj hm, Option.some.inj hd,
    Valid, WellFormed, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · exact allRows ht fun _ => by simp only [decide_eq_true_eq, Option.some.inj hm]
  · refine or_congr_right (and_congr_right fun _ => allRows hh fun _ => ?_)
    simp [Option.some.inj hd]
  · exact allRows hg (mapped_iff ht hh)
  · exact allRows ht (lifted_iff hg ht hh)

/-! ### Polynomial time on every bit string -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)

private theorem polyListed {L u v : Bits → Bits} (hL : IsPolyTime L) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => listed (L s) (u s) (v s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  unfold listed
  refine polyAnyF ?_ (polyPack hu hv) hL
  exact combine Bool.and (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A))

private theorem polyMapped : IsPolyTime fun s => mapped (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  unfold mapped
  refine polyAnyF ?_ (polyPack (F.comp F) A) (F.comp A)
  have t := F.comp F
  have u := (F.comp A).comp F
  have v := (F.comp A).comp A
  exact combine Bool.or
    (combine Bool.and (polyListed t u (A.comp F)) (polyListed t v (A.comp A)))
    (combine Bool.and (polyListed t u (A.comp A)) (polyListed t v (A.comp F)))

private theorem polyLifted : IsPolyTime fun s => lifted (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  unfold lifted
  refine polyAllF ?_ (polyPack (F.comp F) (polyPack ((F.comp A).comp F) A)) ((F.comp A).comp A)
  have r := (F.comp A).comp A
  refine combine Bool.or (polyNotB (polyNatEq (r.comp A) (A.comp F))) ?_
  refine polyAnyF ?_ (polyPack (F.comp F) (polyPack (r.comp F) (A.comp A))) ((F.comp A).comp F)
  exact combine Bool.and (polyListed (F.comp F) ((F.comp A).comp F) (A.comp F))
    (polyNatEq (A.comp A) ((F.comp A).comp A))

private theorem polyOrdered {N T : Bits → Bits} (hn : IsPolyTime N) (ht : IsPolyTime T) :
    IsPolyTime fun s => ordered (N s) (T s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  unfold ordered
  refine combine Bool.or (polyFrameCountEq (polyConst []) ht) ?_
  refine polyAll2 ?_ (polyConst []) ht
    (polyAppend (ht.comp A) ((polyPack hn (polyConst [])).comp polyDelimit))
  exact polyNatLt ((A.comp F).comp F) ((A.comp A).comp F)

private theorem polyArcsIn {N G : Bits → Bits} (hn : IsPolyTime N) (hg : IsPolyTime G) :
    IsPolyTime fun s => arcsIn (N s) (G s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  unfold arcsIn
  refine polyAllF ?_ hn hg
  exact combine Bool.and (polyNatLt (A.comp F) F)
    (combine Bool.and (polyNatLt (A.comp A) F) (polyNotB (polyNatEq (A.comp F) (A.comp A))))

private theorem polyFields {N G M H d T : Bits → Bits} (hn : IsPolyTime N) (hg : IsPolyTime G)
    (hm : IsPolyTime M) (hh : IsPolyTime H) (hd : IsPolyTime d) (ht : IsPolyTime T) :
    IsPolyTime fun s => checkFields (N s) (G s) (M s) (H s) (d s) (T s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  unfold checkFields
  refine combine Bool.and (combine Bool.and (polyArcsIn hn hg) (polyArcsIn hm hh))
    (combine Bool.and (polyOrdered hn ht) (combine Bool.and (polyAllF ?_ hm ht)
      (combine Bool.and (combine Bool.or (polyFrameCountEq hn ht)
        (combine Bool.and (polyNatLt hd hm) (polyAllF ?_ hd hh)))
        (combine Bool.and (polyAllF polyMapped (polyPack ht hh) hg)
          (polyAllF polyLifted (polyPack hg (polyPack ht hh)) ht)))))
  · exact polyNatLt (A.comp A) F
  · exact polyNotB (polyNatEq F (A.comp F))

private theorem polyVerify : IsPolyTime verify := by
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have w := polyAfterFrame.comp unpack
  have r := x.comp polyAfterFrame
  have y := r.comp polyAfterFrame
  have table : PolyDecodable Table :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have pair := polyDecodable_prod polyDecodable_nat table
  have inst : PolyDecodable DigraphDMorphismInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod table pair)
  have checks := polyFields (x.comp polyFirstFrame) (r.comp polyFirstFrame)
    (y.comp polyFirstFrame) (y.comp polyAfterFrame) (w.comp polyFirstFrame) (w.comp polyAfterFrame)
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (pair _ w)) checks) ?_
  rintro ⟨a, b⟩
  have he : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### The encoded table is short -/

private theorem certificate_bound {x : Bits} {i : DigraphDMorphismInstance} {d : ℕ} {T : Table}
    (hx : bitDecode x = some i) (h : Valid i d T) (hd : d ≤ i.2.2.1)
    (hlen : T.length ≤ 2 * i.2.1.length) :
    (bitEncode (d, T)).length ≤ 16 * (x.length + 1) ^ 2 := by
  obtain ⟨n, G, m, H⟩ := i
  obtain ⟨-, -, hk, hv, -⟩ := h
  dsimp only at hd hlen hk hv
  obtain ⟨N, r, rfl, hn, hr⟩ := decoded_pair_parts hx
  obtain ⟨E, s, rfl, he, hs⟩ := decoded_pair_parts hr
  obtain ⟨M, F, rfl, hm, -⟩ := decoded_pair_parts hs
  have hN : n.size ≤ N.length + 1 := (Option.some.inj hn : decodeNat N = n) ▸ size_decodeNat_le N
  have hM : m.size ≤ M.length + 1 := (Option.some.inj hm : decodeNat M = m) ▸ size_decodeNat_le M
  have hG := decoded_list_length_le he
  have hT : (bitEncode T).length ≤ T.length * (2 * (2 * n.size + m.size + 1) + 1) := by
    refine length_encode_list_le T fun p hp => ?_
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size (hk p hp).le
    have := Nat.size_le_size (hv p hp).le
    omega
  have hpair : bitEncode (d, T) = delimit (bitEncode d) ++ bitEncode T := rfl
  simp only [hpair, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  set X := 2 * N.length + 1 + (2 * E.length + 1 + (2 * M.length + 1 + F.length))
  have hsize : d.size ≤ X := (Nat.size_le_size hd).trans (by omega)
  have hprod : (bitEncode T).length ≤ 2 * X * (6 * X + 3) :=
    hT.trans (Nat.mul_le_mul (by omega) (by omega))
  nlinarith

/-- **DIGRAPH D-MORPHISM belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem digraphDMorphism_mem_NP :
    digraphDMorphismDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DigraphDMorphismInstance) x with
  | none => simp [digraphDMorphismDec, hx, verify]
  | some i =>
    simp only [digraphDMorphismDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨d, T, h, hd, hl⟩ := exists_table hw hf
      exact ⟨bitEncode (d, T), by simpa using certificate_bound hx h hd hl,
        (verify_iff hx (bitDecode_bitEncode (d, T))).mpr h⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := ℕ × Table) w with
      | none => simp [verify, hw] at h
      | some c => exact ((verify_iff hx hw).mp h).sound

end MetaMathlibExt.Complexity.NPComplete.DigraphDMorphism
