/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShisenShoDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# Generalized Shisen-Sho belongs to NP

The certificate gives the ordered pairs of cells and a list of indices. Closure under successor
up to the dimensions of the board and the number of moves makes the index list sufficient for
all the bounded quantifiers. Bends of connecting paths can be guessed by deterministic loops:
clipping to the rectangle with a one-cell margin preserves every legal path. Thus neither
integer arithmetic on unbounded coordinates nor multiplication of the dimensions is needed.

The verifier uses `FrameLoop` on the raw encodings. The shared `Reads` and `Checks` predicates
keep track of what those loops compute on successfully decoded inputs, including noncanonical
representations. Only the multiplicity check needs to normalise all the labels first.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShisenSho

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyBlocks unframeBits)
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open DecodedInputTests
open Decoded (Readable)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Point := ℤ × ℤ
private abbrev Cell := ℕ × ℕ
private abbrev Moves := List (Cell × Cell)
private abbrev Certificate := List ℕ × Moves

/-! ### Checking label multiplicities -/

-- Strip only the outer framing, then complete missing high bits within each label frame.
private def labelsRaw : Bits → Bits :=
  FrameMap.frameMap KAnonymity.natStep KAnonymity.natFinish none ∘ unframeBits

private theorem labelsRaw_eq {x : Bits} {i : ShisenShoInstance} (hx : bitDecode x = some i) :
    labelsRaw x = bitEncode i.flatten := by
  obtain ⟨pss, rfl, rfl⟩ := (KAnonymity.decode_rows_iff _ _).mp hx
  have he : unframeBits (KAnonymity.enc2 pss) = (pss.flatten.map delimit).flatten := by
    rw [KAnonymity.enc2_eq, KAnonymity.unframeBits_frames]
    simp only [List.map_flatten, List.flatten_flatten, List.map_map, Function.comp_def]
  rw [labelsRaw, Function.comp_apply, he, FrameMap.frameMap_frames, ← List.map_flatten,
    encode_decoded_nat_blocks]
  simp only [KAnonymity.scan_nat]

private theorem four_copies (l : List ℕ) :
    (FrameCount.countCheck true (bitEncode l) [true, true, true, true] &&
      FrameCount.countCheck false (bitEncode l) [true, true, true, true, true]) = true ↔
      ∀ n ∈ l, l.count n = 4 := by
  have hinj : Function.Injective (bitEncode (α := ℕ)) := Computability.Encoding.encode_injective _
  have h : bitEncode l = ((l.map bitEncode).map delimit).flatten := rfl
  simp only [h, FrameCount.countCheck, undelimitBlocks_flatten_delimit, Bool.and_eq_true,
    List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    List.count_map_of_injective _ _ hinj, beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not,
    List.length_cons, List.length_nil]
  constructor
  · intro h n hn
    have := h.1 n hn
    have := h.2 n hn
    omega
  · intro h
    constructor <;> intro n hn <;> specialize h n hn <;> omega

private theorem testsWellFormed : Checks WellFormed := by
  have h : Reads (fun i : ShisenShoInstance => i) := Reads.self
  have h0 : Reads (fun _ : ShisenShoInstance => 0) := Reads.const _
  have first : Reads (fun i : ShisenShoInstance => i.getD 0 []) := Readable.get h h0 []
  have rect := Checks.all (p := fun i row => row.length = (i.getD 0 []).length) h
    (Checks.lengthEq Reads.self.snd (Readable.len first.lift))
  have four : Checks (fun i : ShisenShoInstance => ∀ n ∈ i.flatten, i.flatten.count n = 4) := by
    have hp : IsPolyTime labelsRaw := (polyBlocks _ _ _).comp (FrameMap.polyFrameMap _ _ _)
    have hc (d : Bool) (u : Bits) :=
      (StreamScan.polyPair hp (polyConst u)).comp (FrameCount.isPolyTime_countCheck d)
    refine ⟨_, combine Bool.and (hc true [true, true, true, true])
      (hc false [true, true, true, true, true]), ?_⟩
    intro s i hs
    simp only [Function.comp_apply, labelsRaw_eq hs, four_copies]
  simpa only [List.length_eq_zero_iff] using!
    (Checks.lengthEq h h0).not.and ((Checks.lengthEq first h0).not.and (rect.and four))

/-! ### Finite search for the bends -/

private def loc (c : Cell) : Point := (c.1, c.2)
private def move (m : Cell × Cell) : Point × Point := (loc m.1, loc m.2)
private def ends (m : Point × Point) := [m.1, m.2]
private def inside (i : ShisenShoInstance) (c : Cell) :=
  c.1 < i.length ∧ c.2 < (i.getD 0 []).length

private theorem mem_cells {i : ShisenShoInstance} {p : Point} :
    p ∈ cells i ↔ ∃ r c : ℕ, r < i.length ∧ c < (i.getD 0 []).length ∧ loc (r, c) = p := by
  simp [cells, List.mem_flatMap, loc]

private theorem loc_mem {i : ShisenShoInstance} {c : Cell} : loc c ∈ cells i ↔ inside i c := by
  rw [mem_cells]
  simp [loc, inside]

private theorem nodup_cells (i : ShisenShoInstance) : (cells i).Nodup := by
  have cast (l : List ℕ) : (l.flatMap fun a : ℕ => [(a : ℤ)]) = l.map (fun a : ℕ => (a : ℤ)) := by
    induction l <;> simp_all
  simp only [cells, List.bind_eq_flatMap, List.pure_def, cast, List.flatMap_map, List.map_map,
    Function.comp_def]
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => List.nodup_range.map (by intro a b h; simpa using h), ?_⟩
  apply List.nodup_range.imp
  intro r s hrs p hp hq
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨v, _, he⟩ := List.mem_map.mp hq
  exact hrs (by simpa using (congrArg Prod.fst he).symm)

private def Covers (I : List ℕ) (n : ℕ) : Prop := ∀ k ≤ n, k ∈ I

private def Closed (I : List ℕ) (n : ℕ) : Prop := ∀ k ∈ I, k < n ∨ k = n → k + 1 ∈ I

private theorem covers {I : List ℕ} {n : ℕ} (h : 0 ∈ I) (hc : Closed I n) : Covers I (n + 1) := by
  intro k hk
  induction k with
  | zero => exact h
  | succ k ih => exact hc k (ih (by omega)) (by omega)

private def AllCells (I : List ℕ) (i : ShisenShoInstance) (P : Point → Prop) :=
  ∀ r ∈ I, ∀ c ∈ I, inside i (r, c) → P (loc (r, c))

private def Bend (I : List ℕ) (P : Point → Prop) :=
  ∃ r ∈ I, ∃ c ∈ I, P ((r : ℤ) - 1, (c : ℤ) - 1)

private def aligned (a b : Point) := a.1 = b.1 ∨ a.2 = b.2

private def Route (I : List ℕ) (i : ShisenShoInstance) (gone : Point → Prop) (a b : Point) :=
  Bend I fun p => Bend I fun s =>
    aligned a p ∧ aligned p s ∧ aligned s b ∧
      AllCells I i fun q => (OnSegment a p q ∨ OnSegment p s q ∨ OnSegment s b q) →
        q ≠ a → q ≠ b → gone q

private def clip (i : ShisenShoInstance) (p : Point) : Point :=
  (max (-1) (min (i.length : ℤ) p.1), max (-1) (min ((i.getD 0 []).length : ℤ) p.2))

private theorem clip_fixed {i : ShisenShoInstance} {p : Point} (hp : p ∈ cells i) :
    clip i p = p := by
  obtain ⟨r, c, hr, hc, rfl⟩ := mem_cells.mp hp
  simp only [clip, loc, Prod.mk.injEq]
  omega

private theorem clip_aligned (i : ShisenShoInstance) {a b : Point} (h : aligned a b) :
    aligned (clip i a) (clip i b) := by
  rcases h with h | h
  · exact Or.inl (by simp [clip, h])
  · exact Or.inr (by simp [clip, h])

-- An interior coordinate has exactly one preimage under clipping. The preimage of any
-- interval containing it therefore still contains it if both endpoints are unclipped.
private theorem clip_segment {i : ShisenShoInstance} {a b q : Point} (hq : q ∈ cells i)
    (h : OnSegment (clip i a) (clip i b) q) : OnSegment a b q := by
  obtain ⟨r, c, hr, hc, rfl⟩ := mem_cells.mp hq
  simp only [OnSegment, clip, loc] at h ⊢
  rcases h with h | h
  · left; omega
  · right; omega

section
variable {I : List ℕ} {i : ShisenShoInstance} (hr : Covers I (i.length + 1))
  (hc : Covers I ((i.getD 0 []).length + 1))
include hr hc

private theorem allCells_iff {P : Point → Prop} : AllCells I i P ↔ ∀ q ∈ cells i, P q := by
  constructor
  · intro h q hq
    obtain ⟨r, c, h1, h2, rfl⟩ := mem_cells.mp hq
    exact h r (hr _ (by omega)) c (hc _ (by omega)) ⟨h1, h2⟩
  · exact fun h _ _ _ _ hrc => h _ (loc_mem.mpr hrc)

private theorem bend_clip {P : Point → Prop} (p : Point) (h : P (clip i p)) : Bend I P := by
  have h1 : -1 ≤ (clip i p).1 ∧ (clip i p).1 ≤ i.length := by unfold clip; dsimp; omega
  have h2 : -1 ≤ (clip i p).2 ∧ (clip i p).2 ≤ (i.getD 0 []).length := by
    unfold clip; dsimp; omega
  refine ⟨((clip i p).1 + 1).toNat, hr _ (by omega), ((clip i p).2 + 1).toNat,
    hc _ (by omega), ?_⟩
  convert h using 1
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

private theorem route_iff {gone : Point → Prop} {a b : Point} (ha : a ∈ cells i)
    (hb : b ∈ cells i) : Route I i gone a b ↔
      Connectable (fun q => q ∈ cells i ∧ ¬ gone q) a b := by
  constructor
  · rintro ⟨r, _, c, _, u, _, v, _, h1, h2, h3, h⟩
    refine ⟨_, _, h1, h2, h3, fun q hq hqa hqb ho => ho.2 ?_⟩
    exact (allCells_iff hr hc).mp h q ho.1 hq hqa hqb
  · rintro ⟨p, s, h1, h2, h3, h⟩
    apply bend_clip hr hc p
    apply bend_clip hr hc s
    refine ⟨by simpa only [clip_fixed ha] using clip_aligned i h1,
      clip_aligned i h2, by simpa only [clip_fixed hb] using clip_aligned i h3,
      (allCells_iff hr hc).mpr ?_⟩
    intro q hq hseg hqa hqb
    by_contra hn
    refine h q ?_ hqa hqb ⟨hq, hn⟩
    rcases hseg with hseg | hseg | hseg
    · exact Or.inl (clip_segment hq (by rwa [clip_fixed ha]))
    · exact Or.inr (Or.inl (clip_segment hq hseg))
    · exact Or.inr (Or.inr (clip_segment hq (by rwa [clip_fixed hb])))

end

/-! ### The removal order -/

private def removed (I : List ℕ) (M : Moves) (t : ℕ) (q : Point) :=
  ∃ u ∈ I, u < t ∧ q ∈ ends (move (M.getD u default))

private def legal (I : List ℕ) (i : ShisenShoInstance) (M : Moves) (t : ℕ) (m : Cell × Cell) :=
  inside i m.1 ∧ inside i m.2 ∧ loc m.1 ≠ loc m.2 ∧
    ¬ removed I M t (loc m.1) ∧ ¬ removed I M t (loc m.2) ∧
    label i (loc m.1) = label i (loc m.2) ∧ Route I i (removed I M t) (loc m.1) (loc m.2)

private def passes (I : List ℕ) (i : ShisenShoInstance) (M : Moves) :=
  AllCells I i (fun q => ∃ m ∈ M, q ∈ ends (move m)) ∧
    ∀ t ∈ I, t < M.length → legal I i M t (M.getD t default)

private def solution (i : ShisenShoInstance) (ps : List (Point × Point)) :=
  (ps.flatMap ends).Perm (cells i) ∧ ∀ t (ht : t < ps.length),
    label i ps[t].1 = label i ps[t].2 ∧
    Connectable (fun q => q ∈ cells i ∧ q ∉ (ps.take t).flatMap ends) ps[t].1 ps[t].2

private theorem removed_iff {I : List ℕ} {M : Moves} (hts : Covers I (M.length + 1))
    {t : ℕ} (ht : t < M.length) (q : Point) :
    removed I M t q ↔ q ∈ ((M.map move).take t).flatMap ends := by
  rw [← List.map_take, List.flatMap_map, List.mem_flatMap]
  constructor
  · rintro ⟨u, _, hu, h⟩
    have h' : u < (M.take t).length := by simp; omega
    rw [List.getD_eq_getElem _ _ (hu.trans ht)] at h
    exact ⟨_, List.getElem_mem h', by rwa [List.getElem_take]⟩
  · rintro ⟨m, hm, h⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hm
    have := List.length_take (i := t) (l := M)
    refine ⟨u, hts _ (by omega), by omega, ?_⟩
    rw [List.getElem_take] at h
    rwa [List.getD_eq_getElem _ _ (by omega)]

private theorem perm_iff {i : ShisenShoInstance} {ps : List (Point × Point)} :
    (ps.flatMap ends).Perm (cells i) ↔
      (∀ q ∈ cells i, q ∈ ps.flatMap ends) ∧ ∀ t (ht : t < ps.length),
        ps[t].1 ∈ cells i ∧ ps[t].2 ∈ cells i ∧ ps[t].1 ≠ ps[t].2 ∧
        ps[t].1 ∉ (ps.take t).flatMap ends ∧ ps[t].2 ∉ (ps.take t).flatMap ends := by
  constructor
  · intro hp
    have hn := List.nodup_flatMap.mp (hp.nodup_iff.mpr (nodup_cells i))
    refine ⟨fun _ => hp.mem_iff.mpr, fun t ht => ?_⟩
    have hm {q} (hq : q ∈ ends ps[t]) := hp.mem_iff.mp
      (List.mem_flatMap.mpr ⟨_, List.getElem_mem ht, hq⟩)
    have fresh {q} (hq : q ∈ ends ps[t]) : q ∉ (ps.take t).flatMap ends := by
      intro h
      obtain ⟨m, hmem, hq'⟩ := List.mem_flatMap.mp h
      obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hmem
      rw [List.getElem_take] at hq'
      rw [List.length_take] at hu
      exact List.pairwise_iff_getElem.mp hn.2 u t (by omega) ht (by omega) hq' hq
    exact ⟨hm (by simp [ends]), hm (by simp [ends]), by
      simpa [ends] using hn.1 _ (List.getElem_mem ht), fresh (by simp [ends]),
      fresh (by simp [ends])⟩
  · rintro ⟨hall, h⟩
    have hn : (ps.flatMap ends).Nodup := by
      rw [List.nodup_flatMap, List.pairwise_iff_getElem]
      constructor
      · intro m hm
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hm
        simpa [ends] using (h t ht).2.2.1
      · intro u t hu ht hut q hq hq'
        have hu' : u < (ps.take t).length := by simp [hu, hut]
        have hmem : q ∈ (ps.take t).flatMap ends :=
          List.mem_flatMap.mpr ⟨_, List.getElem_mem hu', by rwa [List.getElem_take]⟩
        simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · exact (h t ht).2.2.2.1 hmem
        · exact (h t ht).2.2.2.2 hmem
    apply (List.perm_ext_iff_of_nodup hn (nodup_cells i)).mpr
    intro q
    refine ⟨fun hq => ?_, hall q⟩
    obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hm
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl
    · exact (h t ht).1
    · exact (h t ht).2.1

private theorem passes_iff {I : List ℕ} {i : ShisenShoInstance} {M : Moves}
    (hr : Covers I (i.length + 1)) (hc : Covers I ((i.getD 0 []).length + 1))
    (hts : Covers I (M.length + 1)) : passes I i M ↔ solution i (M.map move) := by
  rw [passes, allCells_iff hr hc, solution, perm_iff]
  have hall (q : Point) : q ∈ (M.map move).flatMap ends ↔ ∃ m ∈ M, q ∈ ends (move m) := by
    rw [List.flatMap_map, List.mem_flatMap]
  simp only [hall, List.length_map, List.getElem_map]
  constructor
  · rintro ⟨h, hs⟩
    have step (t : ℕ) (ht : t < M.length) := hs t (hts t (by omega)) ht
    refine ⟨⟨h, fun t ht => ?_⟩, fun t ht => ?_⟩
    · have ht' := step t ht
      rw [List.getD_eq_getElem _ _ ht] at ht'
      obtain ⟨a, b, d, f, g, _⟩ := ht'
      exact ⟨loc_mem.mpr a, loc_mem.mpr b, d, mt (removed_iff hts ht _).mpr f,
        mt (removed_iff hts ht _).mpr g⟩
    · have ht' := step t ht
      rw [List.getD_eq_getElem _ _ ht] at ht'
      obtain ⟨a, b, _, _, _, e, r⟩ := ht'
      have hroute := (route_iff hr hc (loc_mem.mpr a) (loc_mem.mpr b)).mp r
      simp only [removed_iff hts ht] at hroute
      exact ⟨e, hroute⟩
  · rintro ⟨⟨h, hp⟩, hs⟩
    refine ⟨h, fun t _ ht => ?_⟩
    obtain ⟨a, b, d, f, g⟩ := hp t ht
    obtain ⟨e, r⟩ := hs t ht
    rw [List.getD_eq_getElem _ _ ht]
    refine ⟨loc_mem.mp a, loc_mem.mp b, d, mt (removed_iff hts ht _).mp f,
      mt (removed_iff hts ht _).mp g, e, (route_iff hr hc a b).mpr ?_⟩
    simp only [removed_iff hts ht]
    exact r

/-! ### Polynomial-time checks on the finite search space -/

section
variable {X : Type} [BitstringEncoding X]

private theorem checksOfIff {p q : X → Prop} (hp : Checks p) (h : ∀ x, p x ↔ q x) : Checks q := by
  rwa [← funext fun x => propext (h x)]

-- Board cells use ordinary coordinates, bends use a one-unit offset to include -1.
-- The offset is fixed for a given expression, not part of the input.
private def Coord (f : X → ℤ) :=
  ∃ n : X → ℕ, Reads n ∧ ((∀ x, f x = (n x : ℤ)) ∨ (∀ x, f x = (n x : ℤ) - 1))
private def Position (p : X → Point) := Coord (fun x => (p x).1) ∧ Coord (fun x => (p x).2)

private theorem readCoord {f : X → ℕ} (h : Reads f) : Coord (fun x => f x) :=
  ⟨_, h, Or.inl (fun _ => rfl)⟩

private theorem readLoc {f : X → Cell} (h : Reads f) : Position (fun x => loc (f x)) :=
  ⟨readCoord h.fst, readCoord h.snd⟩

private theorem Coord.up {f : X → ℤ} {A : Type} [BitstringEncoding A] (h : Coord f) :
    Coord (fun z : X × A => f z.1) := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨_, hn.lift, e.imp (fun h _ => h _) (fun h _ => h _)⟩

private theorem Position.up {p : X → Point} {A : Type} [BitstringEncoding A] (h : Position p) :
    Position (fun z : X × A => p z.1) := ⟨h.1.up, h.2.up⟩

private theorem Coord.le {f g : X → ℤ} (hf : Coord f) (hg : Coord g) :
    Checks (fun x => f x ≤ g x) := by
  obtain ⟨n, hn, en⟩ := hf
  obtain ⟨m, hm, em⟩ := hg
  rcases en with e | e <;> rcases em with d | d
  · exact checksOfIff (Decoded.Test.le hn hm) fun x => by rw [e, d]; omega
  · exact checksOfIff (Checks.lt hn hm) fun x => by rw [e, d]; omega
  · exact checksOfIff (Decoded.Test.le hn (Readable.add hm (.const 1))) fun x => by
      rw [e, d]; omega
  · exact checksOfIff (Decoded.Test.le hn hm) fun x => by rw [e, d]; omega

private theorem Coord.eq {f g : X → ℤ} (hf : Coord f) (hg : Coord g) :
    Checks (fun x => f x = g x) :=
  checksOfIff ((hf.le hg).and (hg.le hf)) fun _ => le_antisymm_iff.symm

private theorem Coord.between {f g h : X → ℤ} (hf : Coord f) (hg : Coord g) (hh : Coord h) :
    Checks (fun x => min (f x) (g x) ≤ h x ∧ h x ≤ max (f x) (g x)) :=
  checksOfIff (((hf.le hh).or (hg.le hh)).and ((hh.le hf).or (hh.le hg))) fun x => by
    rw [min_le_iff, le_max_iff]

variable {p q a b : X → Point} {I : X → List ℕ} {i : X → ShisenShoInstance}
  {M : X → Moves} {t : X → ℕ}

private theorem Position.ne (ha : Position a) (hb : Position b) :
    Checks (fun x => a x ≠ b x) :=
  checksOfIff ((ha.1.eq hb.1).and (ha.2.eq hb.2)).not fun _ => by rw [Ne, Prod.ext_iff]

private theorem Position.align (ha : Position a) (hb : Position b) :
    Checks (fun x => aligned (a x) (b x)) := (ha.1.eq hb.1).or (ha.2.eq hb.2)

private theorem Position.segment (ha : Position a) (hb : Position b) (hq : Position q) :
    Checks (fun x => OnSegment (a x) (b x) (q x)) :=
  ((ha.1.eq hb.1).and ((hq.1.eq ha.1).and (ha.2.between hb.2 hq.2))).or
    ((ha.2.eq hb.2).and ((hq.2.eq ha.2).and (ha.1.between hb.1 hq.1)))

private theorem Position.hit (hq : Position q) {m : X → Cell × Cell} (hm : Reads m) :
    Checks (fun x => q x ∈ ends (move (m x))) :=
  checksOfIff ((hq.ne (readLoc hm.fst)).not.or (hq.ne (readLoc hm.snd)).not) fun _ => by
    simp [ends, move]

private theorem checkRemoved (hI : Reads I) (hM : Reads M) (ht : Reads t) (hq : Position q) :
    Checks (fun x => removed (I x) (M x) (t x) (q x)) := by
  unfold removed
  apply Checks.any hI
  have u : Reads (fun z : X × ℕ => z.2) := Reads.self.snd
  exact (Checks.lt u ht.lift).and (hq.up.hit (Readable.get hM.lift u default))

private theorem checkInside {r c : X → ℕ} (hi : Reads i) (hr : Reads r) (hc : Reads c) :
    Checks (fun x => inside (i x) (r x, c x)) :=
  (Checks.lt hr (Readable.len hi)).and (Checks.lt hc (Readable.len (Readable.get hi (.const 0) [])))

private theorem checkCells (hI : Reads I) (hi : Reads i) {P : X → Point → Prop}
    (h : Checks (fun z : (X × ℕ) × ℕ => P z.1.1 (loc (z.1.2, z.2)))) :
    Checks (fun x => AllCells (I x) (i x) (P x)) := by
  unfold AllCells
  apply Checks.all hI
  apply Checks.all hI.lift
  exact (checkInside hi.lift.lift Reads.self.fst.snd Reads.self.snd).imp h

private theorem checkBend (hI : Reads I) {P : X → Point → Prop}
    (h : Checks (fun z : (X × ℕ) × ℕ => P z.1.1 ((z.1.2 : ℤ) - 1, (z.2 : ℤ) - 1))) :
    Checks (fun x => Bend (I x) (P x)) := by
  unfold Bend
  apply Checks.any hI
  apply Checks.any hI.lift
  exact h

private theorem bendPosition :
    Position (fun z : (X × ℕ) × ℕ => ((z.1.2 : ℤ) - 1, (z.2 : ℤ) - 1)) :=
  ⟨⟨_, Reads.self.fst.snd, Or.inr (fun _ => rfl)⟩, ⟨_, Reads.self.snd, Or.inr (fun _ => rfl)⟩⟩

private theorem clearPath (hI : Reads I) (hi : Reads i) (hM : Reads M) (ht : Reads t)
    (ha : Position a) (hb : Position b) (hp : Position p) (hq : Position q) :
    Checks (fun x => aligned (a x) (p x) ∧ aligned (p x) (q x) ∧ aligned (q x) (b x) ∧
      AllCells (I x) (i x) fun v =>
        (OnSegment (a x) (p x) v ∨ OnSegment (p x) (q x) v ∨ OnSegment (q x) (b x) v) →
        v ≠ a x → v ≠ b x → removed (I x) (M x) (t x) v) := by
  refine (ha.align hp).and ((hp.align hq).and ((hq.align hb).and ?_))
  apply checkCells hI hi
  have v : Position (fun z : (X × ℕ) × ℕ => loc (z.1.2, z.2)) :=
    ⟨readCoord Reads.self.fst.snd, readCoord Reads.self.snd⟩
  exact ((ha.up.up.segment hp.up.up v).or
    ((hp.up.up.segment hq.up.up v).or (hq.up.up.segment hb.up.up v))).imp
    ((v.ne ha.up.up).imp ((v.ne hb.up.up).imp
      (checkRemoved hI.lift.lift hM.lift.lift ht.lift.lift v)))

private theorem checkRoute (hI : Reads I) (hi : Reads i) (hM : Reads M) (ht : Reads t)
    (ha : Position a) (hb : Position b) :
    Checks (fun x => Route (I x) (i x) (removed (I x) (M x) (t x)) (a x) (b x)) := by
  unfold Route
  apply checkBend hI
  apply checkBend hI.lift.lift
  exact clearPath hI.lift.lift.lift.lift hi.lift.lift.lift.lift
    hM.lift.lift.lift.lift ht.lift.lift.lift.lift
    ha.up.up.up.up hb.up.up.up.up bendPosition.up.up bendPosition

private theorem checkLegal (hI : Reads I) (hi : Reads i) (hM : Reads M) (ht : Reads t)
    {m : X → Cell × Cell} (hm : Reads m) :
    Checks (fun x => legal (I x) (i x) (M x) (t x) (m x)) := by
  have lab {c : X → Cell} (hc : Reads c) : Reads (fun x => label (i x) (loc (c x))) := by
    simpa [label, loc] using! Readable.get (Readable.get hi hc.fst []) hc.snd 0
  have a := readLoc hm.fst
  have b := readLoc hm.snd
  exact (checkInside hi hm.fst.fst hm.fst.snd).and ((checkInside hi hm.snd.fst hm.snd.snd).and
    ((a.ne b).and ((checkRemoved hI hM ht a).not.and ((checkRemoved hI hM ht b).not.and
      ((Checks.eq (lab hm.fst) (lab hm.snd)).and (checkRoute hI hi hM ht a b))))))

private theorem checkPasses (hI : Reads I) (hi : Reads i) (hM : Reads M) :
    Checks (fun x => passes (I x) (i x) (M x)) := by
  unfold passes
  apply Checks.and
  · apply checkCells hI hi
    apply Checks.any hM.lift.lift
    have v : Position (fun z : (X × ℕ) × ℕ => loc (z.1.2, z.2)) :=
      ⟨readCoord Reads.self.fst.snd, readCoord Reads.self.snd⟩
    exact v.up.hit Reads.self.snd
  · apply Checks.all hI
    have u : Reads (fun z : X × ℕ => z.2) := Reads.self.snd
    exact (Checks.lt u (Readable.len hM.lift)).imp
      (checkLegal hI.lift hi.lift hM.lift u (Readable.get hM.lift u default))

private theorem checkClosed {A : Type} [BitstringEncoding A] {f : X → List A}
    (hI : Reads I) (hf : Reads f) : Checks (fun x => Closed (I x) (f x).length) := by
  unfold Closed
  apply Checks.all hI
  have u : Reads (fun z : X × ℕ => z.2) := Reads.self.snd
  have n := Readable.len (hf.lift (γ := ℕ))
  exact ((Checks.lt u n).or (Checks.eq u n)).imp (Checks.mem (Readable.add u (.const 1)) hI.lift)

end

/-! ### Soundness, completeness and size -/

private def accepts (z : ShisenShoInstance × Certificate) :=
  WellFormed z.1 ∧ 0 ∈ z.2.1 ∧ Closed z.2.1 z.1.length ∧
    Closed z.2.1 (z.1.getD 0 []).length ∧ Closed z.2.1 z.2.2.length ∧ passes z.2.1 z.1 z.2.2

private theorem testsAccepts : Checks accepts := by
  have h : Reads (fun z : ShisenShoInstance × Certificate => z) := Reads.self
  have hi := h.fst
  have hI := h.snd.fst
  have hM := h.snd.snd
  have wf : Checks (fun z : ShisenShoInstance × Certificate => WellFormed z.1) := by
    obtain ⟨r, hr, e⟩ := testsWellFormed
    exact ⟨_, polyFirstFrame.comp hr, fun hs => e (decode_pair_fields hs).1⟩
  exact wf.and ((Checks.mem (.const 0) hI).and ((checkClosed hI hi).and
    ((checkClosed hI (Readable.get hi (.const 0) [])).and
      ((checkClosed hI hM).and (checkPasses hI hi hM)))))

private theorem sound {i : ShisenShoInstance} {w : Certificate} (h : accepts (i, w)) :
    WellFormed i ∧ ShisenShoFeasible i := by
  obtain ⟨hw, h0, hr, hc, ht, h⟩ := h
  exact ⟨hw, w.2.map move, (passes_iff (covers h0 hr) (covers h0 hc) (covers h0 ht)).mp h⟩

private theorem solution_nat {i : ShisenShoInstance} (hf : ShisenShoFeasible i) :
    ∃ M : Moves, solution i (M.map move) := by
  obtain ⟨ps, hp, h⟩ := hf
  let cell (p : Point) : Cell := (p.1.toNat, p.2.toNat)
  have he {p : Point} (h : p ∈ cells i) : loc (cell p) = p := by
    obtain ⟨r, c, _, _, rfl⟩ := mem_cells.mp h
    simp [loc, cell]
  refine ⟨ps.map fun m => (cell m.1, cell m.2), ?_⟩
  have hmap : (ps.map fun m => (cell m.1, cell m.2)).map move = ps := by
    rw [List.map_map]
    refine ((List.map_inj_left (g := id)).mpr ?_).trans (List.map_id _)
    intro m hm
    have hm' {p} (h : p ∈ ends m) := hp.mem_iff.mp (List.mem_flatMap.mpr ⟨m, hm, h⟩)
    exact Prod.ext (he (hm' (by simp [ends]))) (he (hm' (by simp [ends])))
  rw [hmap]
  exact ⟨hp, h⟩

private theorem move_bound {i : ShisenShoInstance} {M : Moves} (hw : WellFormed i)
    (hs : solution i (M.map move)) : M.length * 2 = i.flatten.length := by
  have h := hs.1.length_eq
  have he : i.map List.length = i.map (fun _ => (i.getD 0 []).length) :=
    List.map_inj_left.mpr hw.2.2.1
  rw [List.length_flatten, he]
  simpa [ends, cells, List.length_flatMap, List.bind_eq_flatMap, List.pure_def,
    List.map_const', List.sum_replicate, Function.comp_def] using h

private theorem complete {x : Bits} {i : ShisenShoInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : ShisenShoFeasible i) :
    ∃ w : Certificate, (bitEncode w).length ≤ 32 * (x.length + 2) ^ 2 ∧ accepts (i, w) := by
  obtain ⟨M, hs⟩ := solution_nat hf
  have hr := decoded_list_length_le hx
  have hsum := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hx
  have hc : (i.getD 0 []).length ≤ x.length := by
    have h0 : 0 < i.length := List.length_pos_iff.mpr hw.1
    rw [List.getD_eq_getElem _ _ h0]
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length)
      (List.getElem_mem h0))).trans hsum
  rw [← List.length_flatten, ← move_bound hw hs] at hsum
  have hm : M.length ≤ x.length := by omega
  let I := List.range (x.length + 2)
  have h0 : 0 ∈ I := List.mem_range.mpr (by omega)
  have closed {n : ℕ} (hn : n ≤ x.length) : Closed I n :=
    fun _ _ hk => List.mem_range.mpr (by omega)
  refine ⟨(I, M), ?_, hw, h0, closed hr, closed hc, closed hm,
    (passes_iff (covers h0 (closed hr)) (covers h0 (closed hc)) (covers h0 (closed hm))).mpr hs⟩
  have hi := bounded_nat_list_encode_length_le I (x.length + 2) (by simp [I])
    (fun _ h => List.mem_range.mp h)
  have cellSize {c : Cell} (h : loc c ∈ cells i) : (bitEncode c).length ≤ 3 * x.length + 1 := by
    obtain ⟨ha, hb⟩ := loc_mem.mp h
    have h1 := Nat.size_le.mpr ((ha.trans_le hr).trans (Nat.lt_two_pow_self))
    have h2 := Nat.size_le.mpr ((hb.trans_le hc).trans (Nat.lt_two_pow_self))
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have movesSize : (bitEncode M).length ≤ M.length * (2 * (9 * x.length + 4) + 1) := by
    apply length_bitEncode_list_le
    intro m hmem
    have h {p} (hp : p ∈ ends (move m)) := hs.1.mem_iff.mp
      (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (f := move) hmem, hp⟩)
    have ha := cellSize (c := m.1) (h (by simp [ends, move]))
    have hb := cellSize (c := m.2) (h (by simp [ends, move]))
    rw [length_bitEncode_prod]
    omega
  have hm' := movesSize.trans (Nat.mul_le_mul_right _ hm)
  rw [length_bitEncode_prod]
  nlinarith

/-- **GENERALIZED SHISEN-SHO belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem shisenSho_mem_NP :
    shisenShoDec ∈ Cslib.Complexity.NP := by
  have hc := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable ShisenShoInstance :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod hc hc))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ ShisenShoFeasible i)
    (check := fun i w => accepts (i, w)) hi hcert
    (Polynomial.C 32 * (Polynomial.X + Polynomial.C 2) ^ 2) (fun x => ?_)
    testsAccepts (fun _ _ => sound) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := ShisenShoInstance) x <;> simp [shisenShoDec, hx]
  · obtain ⟨w, hlen, hw⟩ := complete hx h.1 h.2
    exact ⟨w, hw, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.ShisenSho
