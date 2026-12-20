/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShisenShoDefs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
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

The verifier uses `FrameLoop` on the raw encodings. The local `Reads` and `Tests` predicates
keep track of what those loops compute on successfully decoded inputs, including noncanonical
representations. Only the multiplicity check needs to normalise all the labels first.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShisenSho

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan polyBlocks blocks_frame unframeBits unframeBits_encode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode polyEncode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Point := ℤ × ℤ
private abbrev Cell := ℕ × ℕ
private abbrev Moves := List (Cell × Cell)
private abbrev Certificate := List ℕ × Moves

section
variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

private def Reads (f : X → A) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → bitDecode (r s) = some (f x)

private def Tests (p : X → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → (r s = true ↔ p x)

private theorem Reads.input : Reads (fun x : X => x) :=
  ⟨_, polyDecode polyEncode, fun _ _ h => h⟩

private theorem Reads.const (a : A) : Reads (fun _ : X => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => by simp⟩

private theorem Reads.fst {f : X → A × B} (hf : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyFirstFrame, fun s x hs => (decode_pair_fields (h s x hs)).1⟩

private theorem Reads.snd {f : X → A × B} (hf : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyAfterFrame, fun s x hs => (decode_pair_fields (h s x hs)).2⟩

private theorem Reads.up {f : X → A} (hf : Reads f) : Reads (fun z : X × B => f z.1) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hr, fun s z hs => h _ _ (decode_pair_fields hs).1⟩

private theorem Reads.get {f : X → List A} {j : X → ℕ} (hf : Reads f) (hj : Reads j) (d : A) :
    Reads (fun x => (f x).getD (j x) d) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨k, hk, e⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hk hr) (polyFrameAt hk hr) (polyConst (bitEncode d)), ?_⟩
  intro s x hs
  have he : decodeNat (k s) = j x := Option.some.inj (e s x hs)
  dsimp only
  rw [frameLt_decode (h s x hs), ← he]
  by_cases hj : decodeNat (k s) < (f x).length
  · rw [ite_eq_left (decide_eq_true hj), List.getD_eq_getElem _ _ hj]
    exact frameAt_decode (h s x hs) hj
  · simp [hj, List.getD]

private theorem Reads.next {f g : X → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun x => f x + 1 = g x) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨t, ht, e⟩ := hg
  refine ⟨_, MaximumWeightConnectedSubgraph.polyNatAdd hr (polyConst [true]) ht, fun s x hs => ?_⟩
  have ha : decodeNat (r s) = f x := Option.some.inj (h s x hs)
  have hb : decodeNat (t s) = g x := Option.some.inj (e s x hs)
  simp [ha, hb, show decodeNat [true] = 1 by rfl]

private theorem Reads.eq {f g : X → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun x => f x = g x) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨t, ht, e⟩ := hg
  refine ⟨_, polyNatEq hr ht, fun s x hs => ?_⟩
  have ha : decodeNat (r s) = f x := Option.some.inj (h s x hs)
  have hb : decodeNat (t s) = g x := Option.some.inj (e s x hs)
  simp [ha, hb]

private theorem Reads.lt {f g : X → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun x => f x < g x) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨t, ht, e⟩ := hg
  refine ⟨_, polyNatLt hr ht, fun s x hs => ?_⟩
  have ha : decodeNat (r s) = f x := Option.some.inj (h s x hs)
  have hb : decodeNat (t s) = g x := Option.some.inj (e s x hs)
  simp [ha, hb]

private theorem Reads.inRange {j : X → ℕ} {f : X → List A} (hj : Reads j) (hf : Reads f) :
    Tests (fun x => j x < (f x).length) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨t, ht, e⟩ := hj
  refine ⟨_, polyFrameLt ht hr, fun s x hs => ?_⟩
  have he : decodeNat (t s) = j x := Option.some.inj (e s x hs)
  simp [frameLt_decode (h s x hs), he]

private theorem Reads.atEnd {j : X → ℕ} {f : X → List A} (hj : Reads j) (hf : Reads f) :
    Tests (fun x => j x = (f x).length) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨t, ht, e⟩ := hj
  refine ⟨_, polyFrameCountEq ht hr, fun s x hs => ?_⟩
  have he : decodeNat (t s) = j x := Option.some.inj (e s x hs)
  simp [frameCountEq_decode (h s x hs), he, eq_comm]

private theorem Reads.sameLength {f g : X → List A} (hf : Reads f) (hg : Reads g) :
    Tests (fun x => (f x).length = (g x).length) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨t, ht, e⟩ := hg
  have ht' : IsPolyTime (fun _ : Bits => true) := polyHead (polyConst [true])
  refine ⟨_, polyAll2 (P := fun _ _ _ => true) ht' (polyConst []) hr ht, fun s x hs => ?_⟩
  rw [all2_decode (Q := fun _ _ => true) (h s x hs) (e s x hs) (by intros; rfl)]
  simp

variable {p q : X → Prop}

private theorem Tests.iff (hp : Tests p) (h : ∀ x, p x ↔ q x) : Tests q := by
  obtain ⟨r, hr, e⟩ := hp
  exact ⟨r, hr, fun s x hs => (e s x hs).trans (h x)⟩

private theorem Tests.and (hp : Tests p) (hq : Tests q) : Tests (fun x => p x ∧ q x) := by
  obtain ⟨r, hr, h⟩ := hp
  obtain ⟨t, ht, e⟩ := hq
  exact ⟨_, combine Bool.and hr ht, fun s x hs => by simp [h s x hs, e s x hs]⟩

private theorem Tests.or (hp : Tests p) (hq : Tests q) : Tests (fun x => p x ∨ q x) := by
  obtain ⟨r, hr, h⟩ := hp
  obtain ⟨t, ht, e⟩ := hq
  exact ⟨_, combine Bool.or hr ht, fun s x hs => by simp [h s x hs, e s x hs]⟩

private theorem Tests.not (hp : Tests p) : Tests (fun x => ¬ p x) := by
  obtain ⟨r, hr, h⟩ := hp
  exact ⟨_, polyNotB hr, fun s x hs => by simp [← h s x hs]⟩

private theorem Tests.imp (hp : Tests p) (hq : Tests q) : Tests (fun x => p x → q x) :=
  (hp.not.or hq).iff fun _ => or_iff_not_imp_left.trans (by simp)

private theorem decodePack {s t : Bits} {x : X} {a : A} (hs : bitDecode s = some x)
    (ht : bitDecode t = some a) : bitDecode (delimit s ++ t) = some (x, a) := by
  unfold bitDecode BitstringEncoding.instProd
  simp [hs, ht]

private theorem Reads.all {f : X → List A} (hf : Reads f) {P : X → A → Prop}
    (hp : Tests (fun z : X × A => P z.1 z.2)) : Tests (fun x => ∀ a ∈ f x, P x a) := by
  classical
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨t, ht, e⟩ := hp
  have hi : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  refine ⟨_, polyAllF (P := fun s b => t (delimit s ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht) hi hr, fun s x hs => ?_⟩
  rw [allF_decode (Q := fun a => decide (P x a)) (h s x hs) ?_]
  · simp
  · intro b a hb
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact e _ _ (decodePack hs hb)

private theorem Reads.ex {f : X → List A} (hf : Reads f) {P : X → A → Prop}
    (hp : Tests (fun z : X × A => P z.1 z.2)) : Tests (fun x => ∃ a ∈ f x, P x a) :=
  (hf.all (P := fun x a => ¬ P x a) hp.not).not.iff fun x => by simp

private theorem Reads.mem {f : X → List ℕ} {j : X → ℕ} (hj : Reads j) (hf : Reads f) :
    Tests (fun x => j x ∈ f x) :=
  (hf.ex (P := fun x a => j x = a) (hj.up.eq Reads.input.snd)).iff fun x => by simp

end

/-! ### Checking label multiplicities -/

-- Strip only the outer framing, then complete missing high bits within each label frame.
private def labelsRaw : Bits → Bits :=
  FrameMap.frameMap (fun (_ : Option Bool) b => (some b, [b]))
    (fun q => if q = some false then [true] else []) none ∘ unframeBits

private theorem labelsRaw_eq {x : Bits} {i : ShisenShoInstance} (hx : bitDecode x = some i) :
    labelsRaw x = bitEncode i.flatten := by
  have frames : ∃ ps : List Bits,
      unframeBits x = (ps.map delimit).flatten ∧ ps.map decodeNat = i.flatten := by
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some i at hx
    obtain ⟨rs, h, e⟩ := Option.bind_eq_some_iff.mp hx
    rw [blocks_decode_sound h]
    clear h hx
    replace e := List.mapM_eq_some_iff_forall₂.mp e
    induction e with
    | nil => exact ⟨[], by simp [unframeBits], rfl⟩
    | @cons s row rs rows hr _ ih =>
      rw [decode_list_nat] at hr
      obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨qs, hq, eq⟩ := ih
      refine ⟨ps ++ qs, ?_, by simp [eq]⟩
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append]
      unfold unframeBits at hq ⊢
      rw [blocks_frame, hq]
      simpa using blocks_decode_sound hp
  obtain ⟨ps, hp, he⟩ := frames
  have norm (p : Bits) (q : Option Bool) :
      scan (fun (_ : Option Bool) b => (some b, [b]))
        (fun l => if l = some false then [true] else []) q p =
        p ++ if p.getLast?.getD (q.getD true) = false then [true] else [] := by
    induction p generalizing q with
    | nil => cases q with
      | none => rfl
      | some b => cases b <;> rfl
    | cons b p ih =>
      rw [scan, ih]
      cases p with
      | nil => cases b <;> rfl
      | cons c p => simp [List.getLast?_cons]
  rw [labelsRaw, Function.comp_apply, hp, FrameMap.frameMap_frames, ← he,
    encode_decoded_nat_blocks]
  congr 1
  apply List.map_inj_left.mpr
  intro p _
  rw [norm, FramedCNF.normalizeNat]
  cases p.getLast? with
  | none => simp
  | some b => cases b <;> simp

private theorem four_copies (l : List ℕ) :
    (FrameCount.countCheck true (bitEncode l) [true, true, true, true] &&
      FrameCount.countCheck false (bitEncode l) [true, true, true, true, true]) = true ↔
      ∀ n ∈ l, l.count n = 4 := by
  have hinj : Function.Injective (bitEncode (α := ℕ)) := fun _ _ h => by
    simpa only [bitDecode_bitEncode, Option.some.injEq] using congrArg (bitDecode (α := ℕ)) h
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

private theorem testsWellFormed : Tests WellFormed := by
  have h : Reads (fun i : ShisenShoInstance => i) := Reads.input
  have h0 : Reads (fun _ : ShisenShoInstance => 0) := Reads.const _
  have first := h.get h0 []
  have rect := h.all (P := fun i row => row.length = (i.getD 0 []).length)
    (Reads.input.snd.sameLength first.up)
  have four : Tests (fun i : ShisenShoInstance => ∀ n ∈ i.flatten, i.flatten.count n = 4) := by
    have hp : IsPolyTime labelsRaw := (polyBlocks _ _ _).comp (FrameMap.polyFrameMap _ _ _)
    have hc (d : Bool) (u : Bits) :=
      (StreamScan.polyPair hp (polyConst u)).comp (FrameCount.isPolyTime_countCheck d)
    refine ⟨_, combine Bool.and (hc true [true, true, true, true])
      (hc false [true, true, true, true, true]), fun s i hs => ?_⟩
    simp only [Function.comp_apply, labelsRaw_eq hs, four_copies]
  exact ((h0.atEnd h).not.and ((h0.atEnd first).not.and (rect.and four))).iff fun i => by
    simp only [WellFormed, eq_comm (a := (0 : ℕ)), List.length_eq_zero_iff, ne_eq]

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

-- Board cells use ordinary coordinates, bends use a one-unit offset to include -1.
-- The offset is fixed for a given expression, not part of the input.
private def Coord (f : X → ℤ) :=
  ∃ n : X → ℕ, Reads n ∧ ((∀ x, f x = (n x : ℤ)) ∨ (∀ x, f x = (n x : ℤ) - 1))
private def Position (p : X → Point) := Coord (fun x => (p x).1) ∧ Coord (fun x => (p x).2)

private theorem Reads.coord {f : X → ℕ} (h : Reads f) : Coord (fun x => f x) :=
  ⟨_, h, Or.inl (fun _ => rfl)⟩

private theorem Reads.loc {f : X → Cell} (h : Reads f) : Position (fun x => loc (f x)) :=
  ⟨h.fst.coord, h.snd.coord⟩

private theorem Coord.up {f : X → ℤ} {A : Type} [BitstringEncoding A] (h : Coord f) :
    Coord (fun z : X × A => f z.1) := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨_, hn.up, e.imp (fun h _ => h _) (fun h _ => h _)⟩

private theorem Position.up {p : X → Point} {A : Type} [BitstringEncoding A] (h : Position p) :
    Position (fun z : X × A => p z.1) := ⟨h.1.up, h.2.up⟩

private theorem Coord.le {f g : X → ℤ} (hf : Coord f) (hg : Coord g) :
    Tests (fun x => f x ≤ g x) := by
  obtain ⟨n, hn, en⟩ := hf
  obtain ⟨m, hm, em⟩ := hg
  rcases en with e | e <;> rcases em with d | d
  · exact (hm.lt hn).not.iff fun x => by rw [e, d]; omega
  · exact (hn.lt hm).iff fun x => by rw [e, d]; omega
  · exact ((hm.lt hn).not.or (hm.next hn)).iff fun x => by rw [e, d]; omega
  · exact (hm.lt hn).not.iff fun x => by rw [e, d]; omega

private theorem Coord.eq {f g : X → ℤ} (hf : Coord f) (hg : Coord g) :
    Tests (fun x => f x = g x) :=
  ((hf.le hg).and (hg.le hf)).iff fun _ => le_antisymm_iff.symm

private theorem Coord.between {f g h : X → ℤ} (hf : Coord f) (hg : Coord g) (hh : Coord h) :
    Tests (fun x => min (f x) (g x) ≤ h x ∧ h x ≤ max (f x) (g x)) :=
  (((hf.le hh).or (hg.le hh)).and ((hh.le hf).or (hh.le hg))).iff fun x => by
    rw [min_le_iff, le_max_iff]

variable {p q a b : X → Point} {I : X → List ℕ} {i : X → ShisenShoInstance}
  {M : X → Moves} {t : X → ℕ}

private theorem Position.ne (ha : Position a) (hb : Position b) :
    Tests (fun x => a x ≠ b x) :=
  ((ha.1.eq hb.1).and (ha.2.eq hb.2)).not.iff fun _ => by rw [Ne, Prod.ext_iff]

private theorem Position.align (ha : Position a) (hb : Position b) :
    Tests (fun x => aligned (a x) (b x)) := (ha.1.eq hb.1).or (ha.2.eq hb.2)

private theorem Position.segment (ha : Position a) (hb : Position b) (hq : Position q) :
    Tests (fun x => OnSegment (a x) (b x) (q x)) :=
  ((ha.1.eq hb.1).and ((hq.1.eq ha.1).and (ha.2.between hb.2 hq.2))).or
    ((ha.2.eq hb.2).and ((hq.2.eq ha.2).and (ha.1.between hb.1 hq.1)))

private theorem Position.hit (hq : Position q) {m : X → Cell × Cell} (hm : Reads m) :
    Tests (fun x => q x ∈ ends (move (m x))) :=
  ((hq.ne hm.fst.loc).not.or (hq.ne hm.snd.loc).not).iff fun _ => by simp [ends, move]

private theorem checkRemoved (hI : Reads I) (hM : Reads M) (ht : Reads t) (hq : Position q) :
    Tests (fun x => removed (I x) (M x) (t x) (q x)) := by
  unfold removed
  apply hI.ex
  have u : Reads (fun z : X × ℕ => z.2) := Reads.input.snd
  exact (u.lt ht.up).and (hq.up.hit (hM.up.get u default))

private theorem checkInside {r c : X → ℕ} (hi : Reads i) (hr : Reads r) (hc : Reads c) :
    Tests (fun x => inside (i x) (r x, c x)) :=
  (hr.inRange hi).and (hc.inRange (hi.get (Reads.const 0) []))

private theorem checkCells (hI : Reads I) (hi : Reads i) {P : X → Point → Prop}
    (h : Tests (fun z : (X × ℕ) × ℕ => P z.1.1 (loc (z.1.2, z.2)))) :
    Tests (fun x => AllCells (I x) (i x) (P x)) := by
  unfold AllCells
  apply hI.all
  apply hI.up.all
  exact (checkInside hi.up.up Reads.input.fst.snd Reads.input.snd).imp h

private theorem checkBend (hI : Reads I) {P : X → Point → Prop}
    (h : Tests (fun z : (X × ℕ) × ℕ => P z.1.1 ((z.1.2 : ℤ) - 1, (z.2 : ℤ) - 1))) :
    Tests (fun x => Bend (I x) (P x)) := by
  unfold Bend
  apply hI.ex
  apply hI.up.ex
  exact h

private theorem bendPosition :
    Position (fun z : (X × ℕ) × ℕ => ((z.1.2 : ℤ) - 1, (z.2 : ℤ) - 1)) :=
  ⟨⟨_, Reads.input.fst.snd, Or.inr (fun _ => rfl)⟩, ⟨_, Reads.input.snd, Or.inr (fun _ => rfl)⟩⟩

private theorem clearPath (hI : Reads I) (hi : Reads i) (hM : Reads M) (ht : Reads t)
    (ha : Position a) (hb : Position b) (hp : Position p) (hq : Position q) :
    Tests (fun x => aligned (a x) (p x) ∧ aligned (p x) (q x) ∧ aligned (q x) (b x) ∧
      AllCells (I x) (i x) fun v =>
        (OnSegment (a x) (p x) v ∨ OnSegment (p x) (q x) v ∨ OnSegment (q x) (b x) v) →
        v ≠ a x → v ≠ b x → removed (I x) (M x) (t x) v) := by
  refine (ha.align hp).and ((hp.align hq).and ((hq.align hb).and ?_))
  apply checkCells hI hi
  have v : Position (fun z : (X × ℕ) × ℕ => loc (z.1.2, z.2)) :=
    ⟨Reads.input.fst.snd.coord, Reads.input.snd.coord⟩
  exact ((ha.up.up.segment hp.up.up v).or
    ((hp.up.up.segment hq.up.up v).or (hq.up.up.segment hb.up.up v))).imp
    ((v.ne ha.up.up).imp ((v.ne hb.up.up).imp (checkRemoved hI.up.up hM.up.up ht.up.up v)))

private theorem checkRoute (hI : Reads I) (hi : Reads i) (hM : Reads M) (ht : Reads t)
    (ha : Position a) (hb : Position b) :
    Tests (fun x => Route (I x) (i x) (removed (I x) (M x) (t x)) (a x) (b x)) := by
  unfold Route
  apply checkBend hI
  apply checkBend hI.up.up
  exact clearPath hI.up.up.up.up hi.up.up.up.up hM.up.up.up.up ht.up.up.up.up
    ha.up.up.up.up hb.up.up.up.up bendPosition.up.up bendPosition

private theorem checkLegal (hI : Reads I) (hi : Reads i) (hM : Reads M) (ht : Reads t)
    {m : X → Cell × Cell} (hm : Reads m) :
    Tests (fun x => legal (I x) (i x) (M x) (t x) (m x)) := by
  have lab {c : X → Cell} (hc : Reads c) : Reads (fun x => label (i x) (loc (c x))) := by
    simpa [label, loc] using (hi.get hc.fst []).get hc.snd 0
  have a := hm.fst.loc
  have b := hm.snd.loc
  exact (checkInside hi hm.fst.fst hm.fst.snd).and ((checkInside hi hm.snd.fst hm.snd.snd).and
    ((a.ne b).and ((checkRemoved hI hM ht a).not.and ((checkRemoved hI hM ht b).not.and
      (((lab hm.fst).eq (lab hm.snd)).and (checkRoute hI hi hM ht a b))))))

private theorem checkPasses (hI : Reads I) (hi : Reads i) (hM : Reads M) :
    Tests (fun x => passes (I x) (i x) (M x)) := by
  unfold passes
  apply Tests.and
  · apply checkCells hI hi
    apply hM.up.up.ex
    have v : Position (fun z : (X × ℕ) × ℕ => loc (z.1.2, z.2)) :=
      ⟨Reads.input.fst.snd.coord, Reads.input.snd.coord⟩
    exact v.up.hit Reads.input.snd
  · apply hI.all
    have u : Reads (fun z : X × ℕ => z.2) := Reads.input.snd
    exact (u.inRange hM.up).imp (checkLegal hI.up hi.up hM.up u (hM.up.get u default))

private theorem checkClosed {A : Type} [BitstringEncoding A] {f : X → List A}
    (hI : Reads I) (hf : Reads f) : Tests (fun x => Closed (I x) (f x).length) := by
  unfold Closed
  apply hI.all
  have u : Reads (fun z : X × ℕ => z.2) := Reads.input.snd
  apply ((u.inRange hf.up).or (u.atEnd hf.up)).imp
  exact (hI.up.ex (P := fun z a => z.2 + 1 = a) (u.up.next Reads.input.snd)).iff fun _ => by simp

end

/-! ### Soundness, completeness and size -/

private def accepts (z : ShisenShoInstance × Certificate) :=
  WellFormed z.1 ∧ 0 ∈ z.2.1 ∧ Closed z.2.1 z.1.length ∧
    Closed z.2.1 (z.1.getD 0 []).length ∧ Closed z.2.1 z.2.2.length ∧ passes z.2.1 z.1 z.2.2

private theorem testsAccepts : Tests accepts := by
  have h : Reads (fun z : ShisenShoInstance × Certificate => z) := Reads.input
  have hi := h.fst
  have hI := h.snd.fst
  have hM := h.snd.snd
  have wf : Tests (fun z : ShisenShoInstance × Certificate => WellFormed z.1) := by
    obtain ⟨r, hr, e⟩ := testsWellFormed
    exact ⟨_, polyFirstFrame.comp hr, fun _ _ hs => e _ _ (decode_pair_fields hs).1⟩
  exact wf.and (((Reads.const 0).mem hI).and ((checkClosed hI hi).and
    ((checkClosed hI (hi.get (Reads.const 0) [])).and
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
    apply MaximumWeightConnectedSubgraph.length_encode_list_le
    intro m hmem
    have h {p} (hp : p ∈ ends (move m)) := hs.1.mem_iff.mp
      (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (f := move) hmem, hp⟩)
    have ha := cellSize (c := m.1) (h (by simp [ends, move]))
    have hb := cellSize (c := m.2) (h (by simp [ends, move]))
    change (delimit (bitEncode m.1) ++ bitEncode m.2).length ≤ _
    rw [List.length_append, length_delimit]
    omega
  have hm' := movesSize.trans (Nat.mul_le_mul_right _ hm)
  change (delimit (bitEncode I) ++ bitEncode M).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-! ### The verifier rejects undecodable inputs before using the decoded checks. -/

private def verify (r : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := ShisenShoInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && r (delimit q.1 ++ q.2)

private theorem polyVerify {r : Bits → Bool} (hr : IsPolyTime r) : IsPolyTime (verify r) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hc := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable ShisenShoInstance :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod hc hc))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hcert _ hw)) ((polyPack hx hw).comp hr)
  refine polyFromRaw h fun q => ?_
  have he : bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **GENERALIZED SHISEN-SHO belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem shisenSho_mem_NP :
    shisenShoDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨r, hr, h⟩ := testsAccepts
  refine ⟨Polynomial.C 32 * (Polynomial.X + Polynomial.C 2) ^ 2, verify r, polyVerify hr,
    fun x => ?_⟩
  cases hx : bitDecode (α := ShisenShoInstance) x with
  | none => simp [shisenShoDec, hx, verify]
  | some i =>
    simp only [shisenShoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hlen, hw'⟩ := complete hx hw hf
      refine ⟨bitEncode w, by simpa using hlen, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (h _ _ (decodePack hx (bitDecode_bitEncode w))).mpr hw'
    · rintro ⟨w, _, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hv.1.2
      exact sound ((h _ _ (decodePack hx hc)).mp hv.2)

end MetaMathlibExt.Complexity.NPComplete.ShisenSho
