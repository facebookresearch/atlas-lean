/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EdgeDominatingSetDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# From SAT to EDGE DOMINATING SET

Start with the simple 3-coloring instances of `GraphColoring.Hardness`. Replace each
nonisolated vertex by a triangle of color slots and each edge by three links between
corresponding slots. Budget one edge per triangle. The endpoints of a dominating set
must hit at least two slots in each triangle, so the budget forces exactly two, even if
some chosen edges are links. The missing slots give a proper coloring. Conversely, take
the edge opposite the assigned color in each triangle.

Only vertices occurring in the edge list need triangles. This lets us work directly on
binary labels without enumerating a possibly exponentially large vertex interval.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet

open Cslib.Complexity.Karp

private abbrev Edge := ℕ × ℕ

private def ends (e : Edge) : List ℕ := [e.1, e.2]

private def active (es : List Edge) := (es.flatMap ends).dedup

private theorem active_ends {es : List Edge} {e : Edge} (he : e ∈ es) :
    e.1 ∈ active es ∧ e.2 ∈ active es := by
  simp only [active, List.mem_dedup, List.mem_flatMap]
  exact ⟨⟨e, he, by simp [ends]⟩, ⟨e, he, by simp [ends]⟩⟩

-- Each of the three labels is obtained by prefixing three bits, even at vertex zero.
private def slot (v c : ℕ) := 8 * v + 4 + c

private def triangle (v : ℕ) : List Edge :=
  [(slot v 0, slot v 1), (slot v 0, slot v 2), (slot v 1, slot v 2)]

private def link (e : Edge) (c : ℕ) : Edge := (slot e.1 c, slot e.2 c)

private def links (e : Edge) : List Edge := [link e 0, link e 1, link e 2]

private def expand (n : ℕ) (es : List Edge) : EdgeDominatingSetInstance :=
  (slot n 0, (active es).flatMap triangle ++ es.flatMap links, (active es).length)

private theorem triangle_shape {v : ℕ} {p : Edge} (h : p ∈ triangle v) :
    p.1 / 8 = v ∧ p.2 / 8 = v ∧ p.1 < p.2 := by
  simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp only [slot] <;> omega

private theorem links_shape {e p : Edge} (h : p ∈ links e) :
    (p.1 / 8, p.2 / 8) = e := by
  simp only [links, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> apply Prod.ext <;> simp only [link, slot] <;> omega

private theorem expand_wellFormed {n : ℕ} {es : List Edge}
    (hw : GraphColoring.WellFormed (n, es, 3)) : WellFormed (expand n es) := by
  obtain ⟨hn, hb⟩ := hw
  change es.Nodup at hn
  change ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es at hb
  have ht {p : Edge} (hp : p ∈ (active es).flatMap triangle) :
      p.1 / 8 = p.2 / 8 ∧ p.2 / 8 < n ∧ p.1 < p.2 := by
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp hp
    obtain ⟨h₁, h₂, h₃⟩ := triangle_shape h
    obtain ⟨e, he, he'⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hv)
    have := hb e he
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at he'
    omega
  have hl {p : Edge} (hp : p ∈ es.flatMap links) : (p.1 / 8, p.2 / 8) ∈ es := by
    obtain ⟨e, he, h⟩ := List.mem_flatMap.mp hp
    rwa [links_shape h]
  simp only [WellFormed, expand, List.nodup_append, List.nodup_flatMap, List.mem_append, slot]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro v _
    simp [triangle, slot]
  · apply (List.nodup_dedup _).imp
    intro a b hab p ha hq
    exact hab ((triangle_shape ha).1.symm.trans (triangle_shape hq).1)
  · intro e _
    simp [links, link, slot]
  · apply hn.imp
    intro a b hab p ha hq
    exact hab ((links_shape ha).symm.trans (links_shape hq))
  · intro p hp q hq heq
    subst q
    exact (hb _ (hl hq)).2.2.1 (ht hp).1
  · intro p hp
    rcases hp with hp | hp
    · obtain ⟨h₁, h₂, h₃⟩ := ht hp
      refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (hr | hr)
      · exact (not_lt_of_ge h₃.le) (ht hr).2.2
      · exact (hb _ (hl hr)).2.2.1 h₁.symm
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hb _ (hl hp)
      dsimp only at h₁ h₂ h₃
      refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (hr | hr)
      · exact h₃ (ht hr).1.symm
      · exact h₄ (hl hr)

private def opposite (v : ℕ) (c : Fin 3) : Edge :=
  if c = 0 then (slot v 1, slot v 2) else if c = 1 then (slot v 0, slot v 2)
  else (slot v 0, slot v 1)

private theorem opposite_sublist (f : ℕ → Fin 3) (vs : List ℕ) :
    (vs.map fun v => opposite v (f v)).Sublist (vs.flatMap triangle) := by
  induction vs with
  | nil => exact .refl _
  | cons v vs ih =>
    have h : opposite v (f v) ∈ triangle v := by unfold opposite; split_ifs <;> simp [triangle]
    exact (List.singleton_sublist.mpr h).append ih

private theorem feasible_of_coloring {es : List Edge} {f : ℕ → Fin 3} (n : ℕ)
    (hf : ColProper f es) : EdgeDominatingSetFeasible (expand n es) := by
  let D := (active es).map fun v => opposite v (f v)
  refine ⟨D, (opposite_sublist f _).trans (List.sublist_append_left _ _),
    by simp [D, expand], ?_⟩
  have hit (v : ℕ) (hv : v ∈ active es) (c : Fin 3) (hc : c ≠ f v) :
      ∃ d ∈ D, d.1 = slot v c ∨ d.2 = slot v c := by
    refine ⟨opposite v (f v), List.mem_map_of_mem hv, ?_⟩
    unfold opposite
    split_ifs <;> simp only [slot] <;> omega
  have good (u v : ℕ) (hu : u ∈ active es) (hv : v ∈ active es) (a b : Fin 3)
      (h : a ≠ f u ∨ b ≠ f v) :
      ∃ d ∈ D, d.1 = slot u a ∨ d.1 = slot v b ∨ d.2 = slot u a ∨ d.2 = slot v b := by
    rcases h with h | h
    · obtain ⟨d, hd, h'⟩ := hit u hu a h
      exact ⟨d, hd, by tauto⟩
    · obtain ⟨d, hd, h'⟩ := hit v hv b h
      exact ⟨d, hd, by tauto⟩
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨v, hv, ht⟩ := List.mem_flatMap.mp he
    simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact good v v hv hv 0 1 (by omega)
    · exact good v v hv hv 0 2 (by omega)
    · exact good v v hv hv 1 2 (by omega)
  · obtain ⟨p, hp, hl⟩ := List.mem_flatMap.mp he
    obtain ⟨hu, hv⟩ := active_ends hp
    have H (c : Fin 3) := good _ _ hu hv c c (by have := hf p hp; omega)
    simp only [links, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact H 0
    · exact H 1
    · exact H 2

-- The fibers of the endpoint set over vertices have size at least two. Since their
-- total size is at most twice the number of active vertices, none can have size three.
private theorem coloring_of_feasible {n : ℕ} {es : List Edge}
    (h : EdgeDominatingSetFeasible (expand n es)) : ∃ f, ColProper f es := by
  obtain ⟨D, -, hsize, hdom⟩ := h
  change D.length ≤ (active es).length at hsize
  let S := (D.map Prod.fst ++ D.map Prod.snd).toFinset
  let V := (active es).toFinset
  let fiber (v : ℕ) := S.filter fun x => x / 8 = v
  have cover (e : Edge) (he : e ∈ (expand n es).2.1) : e.1 ∈ S ∨ e.2 ∈ S := by
    obtain ⟨d, hd, h'⟩ := hdom e he
    have ha : d.1 ∈ S := List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem hd))
    have hb : d.2 ∈ S := List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem hd))
    rcases h' with h' | h' | h' | h'
    · exact .inl (h' ▸ ha)
    · exact .inr (h' ▸ ha)
    · exact .inl (h' ▸ hb)
    · exact .inr (h' ▸ hb)
  have inside (v c : ℕ) (hc : c < 3) (hm : slot v c ∈ S) : slot v c ∈ fiber v :=
    Finset.mem_filter.mpr ⟨hm, by unfold slot; omega⟩
  have two (v : ℕ) (hv : v ∈ V) : 2 ≤ (fiber v).card := by
    have hit (a b : ℕ) (hab : (slot v a, slot v b) ∈ triangle v) :
        slot v a ∈ S ∨ slot v b ∈ S :=
      cover _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, List.mem_toFinset.mp hv, hab⟩))
    apply Finset.one_lt_card.mpr
    by_cases h₀ : slot v 0 ∈ S
    · refine ⟨_, inside v 0 (by decide) h₀, ?_⟩
      rcases hit 1 2 (by simp [triangle]) with h₁ | h₂
      · exact ⟨_, inside v 1 (by decide) h₁, by simp [slot]⟩
      · exact ⟨_, inside v 2 (by decide) h₂, by simp [slot]⟩
    · exact ⟨_, inside v 1 (by decide) ((hit 0 1 (by simp [triangle])).resolve_left h₀),
        _, inside v 2 (by decide) ((hit 0 2 (by simp [triangle])).resolve_left h₀), by simp [slot]⟩
  have missing (v : ℕ) : ∃ c : Fin 3, v ∈ active es → slot v c ∉ S := by
    by_cases hv : v ∈ active es
    · by_contra! hm
      have three : 2 < (fiber v).card := Finset.two_lt_card_iff.mpr
        ⟨_, _, _, inside v 0 (by decide) (hm 0).2, inside v 1 (by decide) (hm 1).2,
          inside v 2 (by decide) (hm 2).2, by simp [slot], by simp [slot], by simp [slot]⟩
      have strict : (∑ _ ∈ V, 2) < ∑ w ∈ V, (fiber w).card :=
        Finset.sum_lt_sum two ⟨v, List.mem_toFinset.mpr hv, three⟩
      unfold fiber at strict
      rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_const, smul_eq_mul] at strict
      have hV : V.card = (active es).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
      have hS : S.card ≤ D.length + D.length := by
        simpa only [List.length_append, List.length_map] using
          (D.map Prod.fst ++ D.map Prod.snd).toFinset_card_le
      have := Finset.card_filter_le S (fun x => x / 8 ∈ V)
      omega
    · exact ⟨0, fun h' => (hv h').elim⟩
  choose f hf using missing
  refine ⟨f, fun e he heq => ?_⟩
  obtain ⟨hu, hv⟩ := active_ends he
  have hm : link e (f e.1) ∈ links e := by
    have hc : (f e.1).val = 0 ∨ (f e.1).val = 1 ∨ (f e.1).val = 2 := by omega
    rcases hc with h' | h' | h' <;> simp [links, h']
  have hh := cover _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hm⟩))
  exact hf _ hv (heq ▸ hh.resolve_left (hf _ hu))

/-! ### A framed list pass with access to the unread suffix

The input field is nested four frames deep, giving sixteen bits of space per unread
bit. Thus emitting up to 32 bits per payload bit costs only constant *additional*
space per step. This is the growth condition for `IsPolyTime.iterate`.
-/

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private abbrev Bits := List Bool

private def state (xs out : Bits) : Bits :=
  delimit (delimit (delimit (delimit xs))) ++ out

private def unread (s : Bits) := firstFrame (firstFrame (firstFrame (firstFrame s)))

private theorem unread_state (xs out : Bits) : unread (state xs out) = xs := by
  have h (p : Bits) : firstFrame (delimit p) = p := by simpa using firstFrame_delimit p []
  simp only [state, unread, firstFrame_delimit, h]

private def advance (emit : Bits → Bits → Bits) (s : Bits) : Bits :=
  let xs := unread s
  if xs.isEmpty then s else
    state (afterFrame xs) (afterFrame s ++ emit (firstFrame xs) (afterFrame xs))

private def pass (emit : Bits → Bits → Bits) (xs : Bits) : Bits :=
  let s := state xs []
  afterFrame ((advance emit)^[(bitEncode s).length + 1] s)

private theorem polyPass {emit : Bits → Bits → Bits}
    (hp : IsPolyTime fun s => emit (firstFrame s) (afterFrame s))
    (hb : ∀ a r, (emit a r).length ≤ 32 * a.length + 100) : IsPolyTime (pass emit) := by
  have hi : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hs {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun s => state (f s) (g s)) :=
    polyPack (((hf.comp polyDelimit).comp polyDelimit).comp polyDelimit) hg
  have hu : IsPolyTime unread :=
    ((polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame).comp polyFirstFrame
  have hstep : IsPolyTime (advance emit) :=
    polyIte (hu.comp polyIsEmpty) hi
      (hs (hu.comp polyAfterFrame) (polyAppend polyAfterFrame (hu.comp hp)))
  have growth (s : Bits) : (bitEncode (advance emit s)).length ≤ (bitEncode s).length + 345 := by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h₀ := length_frames s
    have h₁ := length_frames (firstFrame s)
    have h₂ := length_frames (firstFrame (firstFrame s))
    have h₃ := length_frames (firstFrame (firstFrame (firstFrame s)))
    have h₄ := length_frames (unread s)
    have h₅ := hb (firstFrame (unread s)) (afterFrame (unread s))
    have hspace : 16 * (unread s).length + (afterFrame s).length ≤ s.length := by
      unfold unread
      omega
    cases he : (unread s).isEmpty <;>
      simp only [advance, he, Bool.false_eq_true, ite_false, ite_true, state,
        List.length_append, length_delimit] <;> omega
  exact ((hs hi (polyConst [])).comp (hstep.iterate 345 growth)).comp polyAfterFrame

private theorem pass_encode {α : Type} [BitstringEncoding α] (emit : Bits → Bits → Bits)
    (F : List α → Bits) (hn : F [] = [])
    (hc : ∀ a l, F (a :: l) = emit (bitEncode a) (bitEncode l) ++ F l) (l : List α) :
    pass emit (bitEncode l) = F l := by
  have run (xs : List α) (k : ℕ) (out : Bits) (hk : xs.length ≤ k) :
      (advance emit)^[k] (state (bitEncode xs) out) = state [] (out ++ F xs) := by
    induction xs generalizing k out with
    | nil =>
      have he : advance emit (state [] out) = state [] out := by
        simp only [advance, unread_state, List.isEmpty_nil, ite_true]
      rw [hn, List.append_nil]
      exact Function.iterate_fixed he k
    | cons a xs ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        have hne : (bitEncode (a :: xs)).isEmpty = false := by
          rw [bitEncode_cons]
          cases bitEncode a <;> rfl
        rw [Function.iterate_succ_apply]
        simp only [advance, unread_state, hne, Bool.false_eq_true, ite_false]
        have hout : afterFrame (state (bitEncode (a :: xs)) out) = out := afterFrame_delimit _ _
        rw [hout, bitEncode_cons, afterFrame_delimit, firstFrame_delimit,
          ih k _ (by simpa using hk), hc, List.append_assoc]
  have hlen := length_le_length_flatten_delimit (l.map bitEncode)
  rw [List.length_map] at hlen
  change l.length ≤ (bitEncode l).length at hlen
  unfold pass
  dsimp only
  rw [run, List.nil_append]
  · exact afterFrame_delimit _ _
  · rw [length_bitEncode_bits]
    simp only [state, List.length_append, length_delimit]
    omega

private theorem pass_flatMap {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (emit : Bits → Bits) (f : α → List β) (h : ∀ a, emit (bitEncode a) = bitEncode (f a))
    (xs : List α) : pass (fun a _ => emit a) (bitEncode xs) = bitEncode (xs.flatMap f) := by
  apply pass_encode _ (fun l => bitEncode (l.flatMap f)) rfl
  intro a l
  rw [List.flatMap_cons, h, bitEncode_eq_flatMap, List.flatMap_append,
    ← bitEncode_eq_flatMap, ← bitEncode_eq_flatMap]

/-! ### Reading the active vertices and counting them -/

private def endpoints (p : Bits) := delimit (firstFrame p) ++ delimit (afterFrame p)

private def uniqueHead (a r : Bits) :=
  if anyF (fun x y => decide (decodeNat x = decodeNat y)) a r then [] else delimit a

private def vertices : Bits → Bits := pass uniqueHead ∘ pass (fun p _ => endpoints p)

private theorem polyVertices : IsPolyTime vertices := by
  have h₁ : IsPolyTime (pass fun p _ => endpoints p) := by
    refine polyPass (emit := fun p _ => endpoints p) ?_ ?_
    · exact polyFirstFrame.comp (polyPack polyFirstFrame (polyAfterFrame.comp polyDelimit))
    intro p r
    have := length_frames p
    simp only [endpoints, List.length_append, length_delimit]
    omega
  have h₂ : IsPolyTime (pass uniqueHead) := by
    refine polyPass (emit := uniqueHead) ?_ ?_
    · have he := polyAnyF (P := fun x y => decide (decodeNat x = decodeNat y))
        (polyNatEq polyFirstFrame polyAfterFrame) polyFirstFrame polyAfterFrame
      exact polyIte he (polyConst []) (polyFirstFrame.comp polyDelimit)
    intro a r
    unfold uniqueHead
    split <;> simp only [List.length_nil, length_delimit] <;> omega
  exact h₁.comp h₂

private theorem vertices_encode (es : List Edge) :
    vertices (bitEncode es) = bitEncode (active es) := by
  have he (e : Edge) : endpoints (bitEncode e) = bitEncode (ends e) := by
    change endpoints (delimit (bitEncode e.1) ++ bitEncode e.2) = _
    simp only [endpoints, firstFrame_delimit, afterFrame_delimit, ends, bitEncode_cons]
    rw [show bitEncode ([] : List ℕ) = [] from rfl, List.append_nil]
  rw [vertices, Function.comp_apply, pass_flatMap endpoints ends he]
  apply pass_encode _ (fun l : List ℕ => bitEncode l.dedup) rfl
  intro a l
  have ha : anyF (fun x y => decide (decodeNat x = decodeNat y)) (bitEncode a) (bitEncode l) =
      l.any (fun y => decide (a = y)) := by
    apply anyF_decode (bitDecode_bitEncode l)
    intro b n hn
    change some (decodeNat b) = some n at hn
    simp [BinaryNatEncoding.bitEncode_nat, Option.some.inj hn]
  rw [uniqueHead, ha, List.dedup_cons]
  by_cases h : a ∈ l <;> simp [h, bitEncode_cons]

-- Feed one counter symbol per frame mark to the unframed unary-to-binary emitter.
private theorem polyCount : IsPolyTime (fun s : Bits => encodeNat (marks [true] s).length) := by
  have h : IsPolyTime (fun x : Bits => encodeNat x.length) := by
    apply Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := .A) (cO := .O)
      (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
      _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
    intro x
    obtain ⟨w, U, hr, ho, -⟩ := UnaryNat.run_raw x.length [] false
      (Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U))
      (by simp [TM2Program.cnt]) (by simp) (by simp) (by simp) (by simp)
    refine ⟨w, U, ?_, ?_⟩
    · simpa [UnaryNat.component] using hr
    · change U .O = List.map id (encodeNat x.length)
      simpa using ho
  exact (polyBlocks _ _ _).comp h

private theorem count_encode (vs : List ℕ) :
    encodeNat (marks [true] (bitEncode vs)).length = bitEncode vs.length := by
  change encodeNat (marks [true] ((vs.map bitEncode).map delimit).flatten).length = _
  rw [marks_frames, List.length_map, BinaryNatEncoding.bitEncode_nat]
  simp

/-! ### Emitting triangles and links -/

private def tag₀ (x : Bits) := [false, false, true] ++ x
private def tag₁ (x : Bits) := [true, false, true] ++ x
private def tag₂ (x : Bits) := [false, true, true] ++ x

private theorem tag₀_encode (v : ℕ) : tag₀ (bitEncode v) = bitEncode (slot v 0) := by
  rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat,
    show slot v 0 = 2 * (2 * (2 * v + 1)) by unfold slot; omega,
    Emit3.encodeNat_bit0 _ (by omega), Emit3.encodeNat_bit0 _ (by omega), Emit3.encodeNat_bit1]
  rfl

private theorem tag₁_encode (v : ℕ) : tag₁ (bitEncode v) = bitEncode (slot v 1) := by
  rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat,
    show slot v 1 = 2 * (2 * (2 * v + 1)) + 1 by unfold slot; omega,
    Emit3.encodeNat_bit1, Emit3.encodeNat_bit0 _ (by omega), Emit3.encodeNat_bit1]
  rfl

private theorem tag₂_encode (v : ℕ) : tag₂ (bitEncode v) = bitEncode (slot v 2) := by
  rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat,
    show slot v 2 = 2 * (2 * (2 * v + 1) + 1) by unfold slot; omega,
    Emit3.encodeNat_bit0 _ (by omega), Emit3.encodeNat_bit1, Emit3.encodeNat_bit1]
  rfl

private def edgeCode (a b : Bits) := delimit (delimit a ++ b)

private def triCode (x : Bits) :=
  edgeCode (tag₀ x) (tag₁ x) ++ edgeCode (tag₀ x) (tag₂ x) ++ edgeCode (tag₁ x) (tag₂ x)

private def linkCode (p : Bits) :=
  let x := firstFrame p
  let y := afterFrame p
  edgeCode (tag₀ x) (tag₀ y) ++ edgeCode (tag₁ x) (tag₁ y) ++ edgeCode (tag₂ x) (tag₂ y)

private theorem triCode_encode (v : ℕ) : triCode (bitEncode v) = bitEncode (triangle v) := by
  simp only [triCode, tag₀_encode, tag₁_encode, tag₂_encode, List.append_assoc, triangle,
    bitEncode_cons, show bitEncode ([] : List Edge) = [] from rfl, List.append_nil]
  rfl

private theorem linkCode_encode (e : Edge) : linkCode (bitEncode e) = bitEncode (links e) := by
  change linkCode (delimit (bitEncode e.1) ++ bitEncode e.2) = _
  simp only [linkCode, firstFrame_delimit, afterFrame_delimit, tag₀_encode, tag₁_encode,
    tag₂_encode, List.append_assoc, links, bitEncode_cons,
    show bitEncode ([] : List Edge) = [] from rfl, List.append_nil]
  rfl

private theorem polyEdge {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => edgeCode (a s) (b s)) := (polyPack ha hb).comp polyDelimit

private def convertGraph (s : Bits) : Bits :=
  let es := firstFrame (afterFrame s)
  let vs := vertices es
  delimit (tag₀ (firstFrame s)) ++ (delimit (pass (fun a _ => triCode a) vs ++
    pass (fun p _ => linkCode p) es) ++ encodeNat (marks [true] vs).length)

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have h₀ {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (fun s => tag₀ (f s)) :=
    polyAppend (polyConst _) hf
  have h₁ {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (fun s => tag₁ (f s)) :=
    polyAppend (polyConst _) hf
  have h₂ {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (fun s => tag₂ (f s)) :=
    polyAppend (polyConst _) hf
  have ht : IsPolyTime (pass fun a _ => triCode a) := by
    refine polyPass (emit := fun a _ => triCode a) ?_ ?_
    · have a := h₀ polyFirstFrame
      have b := h₁ polyFirstFrame
      have c := h₂ polyFirstFrame
      exact polyAppend (polyAppend (polyEdge a b) (polyEdge a c)) (polyEdge b c)
    intro a r
    simp only [triCode, edgeCode, tag₀, tag₁, tag₂, List.length_append, length_delimit,
      List.length_cons, List.length_nil]
    omega
  have hl : IsPolyTime (pass fun p _ => linkCode p) := by
    refine polyPass (emit := fun p _ => linkCode p) ?_ ?_
    · have a := polyFirstFrame.comp polyFirstFrame
      have b := polyFirstFrame.comp polyAfterFrame
      exact polyAppend (polyAppend (polyEdge (h₀ a) (h₀ b)) (polyEdge (h₁ a) (h₁ b)))
        (polyEdge (h₂ a) (h₂ b))
    intro p r
    have := length_frames p
    simp only [linkCode, edgeCode, tag₀, tag₁, tag₂, List.length_append, length_delimit,
      List.length_cons, List.length_nil]
    omega
  -- Keep the composition proof abstract in the list passes: their definitions
  -- include a bounded iteration, which need not be evaluated here.
  have assemble {t l v : Bits → Bits} (ht' : IsPolyTime t) (hl' : IsPolyTime l)
      (hv' : IsPolyTime v) : IsPolyTime (fun s =>
        let es := firstFrame (afterFrame s)
        let vs := v es
        delimit (tag₀ (firstFrame s)) ++ (delimit (t vs ++ l es) ++
          encodeNat (marks [true] vs).length)) := by
    have he := polyAfterFrame.comp polyFirstFrame
    have hv := he.comp hv'
    exact polyPack (h₀ polyFirstFrame)
      (polyPack (polyAppend (hv.comp ht') (he.comp hl')) (hv.comp polyCount))
  exact assemble ht hl polyVertices

private theorem convertGraph_encode (n : ℕ) (es : List Edge) :
    convertGraph (bitEncode (n, es, (3 : ℕ))) = bitEncode (expand n es) := by
  change convertGraph (delimit (bitEncode n) ++ (delimit (bitEncode es) ++ bitEncode (3 : ℕ))) =
    delimit (bitEncode (slot n 0)) ++ (delimit (bitEncode ((active es).flatMap triangle ++
      es.flatMap links)) ++ bitEncode (active es).length)
  simp only [convertGraph, firstFrame_delimit, afterFrame_delimit, vertices_encode, tag₀_encode,
    pass_flatMap triCode triangle triCode_encode, pass_flatMap linkCode links linkCode_encode,
    count_encode]
  rw [bitEncode_eq_flatMap (_ ++ _), List.flatMap_append, ← bitEncode_eq_flatMap,
    ← bitEncode_eq_flatMap]

open GraphColoring.Hardness GraphColoring.Transducer

private theorem convertGraph_correct {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    edgeDominatingSetDec (convertGraph (convF (encodeE n es))) = col3Dec (encodeE n es) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw := wellFormed_target hb'
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  rw [convF_encodeE, target, convertGraph_encode]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, ← colorable_target_iff hb]
  simp only [edgeDominatingSetDec, bitDecode_bitEncode, decide_eq_true_eq]
  change WellFormed (expand _ _) ∧ EdgeDominatingSetFeasible (expand _ _) ↔
    _ ∧ (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3
  rw [colorable_iff_exists_colProper hg]
  exact ⟨fun h => ⟨hb', coloring_of_feasible h.2⟩, fun ⟨_, _, hf⟩ =>
    ⟨expand_wellFormed hw, feasible_of_coloring _ hf⟩⟩

/-- **SAT reduces to EDGE DOMINATING SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), EDGE DOMINATING SET; M. Yannakakis and F. Gavril, "Edge dominating sets in
graphs" (1980). -/
public theorem satDec_polyManyOneRed_edgeDominatingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec edgeDominatingSetDec := by
  refine ⟨convertGraph ∘ convF ∘ reduceCol,
    (isPolyTime_reduceCol.comp isPolyTime_convF).comp polyConvertGraph, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply]
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  rw [he, convertGraph_correct hb]

end MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet
