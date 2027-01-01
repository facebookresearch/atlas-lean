/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KPlumberDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# KPLUMBER belongs to NP

The certificate lists the **rotated tiles**, grouped by row. A lockstep scan compares the
flattened certificate with the input, trying the four possible turns independently at each
position. Two shifted scans compare facing sides. Padding with blank tiles makes the boundary
conditions part of the same comparisons. The vertical padding is generated from the first row,
not from a possibly very large binary dimension.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KPlumber

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Grid := List (List Tile)
private def blank : Tile := (false, false, false, false)

private def Fits (a b : Tile) : Prop := ∃ k, ∀ s, tileSide b s = rotatedSide a k s

private def Horizontal (row : List Tile) : Prop :=
  List.Forall₂ (fun a b => a.2.1 = b.2.2.2) (blank :: row) (row ++ [blank])

private def Vertical (g : Grid) (pad : List Tile) : Prop :=
  List.Forall₂ (List.Forall₂ fun a b : Tile => a.2.2.1 = b.1) (pad :: g) (g ++ [pad])

private def Valid (i : KPlumberInstance) (g : Grid) : Prop :=
  0 < i.1 ∧ 0 < i.2.1 ∧ g.length = i.1 ∧
  (∀ row ∈ g, row.length = i.2.1 ∧ Horizontal row) ∧
  Vertical g (List.replicate i.2.1 blank) ∧ List.Forall₂ Fits i.2.2 g.flatten

private lemma paired {α : Type} {R : α → α → Prop} {l r : List α} (z : α) {n : ℕ}
    (hl : l.length = n) (hr : r.length = n) :
    List.Forall₂ R l r ↔ ∀ j < n, R (l.getD j z) (r.getD j z) := by
  constructor
  · intro h j hj
    have ha : j < l.length := by omega
    have hb : j < r.length := by omega
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    exact h.get ha hb
  · intro h
    refine List.forall₂_of_length_eq_of_get (hl.trans hr.symm) fun j ha hb => ?_
    simpa only [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb, List.get_eq_getElem]
      using h j (by omega)

-- An edge is tested at its right endpoint; edge zero and edge n are on the boundary.
private lemma padded {α : Type} (xs : List α) (z : α) (prev next : α → Bool)
    (hp : prev z = false) (hn : next z = false) {n : ℕ} (hl : xs.length = n)
    (p q : ℕ → Bool) (h : ∀ j < n, prev (xs.getD j z) = p j ∧ next (xs.getD j z) = q j) :
    List.Forall₂ (fun a b => next a = prev b) (z :: xs) (xs ++ [z]) ↔
      ∀ j < n, (p j → 0 < j ∧ q (j - 1)) ∧ (q j → j + 1 < n ∧ p (j + 1)) := by
  rw [paired z (n := n + 1) (by simp [hl]) (by simp [hl])]
  have edge (j : ℕ) (hj : j < n + 1) :
      next ((z :: xs).getD j z) = (if 0 < j then q (j - 1) else false) ∧
      prev ((xs ++ [z]).getD j z) = (if j < n then p j else false) := by
    constructor
    · cases j with
      | zero => exact hn
      | succ j => exact (h j (by omega)).2
    · by_cases hj' : j < n
      · rw [List.getD_append _ _ _ _ (by omega), ite_eq_left hj']
        exact (h j hj').1
      · rw [List.getD_append_right _ _ _ _ (by omega), ite_eq_right hj',
          show j - xs.length = 0 by omega]
        exact hp
  have heq : (∀ j < n + 1, next ((z :: xs).getD j z) = prev ((xs ++ [z]).getD j z)) ↔
      ∀ j < n + 1, (0 < j ∧ q (j - 1)) ↔ (j < n ∧ p j) := by
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [(edge j hj).1, (edge j hj).2, Bool.eq_iff_iff]
    split <;> split <;> simp_all only [false_and, true_and, Bool.false_eq_true, iff_self]
  rw [heq]
  constructor
  · intro he j hj
    exact ⟨fun hp' => (he j (by omega)).mpr ⟨hj, hp'⟩,
      fun hq => (he (j + 1) (by omega)).mp ⟨by omega, hq⟩⟩
  · intro hs j hj
    constructor
    · rintro ⟨hpos, ht⟩
      cases j with
      | zero => omega
      | succ j => exact (hs j (by omega)).2 ht
    · rintro ⟨hj', ht⟩
      exact (hs j hj').1 ht

private lemma vertical_iff {g : Grid} {n : ℕ} (hw : ∀ row ∈ g, row.length = n) :
    Vertical g (List.replicate n blank) ↔ ∀ c < n,
      List.Forall₂ (fun a b : List Tile => (a.getD c blank).2.2.1 = (b.getD c blank).1)
        (List.replicate n blank :: g) (g ++ [List.replicate n blank]) := by
  let z := List.replicate n blank
  have hlen : (z :: g).length = (g ++ [z]).length := by simp
  rw [Vertical, List.forall₂_iff_zip]
  constructor
  · rintro ⟨-, h⟩ c hc
    refine List.forall₂_iff_zip.mpr ⟨hlen, fun {a b} hab => ?_⟩
    have ha := (List.of_mem_zip hab).1
    have ha' : a.length = n := by
      rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · exact hw _ ha
    exact (paired blank ha' ((h hab).length_eq.symm.trans ha')).mp (h hab) c hc
  · intro h
    refine ⟨hlen, fun {a b} hab => ?_⟩
    obtain ⟨ha, hb⟩ := List.of_mem_zip hab
    have ha' : a.length = n := by
      rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · exact hw _ ha
    have hb' : b.length = n := by
      rcases List.mem_append.mp hb with hb | hb
      · exact hw _ hb
      · rw [List.mem_singleton.mp hb, List.length_replicate]
    exact (paired blank ha' hb').mpr fun c hc => List.forall₂_zip (h c hc) hab

private lemma closed_iff {i : KPlumberInstance} {g : Grid} {rot : ℕ → ℕ → Fin 4}
    (hl : g.length = i.1) (hw : ∀ row ∈ g, row.length = i.2.1)
    (ht : ∀ r < i.1, ∀ c < i.2.1, ∀ s, tileSide ((g.getD r []).getD c blank) s =
      rotatedSide (tileAt i r c) (rot r c) s) :
    (∀ row ∈ g, Horizontal row) ∧ Vertical g (List.replicate i.2.1 blank) ↔ Solves i rot := by
  let f r c := rotatedSide (tileAt i r c) (rot r c)
  have hh (r : ℕ) (hr : r < i.1) :=
    padded (g.getD r []) blank (·.2.2.2) (·.2.1) rfl rfl
      (hw _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))
      (fun c => f r c 3) (fun c => f r c 1) (fun c hc => ⟨ht r hr c hc 3, ht r hr c hc 1⟩)
  have hv (c : ℕ) (hc : c < i.2.1) :=
    padded g (List.replicate i.2.1 blank) (fun a => (a.getD c blank).1)
      (fun a => (a.getD c blank).2.2.1) (by rw [List.getD_replicate _ hc]; rfl)
      (by rw [List.getD_replicate _ hc]; rfl) hl (fun r => f r c 0) (fun r => f r c 2)
      (by
        intro r hr
        have he : g.getD r (List.replicate i.2.1 blank) = g.getD r [] := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        rw [he]
        exact ⟨ht r hr c hc 0, ht r hr c hc 2⟩)
  rw [vertical_iff hw]
  constructor
  · rintro ⟨h, v⟩ r hr c hc
    have a := (hh r hr).mp (h _ (by rw [List.getD_eq_getElem _ _ (by omega)]
                                    exact List.getElem_mem _)) c hc
    have b := (hv c hc).mp (v c hc) r hr
    exact ⟨b.1, a.2, b.2, a.1⟩
  · intro hs
    constructor
    · intro row hrow
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hrow
      rw [← List.getD_eq_getElem _ [] hr]
      refine (hh r (by omega)).mpr fun c hc => ?_
      have a := hs r (by omega) c hc
      exact ⟨a.2.2.2, a.2.1⟩
    · intro c hc
      refine (hv c hc).mpr fun r hr => ?_
      have a := hs r hr c hc
      exact ⟨a.1, a.2.2.1⟩

private lemma row_major {g : Grid} {n : ℕ} (hw : ∀ row ∈ g, row.length = n) :
    g.flatten.length = g.length * n ∧ ∀ r c, c < n →
      g.flatten.getD (r * n + c) blank = (g.getD r []).getD c blank := by
  induction g with
  | nil => simp
  | cons x g ih =>
    have hx := hw x (by simp)
    obtain ⟨hl, hi⟩ := ih fun row h => hw row (List.mem_cons_of_mem _ h)
    rw [List.flatten_cons]
    constructor
    · simp only [List.length_append, hx, hl, List.length_cons, Nat.succ_mul, Nat.add_comm]
    · intro r c hc
      cases r with
      | zero => rw [Nat.zero_mul, Nat.zero_add, List.getD_append _ _ _ _ (by omega)]; rfl
      | succ r =>
        rw [Nat.succ_mul, List.getD_append_right _ _ _ _ (by omega),
          show r * n + n + c - x.length = r * n + c by omega, hi r c hc]
        rfl

private lemma valid_sound {i : KPlumberInstance} {g : Grid} (h : Valid i g) :
    WellFormed i ∧ KPlumberFeasible i := by
  obtain ⟨hm, hn, hl, hw, hv, ht⟩ := h
  have width := fun row hrow => (hw row hrow).1
  obtain ⟨hlen, he⟩ := row_major width
  rw [hl] at hlen
  have hfit : ∀ r < i.1, ∀ c < i.2.1, Fits (tileAt i r c) ((g.getD r []).getD c blank) := by
    intro r hr c hc
    have hj : r * i.2.1 + c < i.1 * i.2.1 := calc
      _ < (r + 1) * i.2.1 := by rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hr
    rw [← he r c hc]
    exact (paired blank (ht.length_eq.trans hlen) hlen).mp ht _ hj
  unfold Fits at hfit
  choose! rot hrot using hfit
  exact ⟨⟨hm, hn, ht.length_eq.trans hlen⟩, rot,
    (closed_iff hl width hrot).mp ⟨fun row hr => (hw row hr).2, hv⟩⟩

private lemma valid_complete {i : KPlumberInstance} (hw : WellFormed i) (hf : KPlumberFeasible i) :
    ∃ g, Valid i g := by
  obtain ⟨hm, hn, hlen⟩ := hw
  obtain ⟨rot, hs⟩ := hf
  let f r c := rotatedSide (tileAt i r c) (rot r c)
  let g : Grid := List.ofFn fun r : Fin i.1 => List.ofFn fun c : Fin i.2.1 =>
    (f r c 0, f r c 1, f r c 2, f r c 3)
  have hl : g.length = i.1 := List.length_ofFn
  have width : ∀ row ∈ g, row.length = i.2.1 := by simp [g]
  have ht : ∀ r < i.1, ∀ c < i.2.1, ∀ s, tileSide ((g.getD r []).getD c blank) s = f r c s := by
    intro r hr c hc s
    rw [List.getD_eq_getElem g _ (by omega), List.getD_eq_getElem _ _ (by simpa [g] using hc)]
    simp only [g, List.getElem_ofFn]
    fin_cases s <;> rfl
  obtain ⟨hh, hv⟩ := (closed_iff hl width ht).mpr hs
  refine ⟨g, hm, hn, hl, fun row hr => ⟨width row hr, hh row hr⟩, hv, ?_⟩
  obtain ⟨hg, he⟩ := row_major width
  rw [hl] at hg
  refine (paired blank hlen hg).mpr fun j hj => ?_
  have hr : j / i.2.1 < i.1 := (Nat.div_lt_iff_lt_mul hn).mpr hj
  have hc := Nat.mod_lt j hn
  have hj' : j / i.2.1 * i.2.1 + j % i.2.1 = j := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [← hj', he _ _ hc]
  exact ⟨rot _ _, ht _ hr _ hc⟩

/-! ### Reading the certificate on raw bit strings -/

private abbrev Bits := List Bool

-- Tile codes are unique. In contrast, the two dimensions need not be canonically encoded.
private def UniqueCode (α : Type) [BitstringEncoding α] : Prop :=
  ∀ {x : Bits} {a : α}, bitDecode x = some a → x = bitEncode a

private lemma unique_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (ha : UniqueCode α) (hb : UniqueCode β) : UniqueCode (α × β) := by
  rintro x ⟨a, b⟩ h
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
  rw [ha hp, hb hr]
  rfl

private lemma unique_tile : UniqueCode Tile :=
  unique_prod bool_eq_of_decode (unique_prod bool_eq_of_decode
    (unique_prod bool_eq_of_decode bool_eq_of_decode))

private lemma unique_list {α : Type} [BitstringEncoding α] (ha : UniqueCode α) :
    UniqueCode (List α) := by
  intro x as h
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have he : bs = as.map bitEncode := by
    have hrel := List.mapM_eq_some_iff_forall₂.mp hm
    clear h hb hm
    induction hrel with
    | nil => rfl
    | cons hd _ ih => rw [List.map_cons, ha hd, ih]
  rw [blocks_decode_sound hb, he]
  rfl

private def readTile (x : Bits) : Tile :=
  ((firstFrame x).headD false, (firstFrame (afterFrame x)).headD false,
    (firstFrame (afterFrame (afterFrame x))).headD false,
    (afterFrame (afterFrame (afterFrame x))).headD false)

private def fitsB (_ x y : Bits) : Bool :=
  (List.finRange 4).any fun k => (List.finRange 4).all fun s =>
    tileSide (readTile y) s == rotatedSide (readTile x) k s

private def across (_ x y : Bits) : Bool := (readTile x).2.1 == (readTile y).2.2.2
private def down (_ x y : Bits) : Bool := (readTile x).2.2.1 == (readTile y).1
private def rows (_ x y : Bits) : Bool := all2 down [] x y

private def shifted (P : Bits → Bits → Bits → Bool) (z x : Bits) : Bool :=
  all2 P [] (delimit z ++ x) (x ++ delimit z)

private def rowB (w x : Bits) : Bool :=
  frameCountEq w x && shifted across (bitEncode blank) x

private def padRow (g : Bits) : Bits := marks (delimit (bitEncode blank)) (firstFrame g)

private def check (x g : Bits) : Bool :=
  !(firstFrame x).isEmpty && !(firstFrame (afterFrame x)).isEmpty &&
  frameCountEq (firstFrame x) g && allF rowB (firstFrame (afterFrame x)) g &&
  shifted rows (padRow g) g && all2 fitsB [] (afterFrame (afterFrame x)) (unframeBits g)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := KPlumberInstance) q.1).isSome && (bitDecode (α := Grid) q.2).isSome &&
    check q.1 q.2

private lemma lockstep {α : Type} [BitstringEncoding α] (ha : UniqueCode α)
    (P : Bits → Bits → Bits → Bool) (R : α → α → Prop)
    (h : ∀ a b, P [] (bitEncode a) (bitEncode b) ↔ R a b) (l r : List α) :
    all2 P [] (bitEncode l) (bitEncode r) ↔ List.Forall₂ R l r := by
  classical
  rw [all2_decode (bitDecode_bitEncode l) (bitDecode_bitEncode r)
    (Q := fun a b => decide (R a b)) (by
      intro x y a b hx hy
      rw [ha hx, ha hy, Bool.eq_iff_iff, decide_eq_true_eq, h])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall,
    List.forall₂_iff_zip]

private lemma shifted_iff {α : Type} [BitstringEncoding α] (ha : UniqueCode α)
    (P : Bits → Bits → Bits → Bool) (R : α → α → Prop)
    (h : ∀ a b, P [] (bitEncode a) (bitEncode b) ↔ R a b) (z : α) (l : List α) :
    shifted P (bitEncode z) (bitEncode l) ↔ List.Forall₂ R (z :: l) (l ++ [z]) := by
  rw [← lockstep ha P R h]
  have he : bitEncode (l ++ [z]) = bitEncode l ++ delimit (bitEncode z) := by
    change (((l ++ [z]).map bitEncode).map delimit).flatten =
      ((l.map bitEncode).map delimit).flatten ++ _
    simp
  rw [he]
  rfl

private lemma rowB_iff (w : Bits) (r : List Tile) :
    rowB w (bitEncode r) ↔ r.length = decodeNat w ∧ Horizontal r := by
  rw [rowB, Bool.and_eq_true, frameCountEq_decode (bitDecode_bitEncode r), decide_eq_true_eq]
  exact and_congr_right fun _ => shifted_iff unique_tile across
    (fun a b => a.2.1 = b.2.2.2) (fun _ _ => beq_iff_eq) blank r

private lemma padRow_eq {g : Grid} {n : ℕ} (hg : 0 < g.length)
    (hw : ∀ row ∈ g, row.length = n) :
    padRow (bitEncode g) = bitEncode (List.replicate n blank) := by
  cases g with
  | nil => simp at hg
  | cons r g =>
    change marks _ (firstFrame (delimit (bitEncode r) ++ bitEncode g)) = _
    rw [firstFrame_delimit]
    change marks _ ((r.map bitEncode).map delimit).flatten =
      (((List.replicate n blank).map bitEncode).map delimit).flatten
    rw [marks_frames, List.length_map, hw r (by simp), List.map_replicate, List.map_replicate]

private lemma flatten_code (g : Grid) : unframeBits (bitEncode g) = bitEncode g.flatten := by
  induction g with
  | nil => change unframeBits [] = []; simp [unframeBits]
  | cons r g ih =>
    change unframeBits (delimit (bitEncode r) ++ bitEncode g) = _
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    change _ = ((((r :: g).flatten).map bitEncode).map delimit).flatten
    simp only [List.flatten_cons, List.map_append, List.flatten_append, List.nil_append]
    change _ = bitEncode r ++ bitEncode g.flatten
    simp

private lemma fitsB_iff (a b : Tile) : fitsB [] (bitEncode a) (bitEncode b) ↔ Fits a b := by
  have read (t : Tile) : readTile (bitEncode t) = t := by
    obtain ⟨n, e, s, w⟩ := t
    change readTile (delimit [n] ++ (delimit [e] ++ (delimit [s] ++ [w]))) = _
    simp [readTile]
  simp [fitsB, Fits, read]

private lemma check_iff {x : Bits} {i : KPlumberInstance} (hx : bitDecode x = some i) (g : Grid) :
    check x (bitEncode g) ↔ Valid i g := by
  obtain ⟨m, n, ts⟩ := i
  obtain ⟨hm, hrest⟩ := decode_pair_fields hx
  obtain ⟨hn, ht⟩ := decode_pair_fields hrest
  have em : decodeNat (firstFrame x) = m := Option.some.inj hm
  have en : decodeNat (firstFrame (afterFrame x)) = n := Option.some.inj hn
  have pos (b : Bits) : (!b.isEmpty) = true ↔ 0 < decodeNat b := by
    rw [Nat.pos_iff_ne_zero, Ne, decodeNat_eq_zero_iff]
    cases b <;> simp
  have hr (w : Bits) : allF rowB w (bitEncode g) = g.all (fun row => rowB w (bitEncode row)) :=
    allF_decode (bitDecode_bitEncode g) fun _ _ h => by rw [unique_list unique_tile h]
  have hv (z : List Tile) : shifted rows (bitEncode z) (bitEncode g) ↔ Vertical g z :=
    shifted_iff (unique_list unique_tile) rows (List.Forall₂ fun a b : Tile => a.2.2.1 = b.1)
      (lockstep unique_tile down _ (fun _ _ => beq_iff_eq)) z g
  simp only [check, Bool.and_eq_true, pos, frameCountEq_decode (bitDecode_bitEncode g),
    decide_eq_true_eq, hr, List.all_eq_true, rowB_iff, em, en, unique_list unique_tile ht,
    flatten_code, lockstep unique_tile fitsB Fits fitsB_iff, and_assoc, Valid]
  refine and_congr_right fun hm' => and_congr_right fun _ => and_congr_right fun hl =>
    and_congr_right fun hw => ?_
  rw [padRow_eq (by omega) (fun row hrow => (hw row hrow).1), hv]

/-! ### Cost of the verifier -/

private lemma polySide {x : Bits → Bits} (hx : IsPolyTime x) (s : Fin 4) :
    IsPolyTime fun b => tileSide (readTile (x b)) s := by
  have h := hx.comp polyAfterFrame
  have h' := h.comp polyAfterFrame
  fin_cases s
  · exact polyHead (hx.comp polyFirstFrame)
  · exact polyHead (h.comp polyFirstFrame)
  · exact polyHead (h'.comp polyFirstFrame)
  · exact polyHead (h'.comp polyAfterFrame)

private lemma polyFits {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun b => fitsB [] (x b) (y b) := by
  have one (k : Fin 4) (l : List (Fin 4)) : IsPolyTime fun b => l.all fun s =>
      tileSide (readTile (y b)) s == rotatedSide (readTile (x b)) k s := by
    induction l with
    | nil => exact combine (fun _ _ => true) polyIsEmpty polyIsEmpty
    | cons s l ih =>
      simp only [List.all_cons]
      exact combine Bool.and (combine (· == ·) (polySide hy s) (polySide hx (s - k))) ih
  unfold fitsB
  generalize List.finRange 4 = ks at *
  have many (l : List (Fin 4)) : IsPolyTime fun b => l.any fun k => ks.all fun s =>
      tileSide (readTile (y b)) s == rotatedSide (readTile (x b)) k s := by
    induction l with
    | nil => exact combine (fun _ _ => false) polyIsEmpty polyIsEmpty
    | cons k l ih =>
      simp only [List.any_cons]
      exact combine Bool.or (one k ks) ih
  exact many ks

private lemma polyShifted {P : Bits → Bits → Bits → Bool}
    (hp : IsPolyTime fun b => P (firstFrame b) (firstFrame (afterFrame b))
      (afterFrame (afterFrame b))) {z x : Bits → Bits} (hz : IsPolyTime z) (hx : IsPolyTime x) :
    IsPolyTime fun b => shifted P (z b) (x b) :=
  polyAll2 hp (polyConst []) (polyPack hz hx) (polyAppend hx (hz.comp polyDelimit))

private lemma polyCheck {x g : Bits → Bits} (hx : IsPolyTime x) (hg : IsPolyTime g) :
    IsPolyTime fun b => check (x b) (g b) := by
  have a := polyAfterFrame.comp polyFirstFrame
  have b := polyAfterFrame.comp polyAfterFrame
  have hrow : IsPolyTime fun u => rowB (firstFrame u) (afterFrame u) :=
    combine Bool.and (polyFrameCountEq polyFirstFrame polyAfterFrame)
      (polyShifted (P := across) (combine (· == ·) (polySide a 1) (polySide b 3))
        (polyConst (bitEncode blank)) polyAfterFrame)
  have hrows : IsPolyTime fun u => rows (firstFrame u) (firstFrame (afterFrame u))
      (afterFrame (afterFrame u)) :=
    polyAll2 (P := down) (combine (· == ·) (polySide a 2) (polySide b 0)) (polyConst []) a b
  have hz : IsPolyTime padRow := polyFirstFrame.comp (polyBlocks _ _ _)
  have hflat : IsPolyTime unframeBits := polyBlocks _ _ _
  have hdim := hx.comp polyFirstFrame
  have hwd := hx.comp a
  have hshape := combine Bool.and (polyNotB (hdim.comp polyIsEmpty))
    (polyNotB (hwd.comp polyIsEmpty))
  have hsize := combine Bool.and hshape (polyFrameCountEq hdim hg)
  have hor := combine Bool.and hsize (polyAllF hrow hwd hg)
  have hver := combine Bool.and hor (polyShifted hrows (hg.comp hz) hg)
  exact combine Bool.and hver
    (polyAll2 (P := fitsB) (polyFits a b) (polyConst []) (hx.comp b) (hg.comp hflat))

private lemma polyVerify : IsPolyTime verify := by
  have ht : PolyDecodable Tile := polyDecodable_prod polyDecodable_bool
    (polyDecodable_prod polyDecodable_bool
      (polyDecodable_prod polyDecodable_bool polyDecodable_bool))
  have hr := polyDecodable_list ht
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat hr)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have g := polyAfterFrame.comp hu
  have decode := combine Bool.and (hi _ x) (polyDecodable_list hr _ g)
  refine polyFromRaw (combine Bool.and decode (polyCheck x g)) ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

-- Each tile uses ten bits, hence twenty-one as a frame. Framing the rows doubles
-- that cost and adds a single terminator per row.
private lemma grid_length (g : Grid) :
    (bitEncode g).length = 42 * g.flatten.length + g.length := by
  have row_length (r : List Tile) : (bitEncode r).length = 21 * r.length := by
    induction r with
    | nil => rfl
    | cons t r ih =>
      change (delimit (bitEncode t) ++ bitEncode r).length = _
      rw [List.length_append, length_delimit, show (bitEncode t).length = 10 from rfl,
        ih, List.length_cons]
      omega
  induction g with
  | nil => rfl
  | cons r g ih =>
    change (delimit (bitEncode r) ++ bitEncode g).length = _
    rw [List.length_append, length_delimit, row_length, ih, List.flatten_cons, List.length_append,
      List.length_cons]
    omega

private lemma short {x : Bits} {i : KPlumberInstance} {g : Grid}
    (hx : bitDecode x = some i) (h : Valid i g) : (bitEncode g).length ≤ 43 * x.length := by
  obtain ⟨m, n, ts⟩ := i
  obtain ⟨-, hn, hl, hw, -, ht⟩ := h
  dsimp only at hn hl hw ht
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
  have hts := decoded_snd_list_length_le hr
  have hm := Nat.le_mul_of_pos_right m hn
  have he := (row_major fun row hrow => (hw row hrow).1).1
  rw [hl] at he
  have htm := ht.length_eq.trans he
  rw [grid_length, ← ht.length_eq, hl, List.length_append]
  omega

/-- **KPLUMBER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem kPlumber_mem_NP :
    kPlumberDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 43 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := KPlumberInstance) x with
  | none => simp [kPlumberDec, hx, verify]
  | some i =>
    simp only [kPlumberDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨g, hg⟩ := valid_complete hw hf
      exact ⟨bitEncode g, by simpa using short hx hg, by simp [verify, hx, check_iff hx, hg]⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨-, hd⟩, hc⟩ := hv
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hd
      rw [unique_list (unique_list unique_tile) hg] at hc
      exact valid_sound ((check_iff hx g).mp hc)

end MetaMathlibExt.Complexity.NPComplete.KPlumber
