/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TimetableDesignThreePeriodsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Sort

/-!
# TIMETABLE DESIGN with three work periods belongs to NP

A certificate gives two lists of indices and a matrix. Each cell gives the single period in
which the craftsman works on the task, or a number at least three for no work. The verifier
checks the requirements and availability cell by cell and compares the period with the other
entries in the same row and column. Missing entries default to zero, so even a ragged matrix
specifies a total candidate timetable.

The index lists must enumerate the craftsmen and tasks in increasing order. This lets the
verifier loop over frames rather than up to a possibly enormous binary number on malformed
inputs. On well-formed inputs the two availability lists bound both dimensions, even when one
of them is zero.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TimetableDesignThreePeriods

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open TimetableDesign
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MaximumLeafSpanningTree (ascending ascending_iff natLtRaw length_encode_list_le)

private abbrev Table := List (List ℕ)
private abbrev Certificate := List ℕ × List ℕ × Table

/-- The entry in row `c`, column `t`, with zero as the default. -/
private def entry (W : Table) (c t : ℕ) : ℕ := (W.getD c []).getD t 0

/-- A working cell requires one period, available to the craftsman and not used elsewhere
in the same row or column. Tasks are always available on a restricted instance. -/
private def Valid (i : TimetableDesignInstance) (W : Table) : Prop :=
  ∀ c < i.2.1, ∀ t < i.2.2.1,
    if entry W c t < 3 then
      entry i.2.2.2.2.2 c t = 1 ∧ entry W c t ∈ i.2.2.2.1.getD c [] ∧
      (∀ u < i.2.2.1, entry W c t = entry W c u → t = u) ∧
      (∀ d < i.2.1, entry W c t = entry W d t → c = d)
    else entry i.2.2.2.2.2 c t = 0

private theorem sound {i : TimetableDesignInstance} {W : Table}
    (hw : RestrictedWellFormed i) (hv : Valid i W) : TimetableDesignFeasible i := by
  obtain ⟨⟨_, _, hT, _⟩, hH, ht, _⟩ := hw
  have work (c : Fin i.2.1) (t : Fin i.2.2.1) (h : Fin i.1) (e : entry W c t = h) :=
    (ite_eq_left (show entry W c t < 3 by rw [e, ← hH]; exact h.isLt)).mp
      (hv c c.isLt t t.isLt)
  refine ⟨fun c t h => decide (entry W c t = h.val), ?_, ?_, ?_, ?_⟩
  · intro c t h he
    have e := of_decide_eq_true he
    have hlt : t.val < i.2.2.2.2.1.length := hT.symm ▸ t.isLt
    rw [List.getD_eq_getElem _ _ hlt]
    exact ⟨e ▸ (work c t h e).2.1, ht _ (List.getElem_mem hlt) h h.isLt⟩
  · intro h c t u ht' hu
    have e := of_decide_eq_true ht'
    exact Fin.ext ((work c t h e).2.2.1 u u.isLt (e.trans (of_decide_eq_true hu).symm))
  · intro h t c d hc hd
    have e := of_decide_eq_true hc
    exact Fin.ext ((work c t h e).2.2.2 d d.isLt (e.trans (of_decide_eq_true hd).symm))
  · intro c t
    have hv' := hv c c.isLt t t.isLt
    change _ = entry _ _ _
    split at hv' <;> rename_i h
    · rw [hv'.1, Finset.card_eq_one]
      refine ⟨⟨entry W c t, lt_of_lt_of_eq h hH.symm⟩, ?_⟩
      ext k
      simp [Fin.ext_iff, eq_comm]
    · rw [hv', Finset.card_eq_zero]
      ext k
      have hne : entry W c t ≠ k.val := by have := k.isLt; omega
      simp [hne]

/-- Write a matrix of periods in row order. -/
private def matrix {m n : ℕ} (g : Fin m → Fin n → ℕ) : Table :=
  List.ofFn fun c => List.ofFn (g c)

private theorem entry_matrix {m n : ℕ} (g : Fin m → Fin n → ℕ) (c : Fin m) (t : Fin n) :
    entry (matrix g) c t = g c t := by
  simp [entry, matrix, c.isLt, t.isLt]

private theorem complete {i : TimetableDesignInstance} (hw : RestrictedWellFormed i)
    (hf : TimetableDesignFeasible i) :
    ∃ g : Fin i.2.1 → Fin i.2.2.1 → ℕ, (∀ c t, g c t ≤ 3) ∧ Valid i (matrix g) := by
  classical
  obtain ⟨⟨_, _, _, _, hR, hr⟩, hH, _, h01⟩ := hw
  obtain ⟨f, ha, ht, hc, hcard⟩ := hf
  let S := fun c t => Finset.univ.filter fun h => f c t h = true
  have hcell (c : Fin i.2.1) (t : Fin i.2.2.1) :
      ∃ k ≤ 3, (if k < 3 then entry i.2.2.2.2.2 c t = 1 else entry i.2.2.2.2.2 c t = 0) ∧
        ∀ h : Fin i.1, k = h.val → f c t h = true := by
    have hcl : c.val < i.2.2.2.2.2.length := by rw [hR]; exact c.isLt
    have hm := List.getElem_mem (l := i.2.2.2.2.2) hcl
    have htl : t.val < i.2.2.2.2.2[c.val].length := by rw [hr _ hm]; exact t.isLt
    have hle : entry i.2.2.2.2.2 c t ≤ 1 := by
      rw [entry, List.getD_eq_getElem _ _ hcl, List.getD_eq_getElem _ _ htl]
      exact h01 _ hm _ (List.getElem_mem htl)
    have he : (S c t).card = entry i.2.2.2.2.2 c t := hcard c t
    rcases Nat.eq_zero_or_pos (entry i.2.2.2.2.2 c t) with hz | hp
    · exact ⟨3, le_rfl, by simpa using hz, fun h e => by have := h.isLt; omega⟩
    · obtain ⟨k, hk⟩ := Finset.card_pos.mp (he.symm ▸ hp : 0 < (S c t).card)
      have hlt : k.val < 3 := k.isLt.trans_eq hH
      refine ⟨k, hlt.le, by rw [ite_eq_left hlt]; omega, fun h e => ?_⟩
      rw [← Fin.ext e]
      exact (Finset.mem_filter.mp hk).2
  choose g hg hspec using hcell
  refine ⟨g, hg, ?_⟩
  intro c hcl t htl
  let a : Fin i.2.1 := ⟨c, hcl⟩
  let b : Fin i.2.2.1 := ⟨t, htl⟩
  rw [show entry (matrix g) c t = g a b from entry_matrix g a b]
  have hs := (hspec a b).1
  split <;> rename_i h
  · let k : Fin i.1 := ⟨g a b, h.trans_eq hH.symm⟩
    have hk := (hspec a b).2 k rfl
    refine ⟨(ite_eq_left h).mp hs, (ha a b k hk).1, ?_, ?_⟩
    · intro u hu e
      let d : Fin i.2.2.1 := ⟨u, hu⟩
      have he : g a d = k.val := (entry_matrix g a d).symm.trans e.symm
      exact congrArg Fin.val (ht k a b d hk ((hspec a d).2 k he))
    · intro d hd e
      let u : Fin i.2.1 := ⟨d, hd⟩
      have he : g u b = k.val := (entry_matrix g u b).symm.trans e.symm
      exact congrArg Fin.val (hc k b a u hk ((hspec u b).2 k he))
  · exact (ite_eq_right h).mp hs

/-! ### Reading the lists on the raw tapes -/

private abbrev Tape := List Bool

/-- Lift a specification of a test on a frame to a universal quantifier on the list. -/
private theorem loop_iff {α : Type} [BitstringEncoding α] {X z : Tape} {xs : List α}
    {p : Tape → Tape → Bool} {Q : α → Prop} (h : bitDecode X = some xs)
    (hp : ∀ b a, bitDecode b = some a → (p z b = true ↔ Q a)) :
    allF p z X = true ↔ ∀ a ∈ xs, Q a := by
  classical
  rw [allF_decode h (Q := fun a => decide (Q a)) (fun b a ha => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hp b a ha])]
  simp

/-- The empty payload gives the specified default when an index is too large. -/
private theorem readAt {α : Type} [BitstringEncoding α] {X : Tape} {xs : List α} {a : α}
    (h : bitDecode X = some xs) (ha : bitDecode [] = some a) (j : Tape) :
    bitDecode (frameAt j X) = some (xs.getD (decodeNat j) a) := by
  by_cases hj : decodeNat j < xs.length
  · rw [List.getD_eq_getElem _ _ hj, frameAt_decode h hj]
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  rw [List.getD_eq_default _ _ (not_lt.mp hj)]
  simp only [frameAt, hb, List.getD_eq_default _ _ (show bs.length ≤ decodeNat j by omega), ha]

private theorem readEntry {X : Tape} {xs : Table} (h : bitDecode X = some xs) (c t : Tape) :
    decodeNat (frameAt t (frameAt c X)) = entry xs (decodeNat c) (decodeNat t) :=
  Option.some.inj (readAt (readAt h (a := []) rfl c) (a := 0) rfl t)

/-- An index list has the advertised length and increases strictly up to the bound. -/
private def indicesOk (N U : Tape) : Bool :=
  frameCountEq N U && (N.isEmpty || all2 natLtRaw [] U (afterFrame U ++ delimit N))

private theorem indicesOk_iff {U : Tape} {us : List ℕ} (h : bitDecode U = some us) (N : Tape) :
    indicesOk N U = true ↔ us = List.range (decodeNat N) := by
  have he : all2 natLtRaw [] U (afterFrame U ++ delimit N) = ascending id us (decodeNat N) := by
    rw [decode_list_nat] at h
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [blocks_decode_sound hb]
    have hs : afterFrame (bs.map delimit).flatten ++ delimit N =
        ((bs.tail ++ [N]).map delimit).flatten := by cases bs <;> simp
    rw [hs, all2_frames, ascending, ← List.map_tail,
      show [decodeNat N] = [N].map decodeNat from rfl, ← List.map_append]
    simp only [List.length_map, List.zip_map_left, List.zip_map_right, List.all_map]
    rfl
  rw [indicesOk, he, Bool.and_eq_true]
  simp only [frameCountEq_decode h, decide_eq_true_eq, Bool.or_eq_true, List.isEmpty_iff,
    ← decodeNat_eq_zero_iff, ascending_iff, List.map_id, id_eq]
  constructor
  · rintro ⟨hl, hz | ⟨_, hp, hb⟩⟩
    · simp [hz, List.length_eq_zero_iff.mp (hl.trans hz)]
    · have perm := (List.subperm_of_subset (hp.imp ne_of_lt) fun a ha =>
        List.mem_range.mpr (hb a ha)).perm_of_length_le (by simp [hl])
      exact perm.eq_of_pairwise' hp List.pairwise_lt_range
  · rintro rfl
    refine ⟨List.length_range, or_iff_not_imp_left.mpr fun hn => ?_⟩
    exact ⟨fun hz => hn (by simpa using congrArg List.length hz), List.pairwise_lt_range,
      fun _ ha => List.mem_range.mp ha⟩

private def hasHour (A h : Tape) : Bool :=
  anyF (fun k b => decide (decodeNat b = decodeNat k)) h A

private theorem hasHour_iff {A : Tape} {a : List ℕ} (ha : bitDecode A = some a) (h : Tape) :
    hasHour A h = true ↔ decodeNat h ∈ a := by
  rw [hasHour, anyF_decode ha (Q := fun n => decide (n = decodeNat h))
    fun b n hb => by rw [Option.some.inj hb]]
  simp

/-- Each entry of the row is below the bound. -/
private def rowBelow (h a : Tape) : Bool :=
  allF (fun n k => decide (decodeNat k < decodeNat n)) h a

/-- Check the dimensions, period lists, full task availability and binary demands. -/
private def shape (H M N A B R : Tape) : Bool :=
  decide (decodeNat H = decodeNat (encodeNat 3)) &&
    (frameCountEq M A && (allF rowBelow H A &&
    (frameCountEq N B && (allF rowBelow H B &&
    (frameCountEq M R && (allF frameCountEq N R &&
    (allF (fun hours a => allF hasHour a hours) (bitEncode (List.range 3)) B &&
    allF rowBelow (encodeNat 2) R)))))))

private theorem below_iff {A : Tape} {a : Table} (ha : bitDecode A = some a) (H : Tape) :
    allF rowBelow H A = true ↔ ∀ row ∈ a, ∀ k ∈ row, k < decodeNat H := by
  refine loop_iff ha fun b row hb => ?_
  unfold rowBelow
  refine loop_iff hb fun k n hk => ?_
  simp only [Option.some.inj hk, decide_eq_true_eq]

private theorem shape_iff {H M N A B R : Tape} {h m n : ℕ} {a b r : Table}
    (hh : bitDecode H = some h) (hm : bitDecode M = some m) (hn : bitDecode N = some n)
    (ha : bitDecode A = some a) (hb : bitDecode B = some b) (hr : bitDecode R = some r) :
    shape H M N A B R = true ↔ RestrictedWellFormed (h, m, n, a, b, r) := by
  have rows : allF frameCountEq N R = true ↔ ∀ row ∈ r, row.length = n := by
    refine loop_iff hr fun s row hs => ?_
    rw [frameCountEq_decode hs, Option.some.inj hn, decide_eq_true_eq]
  have full : allF (fun hours a => allF hasHour a hours) (bitEncode (List.range 3)) B = true ↔
      ∀ row ∈ b, ∀ k < 3, k ∈ row := by
    refine loop_iff hb fun s row hs => ?_
    simp only [← List.mem_range (n := 3)]
    refine loop_iff (bitDecode_bitEncode (List.range 3)) fun k j hj => ?_
    rw [hasHour_iff hs, Option.some.inj hj]
  simp only [shape, Bool.and_eq_true, frameCountEq_decode ha, frameCountEq_decode hb,
    frameCountEq_decode hr, below_iff ha, below_iff hb, below_iff hr, rows, full,
    Option.some.inj hh, Option.some.inj hm, Option.some.inj hn, decode_encodeNat,
    decide_eq_true_eq, RestrictedWellFormed, WellFormed, Nat.lt_succ_iff]
  by_cases e : h = 3 <;> simp [e, and_assoc, Nat.lt_succ_iff]

/-! ### The timetable check -/

/-- Compare `(c,t)` with `(c,u)` given `t`, its period and row `c`. -/
private def sameRow (z u : Tape) : Bool :=
  !decide (decodeNat (firstFrame (afterFrame z)) =
    decodeNat (frameAt u (afterFrame (afterFrame z)))) || decide (decodeNat (firstFrame z) =
      decodeNat u)

/-- Compare `(c,t)` with `(d,t)` given `c`, its period, `t` and the matrix. -/
private def sameColumn (z d : Tape) : Bool :=
  let y := afterFrame (afterFrame z)
  !decide (decodeNat (firstFrame (afterFrame z)) =
    decodeNat (frameAt (firstFrame y) (frameAt d (afterFrame y)))) ||
      decide (decodeNat (firstFrame z) = decodeNat d)

/-- Check task `t` given `c`, the craftsmen's availability lists, the requirements and the
certificate. -/
private def cell (z t : Tape) : Bool :=
  let c := firstFrame z
  let A := firstFrame (afterFrame z)
  let R := firstFrame (afterFrame (afterFrame z))
  let w := afterFrame (afterFrame (afterFrame z))
  let W := afterFrame (afterFrame w)
  let k := frameAt t (frameAt c W)
  let r := frameAt t (frameAt c R)
  if decide (decodeNat k < decodeNat (encodeNat 3)) then
    decide (decodeNat r = decodeNat (encodeNat 1)) && (hasHour (frameAt c A) k &&
      (allF sameRow (delimit t ++ (delimit k ++ frameAt c W)) (firstFrame (afterFrame w)) &&
       allF sameColumn (delimit c ++ (delimit k ++ (delimit t ++ W))) (firstFrame w)))
  else decide (decodeNat r = decodeNat (encodeNat 0))

private def rowCheck (z c : Tape) : Bool :=
  allF cell (delimit c ++ z) (firstFrame (afterFrame (afterFrame (afterFrame z))))

private def check (x w : Tape) : Bool :=
  let H := firstFrame x
  let M := firstFrame (afterFrame x)
  let N := firstFrame (afterFrame (afterFrame x))
  let y := afterFrame (afterFrame (afterFrame x))
  let A := firstFrame y
  let B := firstFrame (afterFrame y)
  let R := afterFrame (afterFrame y)
  shape H M N A B R && (indicesOk M (firstFrame w) &&
    (indicesOk N (firstFrame (afterFrame w)) &&
      allF rowCheck (delimit A ++ (delimit R ++ w)) (firstFrame w)))

/-- The verifier rejects any failure of either decoder. -/
private def verify (q : Tape × Tape) : Bool :=
  (bitDecode (α := TimetableDesignInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && check q.1 q.2

private theorem loop_range {U z : Tape} {m : ℕ} {p : Tape → Tape → Bool} {Q : ℕ → Prop}
    (h : bitDecode U = some (List.range m)) (hp : ∀ b, p z b = true ↔ Q (decodeNat b)) :
    allF p z U = true ↔ ∀ c < m, Q c := by
  simp only [← List.mem_range (n := m)]
  exact loop_iff h fun b c hc => by rw [← Option.some.inj hc]; exact hp b

private theorem timetable_iff {A R w : Tape} {a r W : Table} {m n : ℕ}
    (ha : bitDecode A = some a) (hr : bitDecode R = some r)
    (hu : bitDecode (firstFrame w) = some (List.range m))
    (hv : bitDecode (firstFrame (afterFrame w)) = some (List.range n))
    (hw : bitDecode (afterFrame (afterFrame w)) = some W) (h : ℕ) (b : Table) :
    allF rowCheck (delimit A ++ (delimit R ++ w)) (firstFrame w) = true ↔
      Valid (h, m, n, a, b, r) W := by
  unfold Valid
  refine loop_range hu fun c => ?_
  simp only [rowCheck, afterFrame_delimit]
  refine loop_range hv fun t => ?_
  simp only [cell, firstFrame_delimit, afterFrame_delimit, readEntry hw, readEntry hr,
    decode_encodeNat, decide_eq_true_eq]
  split
  · simp only [Bool.and_eq_true, decide_eq_true_eq, hasHour_iff (readAt ha (a := []) rfl c),
      readEntry hw]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
    · refine loop_range hv fun u => ?_
      simp only [sameRow, firstFrame_delimit, afterFrame_delimit, readEntry hw,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        or_iff_not_imp_left, not_not]
    · refine loop_range hu fun d => ?_
      simp only [sameColumn, firstFrame_delimit, afterFrame_delimit, readEntry hw,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        or_iff_not_imp_left, not_not]
  · exact decide_eq_true_iff

private theorem check_iff {x w : Tape} {i : TimetableDesignInstance} {u v : List ℕ} {W : Table}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (u, v, W)) :
    check x w = true ↔ RestrictedWellFormed i ∧ u = List.range i.2.1 ∧
      v = List.range i.2.2.1 ∧ Valid i W := by
  obtain ⟨h, m, n, a, b, r⟩ := i
  obtain ⟨hh, h₁⟩ := decode_pair_fields hx
  obtain ⟨hm, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hn, h₃⟩ := decode_pair_fields h₂
  obtain ⟨ha, h₄⟩ := decode_pair_fields h₃
  obtain ⟨hb, hr⟩ := decode_pair_fields h₄
  obtain ⟨hu, hw'⟩ := decode_pair_fields hw
  obtain ⟨hv, hW⟩ := decode_pair_fields hw'
  simp only [check, Bool.and_eq_true, shape_iff hh hm hn ha hb hr, indicesOk_iff hu,
    indicesOk_iff hv, Option.some.inj hm, Option.some.inj hn]
  refine and_congr_right fun _ => and_congr_right fun eu => and_congr_right fun ev => ?_
  subst u v
  exact timetable_iff ha hr hu hv hW h b

/-! ### Polynomial running time -/

private theorem polyIndices {N U : Tape → Tape} (hn : IsPolyTime N) (hu : IsPolyTime U) :
    IsPolyTime fun s => indicesOk (N s) (U s) :=
  combine Bool.and (polyFrameCountEq hn hu) (combine Bool.or (hn.comp polyIsEmpty)
    (polyAll2 (P := natLtRaw) (polyNatLt (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame)) (polyConst []) hu
      (StreamScan.polyAppend (hu.comp polyAfterFrame) (hn.comp StreamScan.polyDelimit))))

private theorem polyHasHour {A K : Tape → Tape} (ha : IsPolyTime A) (hk : IsPolyTime K) :
    IsPolyTime fun s => hasHour (A s) (K s) :=
  polyAnyF (P := fun k b => decide (decodeNat b = decodeNat k))
    (polyNatEq polyAfterFrame polyFirstFrame) hk ha

private theorem polyShape {H M N A B R : Tape → Tape} (hh : IsPolyTime H) (hm : IsPolyTime M)
    (hn : IsPolyTime N) (ha : IsPolyTime A) (hb : IsPolyTime B) (hr : IsPolyTime R) :
    IsPolyTime fun s => shape (H s) (M s) (N s) (A s) (B s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have below : IsPolyTime fun s => rowBelow (firstFrame s) (afterFrame s) :=
    polyAllF (P := fun n k => decide (decodeNat k < decodeNat n)) (polyNatLt a f) f a
  have full := polyAllF (P := hasHour) (polyHasHour f a) a f
  have hfull := polyAllF (P := fun hours b => allF hasHour b hours) full
    (polyConst (bitEncode (List.range 3))) hb
  exact combine Bool.and (polyNatEq hh (polyConst (encodeNat 3)))
    (combine Bool.and (polyFrameCountEq hm ha) (combine Bool.and (polyAllF below hh ha)
    (combine Bool.and (polyFrameCountEq hn hb) (combine Bool.and (polyAllF below hh hb)
    (combine Bool.and (polyFrameCountEq hm hr)
    (combine Bool.and (polyAllF (P := frameCountEq) (polyFrameCountEq f a) hn hr)
    (combine Bool.and hfull (polyAllF below (polyConst (encodeNat 2)) hr))))))))

private theorem polyCell : IsPolyTime fun s => cell (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hc := f.comp f
  have ha := (f.comp a).comp f
  have hy := (f.comp a).comp a
  have hR := hy.comp f
  have hw := hy.comp a
  have hW := (hw.comp a).comp a
  have hrow := polyFrameAt hc hW
  have hk := polyFrameAt a hrow
  have hr := polyFrameAt a (polyFrameAt hc hR)
  have h₁ : IsPolyTime fun s => sameRow (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ha (polyFrameAt a hy))) (polyNatEq hc a)
  have h₂ : IsPolyTime fun s => sameColumn (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ha (polyFrameAt hR (polyFrameAt a hw)))) (polyNatEq hc a)
  exact polyIteB (polyNatLt hk (polyConst (encodeNat 3)))
    (combine Bool.and (polyNatEq hr (polyConst (encodeNat 1)))
      (combine Bool.and (polyHasHour (polyFrameAt hc ha) hk)
        (combine Bool.and (polyAllF h₁ (polyPack a (polyPack hk hrow)) ((hw.comp a).comp f))
          (polyAllF h₂ (polyPack hc (polyPack hk (polyPack a hW))) (hw.comp f)))))
    (polyNatEq hr (polyConst (encodeNat 0)))

private theorem polyCheck {X W : Tape → Tape} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => check (X s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hm := (hx.comp a).comp f
  have hn := ((hx.comp a).comp a).comp f
  have hy := ((hx.comp a).comp a).comp a
  have ha := hy.comp f
  have hb := (hy.comp a).comp f
  have hr := (hy.comp a).comp a
  have hrow : IsPolyTime fun s => rowCheck (firstFrame s) (afterFrame s) :=
    polyAllF polyCell (polyPack a f) ((((f.comp a).comp a).comp a).comp f)
  exact combine Bool.and (polyShape (hx.comp f) hm hn ha hb hr)
    (combine Bool.and (polyIndices hm (hw.comp f))
      (combine Bool.and (polyIndices hn ((hw.comp a).comp f))
        (polyAllF hrow (polyPack ha (polyPack hr hw)) (hw.comp f))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hl := polyDecodable_list polyDecodable_nat
  have ht := polyDecodable_list hl
  have hi : PolyDecodable TimetableDesignInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod ht (polyDecodable_prod ht ht))))
  have hc : PolyDecodable Certificate := polyDecodable_prod hl (polyDecodable_prod hl ht)
  have hp := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheck hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hp fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Certificate length and membership -/

private theorem short {x : Tape} {i : TimetableDesignInstance} (hx : bitDecode x = some i)
    (hw : RestrictedWellFormed i) {g : Fin i.2.1 → Fin i.2.2.1 → ℕ} (hg : ∀ c t, g c t ≤ 3) :
    (bitEncode (List.range i.2.1, List.range i.2.2.1, matrix g)).length ≤
      20 * (x.length + 1) ^ 2 := by
  obtain ⟨h, m, n, A, B, R⟩ := i
  obtain ⟨⟨ha, _, hb, _⟩, _⟩ := hw
  have hd := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2).2
  have hl := (length_afterFrame_le _).trans
    ((length_afterFrame_le _).trans (length_afterFrame_le x))
  dsimp only at ha hb
  have hm : m ≤ x.length := ha ▸ (decoded_fst_list_length_le hd).trans hl
  have hn : n ≤ x.length := hb ▸ (decoded_middle_list_length_le hd).trans hl
  have hi (d : ℕ) (hd : d ≤ x.length) :
      (bitEncode (List.range d)).length ≤ x.length * (2 * x.length + 1) :=
    bounded_nat_list_encode_length_le _ _ (by simpa using hd)
      fun _ ha => (List.mem_range.mp ha).trans_le hd
  have hrow : ∀ row ∈ matrix g, (bitEncode row).length ≤ x.length * 5 := by
    intro row hrow
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hrow
    refine (list_nat_encode_length_le _ 2 ?_).trans (Nat.mul_le_mul_right 5 ?_)
    · intro k hk
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hk
      exact (Nat.size_le_size (hg c t)).trans (by decide)
    · simpa using hn
  have hW := (length_encode_list_le _ hrow).trans
    (Nat.mul_le_mul_right _ (show (matrix g).length ≤ x.length by simpa [matrix] using hm))
  change (delimit (bitEncode (List.range m)) ++
    (delimit (bitEncode (List.range n)) ++ bitEncode (matrix g))).length ≤ _
  simp only [List.length_append, length_delimit]
  have := hi m hm
  have := hi n hn
  nlinarith

/-- **TIMETABLE DESIGN belongs to NP with `|H| = 3`, `A(t) = H` for every task, and `R(c, t) ∈ {0,
1}`.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem timetableDesignThreePeriods_mem_NP :
    timetableDesignThreePeriodsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TimetableDesignInstance) x with
  | none => simp [timetableDesignThreePeriodsDec, hx, verify]
  | some i =>
    simp only [timetableDesignThreePeriodsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨g, hg, hv⟩ := complete hw hf
      let C := (List.range i.2.1, List.range i.2.2.1, matrix g)
      refine ⟨bitEncode C, by simpa [C] using short hx hw hg, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (check_iff hx (bitDecode_bitEncode C)).mpr ⟨hw, rfl, rfl, hv⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some C =>
        obtain ⟨u, v, W⟩ := C
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check_iff hx hw] at hv
        exact ⟨hv.1, sound hv.1 hv.2.2.2⟩

end MetaMathlibExt.Complexity.NPComplete.TimetableDesignThreePeriods
