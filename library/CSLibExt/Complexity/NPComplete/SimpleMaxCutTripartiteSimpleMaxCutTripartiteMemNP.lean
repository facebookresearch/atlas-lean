/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutTripartiteDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup

/-!
# SIMPLE MAX CUT on tripartite graphs belongs to NP

This module proves `simpleMaxCutTripartite_mem_NP` using colors and cut sides on the
vertices occurring in the edge list as a certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTripartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Helpers

private def frames (bs : List (List Bool)) : List Bool := (bs.map delimit).flatten

private def selectFrames (P : List Bool → List Bool → Bool) (c xs : List Bool) : List Bool :=
  match undelimitBlocks xs with
  | some bs => frames ((bs.filter (P c)).reverse)
  | none => []

private def selectState (c xs out : List Bool) : List Bool :=
  delimit c ++ (delimit xs ++ out)

private def selectStep (P : List Bool → List Bool → Bool) (s : List Bool) : List Bool :=
  let c := firstFrame s
  let xs := firstFrame (afterFrame s)
  let out := afterFrame (afterFrame s)
  selectState c (afterFrame xs)
    (if !xs.isEmpty && P c (firstFrame xs) then delimit (firstFrame xs) ++ out else out)

private theorem selectStep_state (P : List Bool → List Bool → Bool) (c xs out : List Bool) :
    selectStep P (selectState c xs out) = selectState c (afterFrame xs)
      (if !xs.isEmpty && P c (firstFrame xs) then delimit (firstFrame xs) ++ out else out) := by
  simp [selectStep, selectState]

private theorem selectStep_iterate (P : List Bool → List Bool → Bool) (c : List Bool)
    (k : ℕ) (bs : List (List Bool)) (out : List Bool) (hk : bs.length ≤ k) :
    (selectStep P)^[k] (selectState c (frames bs) out) =
      selectState c [] (frames ((bs.filter (P c)).reverse) ++ out) := by
  induction k generalizing bs out with
  | zero =>
    have hb : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hb
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, selectStep_state]
    cases bs with
    | nil => simpa [frames] using ih [] out (by simp)
    | cons b bs =>
      have he : (delimit b ++ frames bs).isEmpty = false := by cases b <;> simp [delimit]
      rw [show frames (b :: bs) = delimit b ++ frames bs from rfl]
      simp only [afterFrame_delimit, firstFrame_delimit]
      rw [he]
      simp only [Bool.not_false, Bool.true_and]
      by_cases hp : P c b = true
      · rw [ite_eq_left hp, ih bs _ (by simp at hk; omega)]
        simp [frames, hp, List.append_assoc]
      · rw [ite_eq_right hp, ih bs _ (by simp at hk; omega)]
        simp [frames, hp]

private theorem length_selectStep (P : List Bool → List Bool → Bool) (s : List Bool) :
    (selectStep P s).length ≤ s.length + 3 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (firstFrame (afterFrame s))
  simp only [selectStep, selectState, List.length_append, length_delimit]
  split
  · simp only [List.length_append, length_delimit]
    omega
  · omega

private theorem polySelectFrames {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {c xs : List Bool → List Bool} (hc : IsPolyTime c) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => selectFrames P (c s) (xs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp : IsPolyTime fun s => P (firstFrame s) (firstFrame (firstFrame (afterFrame s))) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      ((polyPack hF ((hA.comp hF).comp hF)).comp hP)
  have hstep : IsPolyTime (selectStep P) :=
    polyPack hF (polyPack ((hA.comp hF).comp hA)
      (polyIte (combine Bool.and (polyNotB ((hA.comp hF).comp polyIsEmpty))
        hp)
        (polyPack ((hA.comp hF).comp hF) (hA.comp hA)) (hA.comp hA)))
  have hi : IsPolyTime fun s => selectState (c s) (xs s) [] :=
    polyPack hc (polyPack hxs (polyConst []))
  have ht := IsPolyTime.iterate hstep 9 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_selectStep P s
    omega)
  have hh := (hi.comp ht).comp (hA.comp hA)
  have hg := polyIte (hxs.comp polyUndelimitBlocksIsSome) hh (polyConst [])
  convert hg using 2 with s
  simp only [Function.comp_apply]
  cases hb : undelimitBlocks (xs s) with
  | none => simp [selectFrames, hb]
  | some bs =>
    have he := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
    have hl := Cslib.Complexity.PolynomialEncoding.blocks_length_le hb
    have hk : bs.length ≤ (bitEncode (selectState (c s) (xs s) [])).length + 1 := by
      rw [length_bitEncode_bits]
      simp only [selectState, List.length_append, length_delimit, List.length_nil]
      omega
    simp only [Option.isSome_some, ite_true, selectFrames, hb]
    change xs s = frames bs at he
    have hr := selectStep_iterate P (c s)
      ((bitEncode (selectState (c s) (xs s) [])).length + 1) bs [] hk
    rw [← he] at hr
    rw [hr]
    simp [selectState]

private theorem selectFrames_decode {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → Bool} {Q : α → Bool} {c xs : List Bool} {as : List α}
    (hx : bitDecode xs = some as)
    (hPQ : ∀ b a, bitDecode b = some a → P c b = Q a) :
    bitDecode (selectFrames P c xs) = some ((as.filter Q).reverse) := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [selectFrames, hb]
  clear hx hb hm
  have hfilter : List.Forall₂ (fun b a => bitDecode b = some a)
      (bs.filter (P c)) (as.filter Q) := by
    induction hf with
    | nil => exact .nil
    | @cons b a bs as hba hbs ih =>
      rw [List.filter_cons, List.filter_cons, hPQ _ _ hba]
      split
      · exact .cons hba ih
      · exact ih
  change (undelimitBlocks (frames _)).bind (List.mapM bitDecode) = _
  rw [frames, undelimitBlocks_flatten_delimit]
  simpa using List.mapM_eq_some_iff_forall₂.mpr
    (List.forall₂_reverse_iff.mpr hfilter)

private abbrev Certificate := List (ℕ × ℕ × Bool)

private def edgeTest (cut : Bool) (T : Certificate) (e : ℕ × ℕ) : Bool :=
  T.any fun p => T.any fun q => decide (p.1 = e.1) && decide (q.1 = e.2) &&
    (if cut then decide (p.2.2 ≠ q.2.2) else decide (p.2.1 ≠ q.2.1))

private def consistent (T : Certificate) : Bool :=
  T.all fun p => T.all fun q => !decide (p.1 = q.1) ||
    (decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2))

private def check (i : MaxCutInstance) (T : Certificate) : Bool :=
  decide i.2.1.Nodup &&
    i.2.1.all (fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
      decide (e.1 ≠ e.2) && !decide ((e.2, e.1) ∈ i.2.1) && edgeTest false T e) &&
    T.all (fun p => decide (p.1 < i.1) && decide (p.2.1 < 3)) && consistent T &&
    decide (0 < i.2.2) && decide (i.2.2 ≤ (i.2.1.filter (edgeTest true T)).length)

private theorem edgeTest_iff (cut : Bool) (T : Certificate) (e : ℕ × ℕ) :
    edgeTest cut T e = true ↔ ∃ a b, (e.1, a) ∈ T ∧ (e.2, b) ∈ T ∧
      (if cut then a.2 ≠ b.2 else a.1 ≠ b.1) := by
  simp only [edgeTest, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v, a⟩, hp, ⟨w, b⟩, hq, ⟨rfl, rfl⟩, hab⟩
    exact ⟨a, b, hp, hq, by cases cut <;> exact of_decide_eq_true hab⟩
  · rintro ⟨a, b, hp, hq, hab⟩
    exact ⟨(e.1, a), hp, (e.2, b), hq, ⟨rfl, rfl⟩,
      by cases cut <;> exact decide_eq_true hab⟩

private theorem consistent_iff (T : Certificate) :
    consistent T = true ↔ ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p.2 = q.2 := by
  simp only [consistent, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h p hp q hq he
    rcases h p hp q hq with hne | heq
    · exact (hne he).elim
    · exact Prod.ext heq.1 heq.2
  · intro h p hp q hq
    by_cases he : p.1 = q.1
    · exact Or.inr ⟨congrArg Prod.fst (h p hp q hq he), congrArg Prod.snd (h p hp q hq he)⟩
    · exact Or.inl he

private theorem check_sound {i : MaxCutInstance} {T : Certificate} (h : check i T = true) :
    WellFormed i ∧ MaxCutFeasible i := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hn, hE⟩, hT⟩, hc⟩, hK⟩, hcount⟩ := h
  rw [consistent_iff] at hc
  let a : ℕ → ℕ × Bool := fun v => if hv : ∃ z, (v, z) ∈ T then Classical.choose hv
    else (0, false)
  have ha : ∀ p ∈ T, a p.1 = p.2 := by
    intro p hp
    have hv : ∃ z, (p.1, z) ∈ T := ⟨p.2, hp⟩
    simp only [a, hv, dite_true]
    exact hc _ (Classical.choose_spec hv) p hp rfl
  have hcolor : ∀ e ∈ i.2.1, (a e.1).1 ≠ (a e.2).1 := by
    intro e he
    obtain ⟨b, c, hb, hd, hbc⟩ := (edgeTest_iff false T e).mp (hE e he).2
    simpa only [Bool.false_eq_true, ite_false, ha _ hb, ha _ hd] using hbc
  have hal : ∀ v, (a v).1 < 3 := by
    intro v
    by_cases hv : ∃ z, (v, z) ∈ T
    · simpa only [a, hv, dite_true] using (hT _ (Classical.choose_spec hv)).2
    · simp only [a, hv, dite_false]; decide
  let color : Fin i.1 → Fin 3 := fun v => ⟨(a v).1, hal v⟩
  have hgraph : (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).Colorable 3 := by
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro v w hvw
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hvw
    intro he
    have he' : (a v).1 = (a w).1 := congrArg Fin.val he
    rcases hvw.2 with hew | hwe
    · exact hcolor _ hew he'
    · exact hcolor _ hwe he'.symm
  let S := ((T.filter fun p => p.2.2).map Prod.fst).toFinset
  have hS : ∀ v, v ∈ S ↔ (a v).2 = true := by
    intro v
    constructor
    · simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter]
      rintro ⟨p, ⟨hp, hb⟩, rfl⟩
      simpa only [ha _ hp] using hb
    · intro hb
      have hv : ∃ z, (v, z) ∈ T := by
        by_contra hv
        simp only [a, hv, dite_false, Bool.false_eq_true] at hb
      refine List.mem_toFinset.mpr (List.mem_map.mpr ?_)
      exact ⟨(v, a v), List.mem_filter.mpr ⟨by
        simpa only [a, hv, dite_true] using Classical.choose_spec hv, hb⟩, rfl⟩
  refine ⟨⟨⟨hn, fun e he => ?_⟩, hgraph, hK⟩, S, ?_,
    i.2.1.filter (edgeTest true T), List.filter_sublist, hcount, ?_⟩
  · exact ⟨(hE e he).1.1.1.1, (hE e he).1.1.1.2, (hE e he).1.1.2,
      (hE e he).1.2⟩
  · intro v hv
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter] at hv
    obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hv
    exact (hT p hp).1
  · intro e he
    obtain ⟨-, ht⟩ := List.mem_filter.mp he
    obtain ⟨b, c, hb, hd, hbc⟩ := (edgeTest_iff true T e).mp ht
    have hne : (a e.1).2 ≠ (a e.2).2 := by
      simpa only [ite_true, ha _ hb, ha _ hd] using hbc
    simp only [hS]
    cases h₁ : (a e.1).2 <;> cases h₂ : (a e.2).2
    all_goals simp only [h₁, h₂] at hne
    all_goals first
      | exact (hne rfl).elim
      | exact Or.inl ⟨rfl, by decide⟩
      | exact Or.inr ⟨by decide, rfl⟩

private def certificateOf (i : MaxCutInstance)
    (color : (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).Coloring (Fin 3))
    (S : Finset ℕ) : Certificate :=
  i.2.1.flatMap fun e => [
    (e.1, (if h : e.1 < i.1 then (color ⟨e.1, h⟩).val else 0), decide (e.1 ∈ S)),
    (e.2, (if h : e.2 < i.1 then (color ⟨e.2, h⟩).val else 0), decide (e.2 ∈ S))]

private theorem check_complete {i : MaxCutInstance} (hw : WellFormed i)
    (hf : MaxCutFeasible i) : ∃ T : Certificate, check i T = true ∧
      T.length ≤ 2 * i.2.1.length ∧ ∀ p ∈ T, p.1 < i.1 ∧ p.2.1 < 3 := by
  classical
  obtain ⟨hbase, ⟨color⟩, hK⟩ := hw
  obtain ⟨S, -, cut, hsub, hlen, hcross⟩ := hf
  let col : ℕ → ℕ := fun v => if h : v < i.1 then (color ⟨v, h⟩).val else 0
  let T := certificateOf i color S
  have hmem : ∀ p ∈ T, p.1 < i.1 ∧ p.2.1 = col p.1 ∧ p.2.2 = decide (p.1 ∈ S) := by
    intro p hp
    simp only [T, certificateOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    obtain ⟨e, he, rfl | rfl⟩ := hp
    · exact ⟨(hbase.2 e he).1, rfl, rfl⟩
    · exact ⟨(hbase.2 e he).2.1, rfl, rfl⟩
  have hvalid : ∀ p ∈ T, p.1 < i.1 ∧ p.2.1 < 3 := by
    intro p hp
    obtain ⟨hv, hc, -⟩ := hmem p hp
    exact ⟨hv, by rw [hc]; simp only [col, hv, dite_true]; exact Fin.isLt _⟩
  have hend : ∀ e ∈ i.2.1, (e.1, col e.1, decide (e.1 ∈ S)) ∈ T ∧
      (e.2, col e.2, decide (e.2 ∈ S)) ∈ T := by
    intro e he
    constructor <;> apply List.mem_flatMap.mpr <;>
      exact ⟨e, he, by simp [col]⟩
  have hcol : ∀ e ∈ i.2.1, edgeTest false T e = true := by
    intro e he
    obtain ⟨hu, hv, hne, -⟩ := hbase.2 e he
    refine (edgeTest_iff false T e).mpr ⟨_, _, (hend e he).1, (hend e he).2, ?_⟩
    simp only [col, hu, hv, dite_true]
    have ha : (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ := by
      rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨by intro h; exact hne (congrArg Fin.val h), Or.inl he⟩
    exact fun h => color.valid ha (Fin.ext h)
  have hc : consistent T = true := by
    rw [consistent_iff]
    intro p hp q hq he
    obtain ⟨-, hp₁, hp₂⟩ := hmem p hp
    obtain ⟨-, hq₁, hq₂⟩ := hmem q hq
    exact Prod.ext (by rw [hp₁, hq₁, he]) (by rw [hp₂, hq₂, he])
  have hcut : cut.Sublist (i.2.1.filter (edgeTest true T)) := by
    have hh : cut.filter (edgeTest true T) = cut := by
      apply List.filter_eq_self.mpr
      intro e he
      refine (edgeTest_iff true T e).mpr ⟨_, _, (hend e (hsub.subset he)).1,
        (hend e (hsub.subset he)).2, ?_⟩
      rcases hcross e he with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
    rw [← hh]
    exact hsub.filter (edgeTest true T)
  refine ⟨T, ?_, ?_, hvalid⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨hbase.1, ?_⟩, hvalid⟩, hc⟩, hK⟩, hlen.trans hcut.length_le⟩
    intro e he
    obtain ⟨hu, hv, hne, hr⟩ := hbase.2 e he
    exact ⟨⟨⟨⟨hu, hv⟩, hne⟩, hr⟩, hcol e he⟩
  · simp only [T, certificateOf, List.length_flatMap, List.length_cons, List.length_nil]
    simp [Nat.mul_comm]

private def edgeEqRaw (p q : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))

private def uniqueRaw (es : List Bool) : Bool :=
  allF (fun E e => frameCountEq (bitEncode (1 : ℕ)) (selectFrames edgeEqRaw e E)) es es

private def labelRaw (cut : Bool) (e p q : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame e)) &&
    decide (decodeNat (firstFrame q) = decodeNat (afterFrame e)) &&
    (if cut then decide ((afterFrame (afterFrame p)).headD false ≠
      (afterFrame (afterFrame q)).headD false)
    else decide (decodeNat (firstFrame (afterFrame p)) ≠ decodeNat (firstFrame (afterFrame q))))

private def edgeRaw (cut : Bool) (T e : List Bool) : Bool :=
  anyF (fun c p => anyF (fun d q => labelRaw cut (firstFrame d) (afterFrame d) q)
    (delimit (firstFrame c) ++ p) (afterFrame c)) (delimit e ++ T) T

private def consistentRaw (p q : List Bool) : Bool :=
  !decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) ||
    (decide (decodeNat (firstFrame (afterFrame p)) = decodeNat (firstFrame (afterFrame q))) &&
    decide ((afterFrame (afterFrame p)).headD false = (afterFrame (afterFrame q)).headD false))

private def boundedRaw (n p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) < decodeNat n) &&
    decide (decodeNat (firstFrame (afterFrame p)) < 3)

private def validEdgeRaw (c e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e)) &&
    !anyF edgeEqRaw (delimit (afterFrame e) ++ firstFrame e) (firstFrame (afterFrame c)) &&
    edgeRaw false (afterFrame (afterFrame c)) e

private def checkRaw (x w : List Bool) : Bool :=
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let C := selectFrames (edgeRaw true) w E
  uniqueRaw E && allF validEdgeRaw (delimit (firstFrame x) ++ (delimit E ++ w)) E &&
    allF boundedRaw (firstFrame x) w && allF (fun T p => allF consistentRaw p T) w w &&
    !K.isEmpty && (frameLt K C || frameCountEq K C)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaxCutInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem nat_decode {p : List Bool} {n : ℕ} (h : bitDecode p = some n) :
    decodeNat p = n := Option.some.inj h

private theorem entry_decode {p : List Bool} {v c : ℕ} {b : Bool}
    (hp : bitDecode p = some (v, c, b)) :
    decodeNat (firstFrame p) = v ∧ decodeNat (firstFrame (afterFrame p)) = c ∧
      (afterFrame (afterFrame p)).headD false = b := by
  obtain ⟨hv, hcb⟩ := decode_pair_fields hp
  obtain ⟨hc, hb⟩ := decode_pair_fields hcb
  exact ⟨nat_decode hv, nat_decode hc, by rw [bool_eq_of_decode hb]; rfl⟩

private theorem edgeEqRaw_decode {p q : List Bool} {e f : ℕ × ℕ}
    (hp : bitDecode p = some e) (hq : bitDecode q = some f) :
    edgeEqRaw p q = decide (e = f) := by
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
  simp [edgeEqRaw, nat_decode hp₁, nat_decode hp₂, nat_decode hq₁, nat_decode hq₂,
    Prod.ext_iff]

private theorem uniqueRaw_decode {es : List Bool} {E : List (ℕ × ℕ)}
    (hE : bitDecode es = some E) : uniqueRaw es = decide E.Nodup := by
  unfold uniqueRaw
  rw [allF_decode hE (Q := fun e => decide (E.count e = 1))]
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, decide_eq_true_eq,
      List.nodup_iff_count_eq_one]
  · intro p e hp
    have hs := selectFrames_decode hE (fun q f hq => edgeEqRaw_decode hp hq)
    rw [frameCountEq_decode hs]
    have hf : E.filter (fun f => decide (e = f)) = E.filter (fun f => f == e) := by
      apply congrArg (fun P : (ℕ × ℕ) → Bool => E.filter P)
      funext f
      by_cases h : e = f
      · subst h
        simp
      · simp [h, Ne.symm h]
    simp only [List.length_reverse, nat_decode (bitDecode_bitEncode (1 : ℕ)), hf,
      ← List.countP_eq_length_filter, ← List.count_eq_countP]

private theorem edgeRaw_decode (cut : Bool) {w e : List Bool} {T : Certificate} {edge : ℕ × ℕ}
    (hw : bitDecode w = some T) (he : bitDecode e = some edge) :
    edgeRaw cut w e = edgeTest cut T edge := by
  unfold edgeRaw edgeTest
  rw [anyF_decode hw]
  intro p a hp
  simp only [firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode hw]
  intro q b hq
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  obtain ⟨hp₁, hp₂, hp₃⟩ := entry_decode hp
  obtain ⟨hq₁, hq₂, hq₃⟩ := entry_decode hq
  simp only [labelRaw, firstFrame_delimit, afterFrame_delimit, nat_decode he₁,
    nat_decode he₂, hp₁, hp₂, hp₃, hq₁, hq₂, hq₃]

private theorem consistentRaw_decode {p q : List Bool} {a b : ℕ × ℕ × Bool}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    consistentRaw p q = (!decide (a.1 = b.1) ||
      (decide (a.2.1 = b.2.1) && decide (a.2.2 = b.2.2))) := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := entry_decode hp
  obtain ⟨hq₁, hq₂, hq₃⟩ := entry_decode hq
  simp only [consistentRaw, hp₁, hp₂, hp₃, hq₁, hq₂, hq₃]

private theorem validEdgeRaw_decode {N es w e : List Bool} {n : ℕ}
    {E : List (ℕ × ℕ)} {T : Certificate} {edge : ℕ × ℕ}
    (hN : bitDecode N = some n) (hE : bitDecode es = some E)
    (hw : bitDecode w = some T) (he : bitDecode e = some edge) :
    validEdgeRaw (delimit N ++ (delimit es ++ w)) e =
      (decide (edge.1 < n) && decide (edge.2 < n) && decide (edge.1 ≠ edge.2) &&
      !decide ((edge.2, edge.1) ∈ E) && edgeTest false T edge) := by
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  have hr : bitDecode (delimit (afterFrame e) ++ firstFrame e) =
      some (edge.2, edge.1) := by
    change (match undelimit _ with
      | none => none
      | some (p, r) => match bitDecode (α := ℕ) p, bitDecode (α := ℕ) r with
        | some a, some b => some (a, b)
        | _, _ => none) = _
    simp [he₁, he₂]
  simp only [validEdgeRaw, firstFrame_delimit, afterFrame_delimit, nat_decode hN,
    nat_decode he₁, nat_decode he₂, edgeRaw_decode false hw he]
  rw [anyF_decode hE (fun q f hq => edgeEqRaw_decode hr hq)]
  have ha : (E.any fun f => decide ((edge.2, edge.1) = f)) =
      decide ((edge.2, edge.1) ∈ E) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact hf
    · intro h; exact ⟨_, h, rfl⟩
  rw [ha]
  simp only [decide_not]

private theorem checkRaw_decode {x w : List Bool} {i : MaxCutInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨hN, hr⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hr
  have hs := selectFrames_decode hE (fun e f he => edgeRaw_decode true hw he)
  simp only [checkRaw, check, uniqueRaw_decode hE]
  rw [allF_decode hE (fun e f he => validEdgeRaw_decode hN hE hw he),
    allF_decode hw (Q := fun p => decide (p.1 < i.1) && decide (p.2.1 < 3)) (fun p a hp => by
      obtain ⟨hv, hc, -⟩ := entry_decode hp
      simp only [boundedRaw, hv, hc, nat_decode hN]),
    allF_decode hw (fun p a hp => by
      rw [allF_decode hw (fun q b hq => consistentRaw_decode hp hq)]),
    frameLt_decode hs, frameCountEq_decode hs, nat_decode hK]
  apply Bool.eq_iff_iff.mpr
  have hpos : (afterFrame (afterFrame x)).isEmpty = false ↔ 0 < i.2.2 := by
    rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, ← decodeNat_eq_zero_iff, nat_decode hK]
    exact Nat.pos_iff_ne_zero.symm
  simp only [consistent, List.length_reverse, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, hpos, Nat.le_iff_lt_or_eq,
    @eq_comm ℕ _ i.2.2]

private theorem polyEdgeEq : IsPolyTime fun s => edgeEqRaw (firstFrame s) (afterFrame s) :=
  combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyEdgeRaw (cut : Bool) {T e : List Bool → List Bool}
    (hT : IsPolyTime T) (he : IsPolyTime e) : IsPolyTime fun s => edgeRaw cut (T s) (e s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp := hA.comp hF
  have hq := hA.comp hA
  have hlabel : IsPolyTime fun s => labelRaw cut (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    apply combine Bool.and
      (combine Bool.and (polyNatEq (hp.comp hF) (hF.comp hF))
        (polyNatEq (hq.comp hF) (hF.comp hA)))
    cases cut
    · exact polyNotB (polyNatEq ((hp.comp hA).comp hF) ((hq.comp hA).comp hF))
    · exact polyNotB (combine (· == ·) (polyHead ((hp.comp hA).comp hA))
        (polyHead ((hq.comp hA).comp hA)))
  have hrow : IsPolyTime fun s => anyF
      (fun d q => labelRaw cut (firstFrame d) (afterFrame d) q)
      (delimit (firstFrame (firstFrame s)) ++ afterFrame s) (afterFrame (firstFrame s)) :=
    polyAnyF (by
      simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
        ((polyPack (hF.comp hF) (polyPack (hF.comp hA) hA)).comp hlabel))
      (polyPack (hF.comp hF) hA) (hF.comp hA)
  exact polyAnyF hrow (polyPack he hT) hT

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hselect := polySelectFrames polyEdgeEq hA hF
  have huniqrow : IsPolyTime fun s => frameCountEq (bitEncode (1 : ℕ))
      (selectFrames edgeEqRaw (afterFrame s) (firstFrame s)) :=
    polyFrameCountEq (polyConst (bitEncode (1 : ℕ))) hselect
  have hid : IsPolyTime (id : List Bool → List Bool) :=
    ⟨Turing.idComputableInPolyTime bitEncode⟩
  have huniq : IsPolyTime uniqueRaw :=
    polyAllF (P := fun E e => frameCountEq (bitEncode (1 : ℕ)) (selectFrames edgeEqRaw e E))
      huniqrow hid hid
  have he := hA
  have hc := hF.comp hF
  have hreverse := polyPack (he.comp hA) (he.comp hF)
  have hvalid : IsPolyTime fun s => validEdgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (he.comp hF) hc) (polyNatLt (he.comp hA) hc))
      (polyNotB (polyNatEq (he.comp hF) (he.comp hA))))
      (polyNotB (polyAnyF polyEdgeEq hreverse ((hF.comp hA).comp hF))))
      (polyEdgeRaw false ((hF.comp hA).comp hA) he)
  have hbnd : IsPolyTime fun s => boundedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (hA.comp hF) hF)
      (polyNatLt ((hA.comp hA).comp hF) (polyConst (bitEncode (3 : ℕ))))
  have hcons : IsPolyTime fun s => consistentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hF.comp hF) (hA.comp hF)))
      (combine Bool.and (polyNatEq ((hF.comp hA).comp hF) ((hA.comp hA).comp hF))
        (combine (· == ·) (polyHead ((hF.comp hA).comp hA))
          (polyHead ((hA.comp hA).comp hA))))
  have hrow : IsPolyTime fun s => allF consistentRaw (afterFrame s) (firstFrame s) :=
    polyAllF hcons hA hF
  have hcros := polySelectFrames (polyEdgeRaw true hF hA) hW hE
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hE.comp huniq)
      (polyAllF hvalid (polyPack hN (polyPack hE hW)) hE))
      (polyAllF hbnd hN hW)) (polyAllF (P := fun T p => allF consistentRaw p T) hrow hW hW))
      (polyNotB (hK.comp polyIsEmpty)))
      (combine Bool.or (polyFrameLt hK hcros) (polyFrameCountEq hK hcros))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MaxCutInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable Certificate := polyDecodable_list (polyDecodable_prod
    polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_bool))
  apply polyFromRaw (combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
    (polyCheckRaw hX hW))
  intro q
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem length_certificate {x : List Bool} {i : MaxCutInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hlen : T.length ≤ 2 * i.2.1.length)
    (hT : ∀ p ∈ T, p.1 < i.1 ∧ p.2.1 < 3) :
    (bitEncode T).length ≤ 40 * (x.length + 1) ^ 2 := by
  have he := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  obtain ⟨Np, r, hx', hN, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hn : i.1.size ≤ x.length + 1 := by
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      nat_decode hN, BinaryNatEncoding.length_encodeNat] at h
    rw [hx', List.length_append, length_delimit]
    omega
  have hb : (bitEncode T).length ≤ T.length * (4 * i.1.size + 15) := by
    induction T with
    | nil => exact Nat.zero_le _
    | cons p T ih =>
      have hp := hT p (by simp)
      have hv := Nat.size_le_size hp.1.le
      have hc : p.2.1.size ≤ 2 := Nat.size_le.mpr (by omega)
      have hi := ih (by simp at hlen ⊢; omega) (fun q hq => hT q (by simp [hq]))
      change (delimit (bitEncode p) ++ bitEncode T).length ≤ _
      have hpb : (bitEncode p).length = 2 * p.1.size + 2 * p.2.1.size + 3 := by
        change (delimit (bitEncode p.1) ++ (delimit (bitEncode p.2.1) ++ [p.2.2])).length = _
        simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
          List.length_cons, List.length_nil]
        omega
      simp only [List.length_append, length_delimit, hpb, List.length_cons, Nat.add_mul]
      omega
  have ht : T.length ≤ 2 * x.length := hlen.trans (Nat.mul_le_mul_left 2 he)
  have hbig : T.length * (4 * i.1.size + 15) ≤
      (2 * x.length) * (4 * (x.length + 1) + 15) := Nat.mul_le_mul ht (by omega)
  nlinarith

end Helpers

/-- **SIMPLE MAX CUT on tripartite graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutTripartite_mem_NP :
    simpleMaxCutTripartiteDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none => simp [simpleMaxCutTripartiteDec, hx, verify]
  | some i =>
    simp only [simpleMaxCutTripartiteDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨T, ht, hl, hb⟩ := check_complete hw hf
      refine ⟨bitEncode T, by simpa using length_certificate hx hl hb, ?_⟩
      simp [verify, hx, checkRaw_decode hx (bitDecode_bitEncode T), ht]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some T =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and,
          checkRaw_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTripartite
