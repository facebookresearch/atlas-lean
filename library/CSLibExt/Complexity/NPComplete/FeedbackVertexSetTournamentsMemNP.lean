/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTournamentsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Tactic.FinCases

/-!
# FEEDBACK VERTEX SET in tournaments belongs to NP

A certificate partitions the vertices into two lists: the deleted vertices and the survivors.
The survivors must induce a transitive tournament. The certificate has at most `10 (|x| + 1)²`
bits for a suitable choice of partition on a yes-instance `x`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments

open FeedbackVertexSetDirectedDegreeTwo (FeedbackVertexSetDirectedInstance Arc
  FeedbackVertexSetDirectedFeasible)
open BanksWinner (arcOk transOk transOk_iff canonStep canonFinish closeBit append_closeBit)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

private abbrev Instance := FeedbackVertexSetDirectedInstance
private abbrev Certificate := List ℕ × List ℕ
private abbrev Bits := List Bool

/-- Checks a tournament and a partition into deletions within budget and transitive survivors. -/
public def check (i : FeedbackVertexSetDirectedInstance) (w : List ℕ × List ℕ) : Bool :=
  let U := w.1 ++ w.2
  let E := i.2.1
  decide E.Nodup && E.all (arcOk i.1 E) && decide (0 < i.2.2) && !decide (i.1 < i.2.2) &&
    decide U.Nodup && decide (U.length = i.1) && U.all (fun a => decide (a < i.1)) &&
    U.all (fun a => U.all fun b => decide (a = b) || E.contains (a, b) || E.contains (b, a)) &&
    !decide (i.2.2 < w.1.length) && transOk E w.2

private theorem check_iff {i : Instance} {w : Certificate} :
    check i w = true ↔ WellFormed i ∧ (w.1 ++ w.2).Perm (List.range i.1) ∧
      w.1.length ≤ i.2.2 ∧ transOk i.2.1 w.2 = true := by
  obtain ⟨n, E, k⟩ := i
  let U := w.1 ++ w.2
  change check (n, E, k) w = true ↔ WellFormed (n, E, k) ∧ U.Perm (List.range n) ∧
    w.1.length ≤ k ∧ transOk E w.2 = true
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    and_assoc]
  constructor
  · rintro ⟨hd, ha, hk, hkn, hu, hl, hb, hc, hs, ht⟩
    have hp : U.Perm (List.range n) :=
      (List.subperm_of_subset hu (fun a h => List.mem_range.mpr (hb a h))).perm_of_length_le
        (by simp [hl])
    have harc (e) (he : e ∈ E) : e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := by
      simpa [arcOk, and_assoc] using ha e he
    refine ⟨⟨⟨hd, fun e he => ?_⟩, ?_, hk, hkn⟩, hp, hs, ht⟩
    · exact ⟨(harc e he).1, (harc e he).2.1, (harc e he).2.2.1⟩
    · intro a han b hbn hab
      refine ⟨fun h => (harc (a, b) h).2.2.2, fun h => ?_⟩
      exact ((hc a (hp.mem_iff.mpr (List.mem_range.mpr han)) b
        (hp.mem_iff.mpr (List.mem_range.mpr hbn))).resolve_right h).resolve_left hab
  · rintro ⟨⟨⟨hd, ha⟩, ht, hk, hkn⟩, hp, hs, htr⟩
    have hb : ∀ a ∈ U, a < n := fun a h => List.mem_range.mp (hp.mem_iff.mp h)
    refine ⟨hd, ?_, hk, hkn, hp.nodup_iff.mpr List.nodup_range,
      hp.length_eq.trans List.length_range, hb, ?_, hs, htr⟩
    · intro e he
      obtain ⟨h₁, h₂, h₃⟩ := ha e he
      have hn : (e.2, e.1) ∉ E := (ht _ h₁ _ h₂ h₃).mp he
      simp [arcOk, h₁, h₂, h₃, hn]
    · intro a ha b hb'
      by_cases h : a = b
      · exact Or.inl (Or.inl h)
      by_cases hr : (b, a) ∈ E
      · exact Or.inr hr
      exact Or.inl (Or.inr ((ht a (hb a ha) b (hb b hb') h).mpr hr))

-- Transitivity along a surviving closed walk would give a loop.
private theorem check_sound {i : Instance} {w : Certificate} (h : check i w = true) :
    WellFormed i ∧ FeedbackVertexSetDirectedFeasible i := by
  obtain ⟨hw, hp, hs, ht⟩ := check_iff.mp h
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∈ w.1
  refine ⟨hw, S, ?_, ?_⟩
  · have hmap : Set.MapsTo Fin.val (S : Set (Fin i.1)) (w.1.toFinset : Set ℕ) := by
      intro v hv
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    exact (Finset.card_le_card_of_injOn _ hmap Fin.val_injective.injOn).trans
      ((List.toFinset_card_le _).trans hs)
  · intro m f hf
    by_contra! hmiss
    have mem (j) : (f j).val ∈ w.2 := by
      have hmem := hp.mem_iff.mpr (List.mem_range.mpr (f j).isLt)
      exact (List.mem_append.mp hmem).resolve_left fun h =>
        hmiss j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have path (j : Fin (m + 1)) : Arc i (f 0) (f j.succ) := by
      induction j using Fin.induction with
      | zero => exact hf.2 0
      | succ j ih =>
        rw [Fin.succ_castSucc] at ih
        exact transOk_iff.mp ht _ (mem 0) _ (mem _) _ (mem _) ih (hf.2 j.succ)
    have loop := path (Fin.last m)
    rw [Fin.succ_last, ← hf.1] at loop
    exact (hw.1.2 _ loop).2.2 rfl

private noncomputable def members {n : ℕ} (S : Finset (Fin n)) := S.toList.map Fin.val

-- Any failure of transitivity in a tournament produces a directed triangle.
private theorem check_complete {i : Instance} (hw : WellFormed i) {S : Finset (Fin i.1)}
    (hs : S.card ≤ i.2.2) (hit : ∀ m (f : Fin (m + 2) → Fin i.1),
      SimpleGraph.IsDirectedCycle (Arc i) m f → ∃ j, f j ∈ S) :
    check i (members S, members Sᶜ) = true := by
  refine check_iff.mpr ⟨hw, ?_, by simpa [members] using hs, transOk_iff.mpr ?_⟩
  · change (members S ++ members Sᶜ).Perm (List.range i.1)
    have hun : (S.toList ++ Sᶜ.toList).Nodup := by
      refine List.Nodup.append S.nodup_toList Sᶜ.nodup_toList ?_
      simp [List.disjoint_left]
    have hd : (members S ++ members Sᶜ).Nodup := by
      simpa [members] using hun.map Fin.val_injective
    apply (List.perm_ext_iff_of_nodup hd List.nodup_range).mpr
    intro a
    simp only [members, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_compl,
      List.mem_range]
    constructor
    · rintro (⟨v, -, rfl⟩ | ⟨v, -, rfl⟩) <;> exact v.isLt
    · intro ha
      by_cases h : (⟨a, ha⟩ : Fin i.1) ∈ S
      · exact Or.inl ⟨_, h, rfl⟩
      · exact Or.inr ⟨_, h, rfl⟩
  · intro a ha b hb c hc hab hbc
    simp only [members, List.mem_map, Finset.mem_toList, Finset.mem_compl] at ha hb hc
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    obtain ⟨z, hz, rfl⟩ := hc
    have hne : u.val ≠ z.val := by
      intro he
      have := Fin.ext he
      subst z
      exact (hw.2.1 _ u.isLt _ v.isLt (hw.1.2 _ hab).2.2).mp hab hbc
    apply (hw.2.1 _ u.isLt _ z.isLt hne).mpr
    intro hzu
    have hcyc : SimpleGraph.IsDirectedCycle (Arc i) 2 ![u, v, z, u] := by
      refine ⟨rfl, ?_⟩
      intro j
      fin_cases j
      · exact hab
      · exact hbc
      · exact hzu
    obtain ⟨j, hj⟩ := hit _ _ hcyc
    fin_cases j
    · exact hu hj
    · exact hv hj
    · exact hz hj
    · exact hu hj

private theorem certificate_bound {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (S : Finset (Fin i.1)) :
    (bitEncode (members S, members Sᶜ)).length ≤ 10 * (x.length + 1) ^ 2 := by
  have hbank : BanksWinner.WellFormed (i.1, i.2.1, 0) := by
    refine ⟨hw.1.1, ?_, ?_, hw.2.2.1.trans_le hw.2.2.2⟩
    · intro e he
      obtain ⟨ha, hb, hn⟩ := hw.1.2 e he
      exact ⟨ha, hb, hn, (hw.2.1 _ ha _ hb hn).mp he⟩
    · intro a ha b hb hne
      exact or_iff_not_imp_right.mpr (hw.2.1 a ha b hb hne).mpr
  have hv : i.1 ≤ i.2.1.length + 1 :=
    BanksWinner.vertices_le_arcs (i := (i.1, i.2.1, 0)) hbank
  have hn := hv.trans (Nat.succ_le_succ (decoded_middle_list_length_le hx))
  have bound (T : Finset (Fin i.1)) :
      (bitEncode (members T)).length ≤ (x.length + 1) * (2 * (x.length + 1) + 1) := by
    apply bounded_nat_list_encode_length_le
    · exact le_trans (by simpa [members] using T.card_le_univ : (members T).length ≤ i.1) hn
    · intro a ha
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
      exact v.isLt.trans_le hn
  change (delimit (bitEncode (members S)) ++ bitEncode (members Sᶜ)).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith [bound S, bound Sᶜ]

/-! ### Polynomial-time tests on successfully decoded fields -/

-- `Field` lets a loop keep its enclosing context, and `Test` composes the checks without
-- assuming the raw codes read by the machine are canonical.
section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Field (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → bitDecode (g s) = some (f a)

private def Test (f : α → Bool) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → g s = f a

private theorem input (α : Type) [BitstringEncoding α] : Field (fun a : α => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Field.left {f : α → β × γ} (h : Field f) : Field (fun a => (f a).1) := by
  obtain ⟨g, hg, hd⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s a hs => (decode_pair_fields (hd s a hs)).1⟩

private theorem Field.right {f : α → β × γ} (h : Field f) : Field (fun a => (f a).2) := by
  obtain ⟨g, hg, hd⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s a hs => (decode_pair_fields (hd s a hs)).2⟩

-- Retain a field when a loop variable of type `γ` is added.
private theorem Field.up {f : α → β} (h : Field f) (γ : Type) [BitstringEncoding γ] :
    Field (fun a : α × γ => f a.1) := by
  obtain ⟨g, hg, hd⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun s a hs => hd _ _ (decode_pair_fields hs).1⟩

private theorem Field.join {f g : α → List ℕ} (hf : Field f) (hg : Field g) :
    Field (fun a => f a ++ g a) := by
  obtain ⟨u, hu, du⟩ := hf
  obtain ⟨v, hv, dv⟩ := hg
  refine ⟨_, polyAppend hu hv, fun s a h => ?_⟩
  have h₁ := du s a h
  have h₂ := dv s a h
  rw [decode_list_nat] at h₁ h₂ ⊢
  obtain ⟨xs, hx, ex⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨ys, hy, ey⟩ := Option.map_eq_some_iff.mp h₂
  rw [blocks_decode_sound hx, blocks_decode_sound hy, ← List.flatten_append, ← List.map_append,
    undelimitBlocks_flatten_delimit, Option.map_some, List.map_append, ex, ey]

private theorem Test.bin (op : Bool → Bool → Bool) {f g : α → Bool} (hf : Test f) (hg : Test g) :
    Test (fun a => op (f a) (g a)) := by
  obtain ⟨u, hu, du⟩ := hf
  obtain ⟨v, hv, dv⟩ := hg
  exact ⟨_, combine op hu hv, fun s a h => congrArg₂ op (du s a h) (dv s a h)⟩

private theorem Test.neg {f : α → Bool} (hf : Test f) : Test (fun a => !f a) :=
  hf.bin (fun x _ => !x) hf

private theorem Field.all {xs : α → List β} (hxs : Field xs) {p : α × β → Bool}
    (hp : Test p) : Test (fun a => (xs a).all fun b => p (a, b)) := by
  obtain ⟨g, hg, dg⟩ := hxs
  obtain ⟨u, hu, du⟩ := hp
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun c r => u (delimit c ++ r))
    ((polyPack polyFirstFrame polyAfterFrame).comp hu) hid hg, fun s a h => ?_⟩
  refine allF_decode (dg s a h) fun r b hb => du _ _ ?_
  simp [bitDecode_prod_eq, undelimit_delimit, h, hb]

private theorem Field.lt {f g : α → ℕ} (hf : Field f) (hg : Field g) :
    Test (fun a => decide (f a < g a)) := by
  obtain ⟨u, hu, du⟩ := hf
  obtain ⟨v, hv, dv⟩ := hg
  refine ⟨_, polyNatLt hu hv, fun s a h => ?_⟩
  rw [Option.some.inj (du s a h), Option.some.inj (dv s a h)]

private theorem Field.eq {f g : α → ℕ} (hf : Field f) (hg : Field g) :
    Test (fun a => decide (f a = g a)) := by
  obtain ⟨u, hu, du⟩ := hf
  obtain ⟨v, hv, dv⟩ := hg
  refine ⟨_, polyNatEq hu hv, fun s a h => ?_⟩
  rw [Option.some.inj (du s a h), Option.some.inj (dv s a h)]

private theorem Field.lengthEq {xs : α → List ℕ} {n : α → ℕ} (hx : Field xs) (hn : Field n) :
    Test (fun a => decide ((xs a).length = n a)) := by
  obtain ⟨u, hu, du⟩ := hx
  obtain ⟨v, hv, dv⟩ := hn
  refine ⟨_, polyFrameCountEq hv hu, fun s a h => ?_⟩
  rw [frameCountEq_decode (du s a h), Option.some.inj (dv s a h)]

private theorem Field.longer {xs : α → List ℕ} {n : α → ℕ} (hx : Field xs) (hn : Field n) :
    Test (fun a => decide (n a < (xs a).length)) := by
  obtain ⟨u, hu, du⟩ := hx
  obtain ⟨v, hv, dv⟩ := hn
  refine ⟨_, polyFrameLt hv hu, fun s a h => ?_⟩
  rw [frameLt_decode (du s a h), Option.some.inj (dv s a h)]

private theorem Field.arc {es : α → List (ℕ × ℕ)} {a b : α → ℕ} (he : Field es)
    (ha : Field a) (hb : Field b) : Test (fun x => (es x).contains (a x, b x)) := by
  have e := (input (α × ℕ × ℕ)).right
  have h := he.all ((Test.bin Bool.and (e.left.eq (ha.up (ℕ × ℕ)))
    (e.right.eq (hb.up (ℕ × ℕ)))).neg)
  convert h.neg using 1
  funext x
  rw [← List.any_beq', List.any_eq_not_all_not]
  congr 1

-- The scanner used by BANKS WINNER starts in the copying state for a single natural
-- and in the framed state for an arc. Its scan lemmas there use a file-local import.
private theorem canonical_codes :
    (∀ p (n : ℕ), bitDecode p = some n →
      scan canonStep canonFinish (true, false, none) p = bitEncode n) ∧
    (∀ p (e : ℕ × ℕ), bitDecode p = some e →
      scan canonStep canonFinish (false, false, none) p = bitEncode e) := by
  have copy (p : Bits) (l : Option Bool) : scan canonStep canonFinish (true, false, l) p =
      p ++ closeBit (p.getLast?.or l) := by
    induction p generalizing l with
    | nil => rfl
    | cons b p ih => simp [scan, canonStep, ih, List.getLast?_cons]
  have nat (p : Bits) : scan canonStep canonFinish (true, false, none) p =
      bitEncode (decodeNat p) := by rw [copy, Option.or_none, append_closeBit]
  refine ⟨fun p n h => (nat p).trans (congrArg bitEncode (Option.some.inj h)), ?_⟩
  rintro p ⟨a, b⟩ h
  obtain ⟨q, r, rfl, hq, hr⟩ := decoded_pair_parts h
  have pair (s : Bits) (l : Option Bool) :
      scan canonStep canonFinish (false, false, l) (delimit s ++ r) =
        delimit (s ++ closeBit (s.getLast?.or l)) ++ bitEncode b := by
    induction s generalizing l with
    | nil => simp [delimit, scan, canonStep, nat, Option.some.inj hr]
    | cons b s ih => simp [delimit, scan, canonStep, ih, List.getLast?_cons]
  rw [pair, Option.or_none, append_closeBit, Option.some.inj hq]
  rfl

-- Re-encode each payload before testing its multiplicity, not the multiplicity of its raw bits.
private theorem Field.nodup [DecidableEq β] {xs : α → List β} (hxs : Field xs)
    (mode : Bool) (hs : ∀ p (b : β), bitDecode p = some b →
      scan canonStep canonFinish (mode, false, none) p = bitEncode b) :
    Test (fun a => decide (xs a).Nodup) := by
  obtain ⟨g, hg, dg⟩ := hxs
  have codes := hg.comp (polyFrameMap canonStep canonFinish (mode, false, none))
  refine ⟨_, (polyPair codes (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false), fun s a h => ?_⟩
  have hd := dg s a h
  change (undelimitBlocks (g s)).bind (List.mapM bitDecode) = some (xs a) at hd
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp hd
  have hmapped : (ps.map fun p => delimit (scan canonStep canonFinish (mode, false, none) p)) =
      ((xs a).map bitEncode).map delimit := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_map_right_iff]
    exact (List.mapM_eq_some_iff_forall₂.mp hm).imp fun p b hb => congrArg delimit (hs p b hb)
  simp only [Function.comp_apply, blocks_decode_sound hp, frameMap_frames, hmapped,
    FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  have hinj : Function.Injective (bitEncode (α := β)) := by
    intro x y he
    simpa using congrArg (bitDecode (α := β)) he
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_eq_one, List.all_eq_true]
  refine forall_congr' fun p => forall_congr' fun hmem => ?_
  have hpos := List.count_pos_iff.mpr hmem
  simp only [beq_iff_eq, decide_eq_false_iff_not, List.length_cons, List.length_nil]
  omega

end

private theorem polyCheck : Test (fun q : Instance × Certificate => check q.1 q.2) := by
  let D := Instance × Certificate
  have q := input D
  have n := q.left.left
  have E := q.left.right.left
  have k := q.left.right.right
  have S := q.right.left
  have X := q.right.right
  have U := S.join X
  have zero : Field (fun _ : D => (0 : ℕ)) :=
    ⟨_, polyConst [], fun _ _ _ => rfl⟩
  have e := (input (D × ℕ × ℕ)).right
  have nl := n.up (ℕ × ℕ)
  have arcs := E.all (Test.bin Bool.and (Test.bin Bool.and (Test.bin Bool.and
    (e.left.lt nl) (e.right.lt nl)) (e.left.eq e.right).neg)
    ((E.up (ℕ × ℕ)).arc e.right e.left).neg)
  have a := (input (D × ℕ)).right
  have b := (input ((D × ℕ) × ℕ)).right
  have c := (input (((D × ℕ) × ℕ) × ℕ)).right
  have E₂ := (E.up ℕ).up ℕ
  have complete := U.all ((U.up ℕ).all (Test.bin Bool.or (Test.bin Bool.or
    ((a.up ℕ).eq b) (E₂.arc (a.up ℕ) b)) (E₂.arc b (a.up ℕ))))
  have E₃ := E₂.up ℕ
  have a₃ := (a.up ℕ).up ℕ
  have b₃ := b.up ℕ
  have transitive := X.all ((X.up ℕ).all (((X.up ℕ).up ℕ).all (Test.bin Bool.or
    (Test.bin Bool.or (E₃.arc a₃ b₃).neg (E₃.arc b₃ c).neg) (E₃.arc a₃ c))))
  have valid := Test.bin Bool.and (Test.bin Bool.and (Test.bin Bool.and
    (E.nodup false canonical_codes.2) arcs) (zero.lt k)) (n.lt k).neg
  have perm := Test.bin Bool.and (Test.bin Bool.and (Test.bin Bool.and valid
    (U.nodup true canonical_codes.1)) (U.lengthEq n)) (U.all (a.lt (n.up ℕ)))
  exact Test.bin Bool.and (Test.bin Bool.and (Test.bin Bool.and perm complete)
    (S.longer k).neg) transitive

/-- Checks a bit-encoded tournament instance and certificate, rejecting decoding failures. -/
public def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode q.1, bitDecode q.2 with
  | some i, some w => check i w
  | _, _ => false

private theorem polyVerify : IsPolyTime verify := by
  obtain ⟨g, hg, he⟩ := polyCheck
  have readBits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp readBits
  have w := polyAfterFrame.comp readBits
  have inst : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat)
  have ns := polyDecodable_list polyDecodable_nat
  have cert : PolyDecodable Certificate := polyDecodable_prod ns ns
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w))
    ((polyPack x w).comp hg)) ?_
  rintro ⟨s, t⟩
  have hp : bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t := rfl
  simp only [Function.comp_apply, hp, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]
  cases hs : bitDecode (α := Instance) s with
  | none => simp
  | some i =>
    cases ht : bitDecode (α := Certificate) t with
    | none => simp
    | some v =>
      have hd : bitDecode (delimit s ++ t) = some (i, v) := by
        rw [bitDecode_prod_eq, undelimit_delimit]
        simp [hs, ht]
      exact he _ _ hd

/-- **FEEDBACK VERTEX SET belongs to NP on tournaments.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetTournaments_mem_NP :
    feedbackVertexSetTournamentsDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [feedbackVertexSetTournamentsDec, hx, verify]
  | some i =>
    simp only [feedbackVertexSetTournamentsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hs, hit⟩
      refine ⟨bitEncode (members S, members Sᶜ), ?_, ?_⟩
      · simpa using certificate_bound hx hw S
      · simpa [verify, hx] using check_complete hw hs hit
    · rintro ⟨w, -, hv⟩
      cases hd : bitDecode (α := Certificate) w with
      | none => simp [verify, hx, hd] at hv
      | some v => exact check_sound (w := v) (by simpa [verify, hx, hd] using hv)

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments
