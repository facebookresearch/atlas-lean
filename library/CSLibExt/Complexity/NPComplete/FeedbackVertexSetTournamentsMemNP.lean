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
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import Mathlib.Data.Fin.VecNotation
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
open BanksWinner (arcOk transOk transOk_iff)
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.PolyTimeKit (Decodable)
open DecodedInputTests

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

-- Count canonical payloads, since distinct binary strings can decode to the same entry.
private theorem checkNodup {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    [Decodable β] {xs : α → List β} (hxs : Reads xs) : Checks (fun a => (xs a).Nodup) := by
  obtain ⟨g, hg, dg⟩ := hxs
  obtain ⟨c, hc, ec⟩ := Decodable.canon (α := List β)
  refine ⟨_, (polyPair (hg.comp hc) (PolyTime.const [true, true])).comp
    (FrameCount.isPolyTime_countCheck false), fun h => ?_⟩
  simp only [Function.comp_apply, ec _ _ (dg h), PolyRaw.encode_list, FrameCount.countCheck,
    undelimitBlocks_flatten_delimit]
  have hinj : Function.Injective (bitEncode (α := β)) := by
    intro x y he
    simpa using congrArg (bitDecode (α := β)) he
  rw [← List.nodup_map_iff hinj, List.nodup_iff_count_eq_one, List.all_eq_true]
  refine forall_congr' fun p => forall_congr' fun hmem => ?_
  have hpos := List.count_pos_iff.mpr hmem
  simp only [beq_iff_eq, decide_eq_false_iff_not, List.length_cons, List.length_nil]
  omega

private theorem polyCheck : Checks (fun q : Instance × Certificate => check q.1 q.2 = true) := by
  have q := Reads.self (α := Instance × Certificate)
  have E := q.fst.snd.fst
  have n := q.fst.fst
  have k := q.fst.snd.snd
  have S := q.snd.fst
  have X := q.snd.snd
  have U : Reads (fun z : Instance × Certificate => z.2.1 ++ z.2.2) := by
    obtain ⟨f, hf, ef⟩ := q.snd
    obtain ⟨c, hc, ec⟩ := Decodable.canon (α := Certificate)
    obtain ⟨g, hg, eg⟩ := PolyRaw.append (PolyRaw.fst (α := List ℕ) (β := List ℕ)) PolyRaw.snd
    refine ⟨_, (hf.comp hc).comp hg, fun h => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, ec _ _ (ef h), eg, bitDecode_bitEncode]
  simp only [check, arcOk, transOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, List.contains_iff_mem, not_lt,
    and_assoc]
  apply Checks.and (checkNodup E)
  apply Checks.and
  · apply Checks.all E
    have e := (Reads.self (α := (Instance × Certificate) × ℕ × ℕ)).snd
    exact (Checks.lt e.fst n.lift).and ((Checks.lt e.snd n.lift).and
      ((Checks.eq e.fst e.snd).not.and (Checks.edge E.lift e.snd e.fst).not))
  apply Checks.and (Checks.lt (Reads.const 0) k)
  apply Checks.and (by simpa only [not_lt] using (Checks.lt n k).not)
  apply Checks.and (checkNodup U)
  apply Checks.and (Checks.lengthEq U n)
  apply Checks.and
  · apply Checks.all U
    exact Checks.lt Reads.self.snd n.lift
  apply Checks.and
  · apply Checks.all U
    apply Checks.all U.lift
    have r := Reads.self (α := ((Instance × Certificate) × ℕ) × ℕ)
    exact ((Checks.eq r.fst.snd r.snd).or (Checks.edge E.lift.lift r.fst.snd r.snd)).or
      (Checks.edge E.lift.lift r.snd r.fst.snd)
  apply Checks.and (Checks.lengthLe S k)
  apply Checks.all X
  apply Checks.all X.lift
  apply Checks.all X.lift.lift
  have r := Reads.self (α := (((Instance × Certificate) × ℕ) × ℕ) × ℕ)
  have a := r.fst.fst.snd
  have b := r.fst.snd
  have c := r.snd
  exact ((Checks.edge E.lift.lift.lift a b).not.or (Checks.edge E.lift.lift.lift b c).not).or
    (Checks.edge E.lift.lift.lift a c)

/-- Checks a bit-encoded tournament instance and certificate, rejecting decoding failures. -/
public def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode q.1, bitDecode q.2 with
  | some i, some w => check i w
  | _, _ => false

/-- **FEEDBACK VERTEX SET belongs to NP on tournaments.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetTournaments_mem_NP :
    feedbackVertexSetTournamentsDec ∈ Cslib.Complexity.NP := by
  have p := polyDecodable_nat
  have ns := polyDecodable_list p
  have hi : PolyDecodable Instance := polyDecodable_prod p
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod p p)) p)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ FeedbackVertexSetDirectedFeasible i)
    (check := fun i w => check i w = true) hi (polyDecodable_prod ns ns)
    (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) (fun x => ?_) polyCheck
    (fun _ _ h => check_sound h) (fun _ _ hx hg => ?_)
  · cases h : bitDecode (α := Instance) x <;> simp [feedbackVertexSetTournamentsDec, h]
  · obtain ⟨hw, S, hs, hit⟩ := hg
    exact ⟨_, check_complete hw hs hit, by simpa using certificate_bound hx hw S⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments
