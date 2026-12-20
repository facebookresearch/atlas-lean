/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolarDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKMemNP
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# PARTITION INTO CLIQUES on monopolar graphs belongs to NP

The certificate consists of a list `B` for the cluster side, a count `d` and a list of `d`
assignments to clique representatives. The verifier checks that `B` meets every edge and that
every two-step walk inside `B` with distinct endpoints has a shortcut. It also checks the
star assignments and the equation `K + d = n` on the decoded numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolar

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PartitionIntoCliques (PartitionIntoCliquesInstance WellFormed Graph)
open PartitionIntoCliquesMaxDegree (Pairs linked stars stars_of_feasible feasible_of_stars)
open MinimumKConnectedSubgraphFixedK (Bits Test fieldId fieldConst)
open MinimumKConnectedSubgraphFixedK renaming Field → RawField
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private def ClusterSide (E : Pairs) (B : List ℕ) : Prop :=
  (∀ e ∈ E, e.1 ∈ B ∨ e.2 ∈ B) ∧
    ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, linked E u v → linked E v w → u ≠ w → linked E u w

private theorem monopolar_of_side {i : PartitionIntoCliquesInstance} {B : List ℕ}
    (h : ClusterSide i.2.1 B) : IsMonopolar (Graph i) := by
  rw [isMonopolar_iff]
  let A : Set (Fin i.1) := {v | v.val ∉ B}
  refine ⟨A, ?_, ?_⟩
  · intro u hu v hv _ huv
    rcases huv.2 with e | e
    · exact (h.1 _ e).elim hu hv
    · exact (h.1 _ e).elim hv hu
  · have mem (v : ↥(Aᶜ)) : v.val.val ∈ B := not_not.mp v.property
    intro u w ne reach
    rw [SimpleGraph.reachable_iff_reflTransGen] at reach
    induction reach with
    | refl => exact (ne rfl).elim
    | @tail v w _ hvw ih =>
      by_cases e : u = v
      · exact e.symm ▸ hvw
      · have hn : u.val.val ≠ w.val.val := fun he => ne (Subtype.ext (Fin.ext he))
        exact ⟨fun he => ne (Subtype.ext he),
          h.2 _ (mem u) _ (mem v) _ (mem w) (ih e).2 hvw.2 hn⟩

private theorem short_side {x : Bits} {i : PartitionIntoCliquesInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hm : IsMonopolar (Graph i)) :
    ∃ B, ClusterSide i.2.1 B ∧ (bitEncode B).length ≤ 6 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨A, hi, hc⟩ := (isMonopolar_iff _).mp hm
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  let B := ends.filter fun a => decide (∃ v : ↥(Aᶜ), v.val.val = a)
  have mem (a : ℕ) : a ∈ B ↔ a ∈ ends ∧ ∃ v : ↥(Aᶜ), v.val.val = a := by simp [B]
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨hu, hv, hne, -⟩ := hw.1.2 e he
    let u : Fin i.1 := ⟨e.1, hu⟩
    let v : Fin i.1 := ⟨e.2, hv⟩
    by_cases ha : u ∈ A
    · have hn : v ∉ A := fun hb => hi ha hb (fun h => hne (congrArg Fin.val h))
        ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
      exact Or.inr ((mem _).mpr ⟨List.mem_append_right _ (List.mem_map_of_mem he), ⟨v, hn⟩, rfl⟩)
    · exact Or.inl ((mem _).mpr ⟨List.mem_append_left _ (List.mem_map_of_mem he), ⟨u, ha⟩, rfl⟩)
  · intro a ha b hb c hd hab hbc hne
    obtain ⟨u, rfl⟩ := ((mem a).mp ha).2
    obtain ⟨v, rfl⟩ := ((mem b).mp hb).2
    obtain ⟨w, rfl⟩ := ((mem c).mp hd).2
    have reach (p q : ↥(Aᶜ)) (e : linked i.2.1 p.val q.val) :
        ((Graph i).induce Aᶜ).Reachable p q := by
      rcases eq_or_ne p q with rfl | h
      · exact .rfl
      · exact SimpleGraph.Adj.reachable ⟨fun he => h (Subtype.ext he), e⟩
    exact (hc u w (fun h => hne (congrArg (fun p : ↥(Aᶜ) => p.val.val) h))
      ((reach u v hab).trans (reach v w hbc))).2
  · have hn := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
    rw [Option.some.inj (decode_pair_fields hx).1] at hn
    have hf := length_frames x
    have hs := list_nat_encode_length_le B (x.length + 1) fun a ha => by
      obtain ⟨v, rfl⟩ := ((mem a).mp ha).2
      exact (Nat.size_le_size v.val.isLt.le).trans (by omega)
    have hl : B.length ≤ 2 * x.length := by
      refine List.filter_sublist.length_le.trans ?_
      have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
      simp only [ends, List.length_append, List.length_map]
      omega
    exact hs.trans ((Nat.mul_le_mul_right _ hl).trans (by nlinarith))

/-! ### The verifier on decoded data -/

private abbrev Certificate := List ℕ × ℕ × Pairs

private def Valid (i : PartitionIntoCliquesInstance) (w : Certificate) : Prop :=
  WellFormed i ∧ ClusterSide i.2.1 w.1 ∧ stars i.2.1 w.2.2 ∧
    w.2.2.length = w.2.1 ∧ i.2.2 + w.2.1 = i.1

private instance instDecidableValid (i : PartitionIntoCliquesInstance) (w : Certificate) :
    Decidable (Valid i w) := by
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  letI (a b : ℕ) : Decidable (linked i.2.1 a b) := by unfold linked; infer_instance
  letI : Decidable (ClusterSide i.2.1 w.1) := by unfold ClusterSide; infer_instance
  letI : Decidable (stars i.2.1 w.2.2) := by unfold stars; infer_instance
  unfold Valid
  infer_instance

private def verify (p : Bits × Bits) : Bool :=
  match bitDecode (α := PartitionIntoCliquesInstance) p.1, bitDecode (α := Certificate) p.2 with
  | some i, some w => decide (Valid i w)
  | _, _ => false

/-! ### Polynomial-time tests for the fields of the input and certificate -/

section Tests

variable {α : Type} [BitstringEncoding α] {E L : α → Pairs} {B : α → List ℕ} {u v n : α → ℕ}

-- `RawField` and `Test` are `Reads` and `Checks` of `DecodedInputTests` with explicit binders.
private theorem
    _root_.MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK.Field.lift
    {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ] {f : α → β} (h : RawField f) :
    RawField fun a : α × γ => f a.1 := by
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := DecodedInputTests.Reads.lift (γ := γ) ⟨F, hF, hf _ _⟩
  exact ⟨G, hG, fun _ _ => hg⟩

private theorem
    _root_.MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK.Field.mem
    (x : RawField u) (bs : RawField B) : Test fun a => u a ∈ B a := by
  obtain ⟨F, hF, hf⟩ := x
  obtain ⟨G, hG, hg⟩ := bs
  obtain ⟨P, hP, hp⟩ := DecodedInputTests.Checks.mem ⟨F, hF, hf _ _⟩ ⟨G, hG, hg _ _⟩
  exact ⟨P, hP, fun _ _ => hp⟩

private theorem testLinked (es : RawField E) (x : RawField u) (y : RawField v) :
    Test fun a => linked (E a) (u a) (v a) :=
  (x.edge y es).or (y.edge x es)

private theorem testNodup (es : RawField E) : Test fun a => (E a).Nodup := by
  obtain ⟨_, p, h⟩ := es
  exact ⟨_, BanksWinner.polyNodupRaw false p, fun s a ha => by
    rw [BanksWinner.nodupRaw_pair (h s a ha), decide_eq_true_eq]⟩

private theorem testSum (x : RawField u) (y : RawField v) (z : RawField n) :
    Test fun a => u a + v a = n a := by
  obtain ⟨_, p, hp⟩ := x
  obtain ⟨_, q, hq⟩ := y
  obtain ⟨_, r, hr⟩ := z
  refine ⟨_, ResourceConstrainedScheduling.polyAddEq p q r, fun s a ha => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (hp s a ha), Option.some.inj (hq s a ha),
    Option.some.inj (hr s a ha)]

private theorem testSide (es : RawField E) (bs : RawField B) :
    Test fun a => ClusterSide (E a) (B a) := by
  have e := (fieldId (A := α × (ℕ × ℕ))).snd
  have cover := es.all ((e.fst.mem bs.lift).or (e.snd.mem bs.lift))
  have t := fieldId (A := ((α × ℕ) × ℕ) × ℕ)
  have x := t.fst.fst.snd
  have y := t.fst.snd
  have z := t.snd
  have xy := testLinked es.lift.lift.lift x y
  have yz := testLinked es.lift.lift.lift y z
  have xz := testLinked es.lift.lift.lift x z
  have close := bs.all (bs.lift.all (bs.lift.lift.all
    (xy.not.or (yz.not.or ((x.eq z).or xz)))))
  simpa only [ClusterSide, ne_eq, imp_iff_not_or, not_not] using cover.and close

private theorem testStars (es : RawField E) (ls : RawField L) :
    Test fun a => stars (E a) (L a) := by
  have t := fieldId (A := (α × (ℕ × ℕ)) × (ℕ × ℕ))
  have p := t.fst.snd
  have q := t.snd
  -- Distinct pairs with a unique target per key are exactly the lists with distinct keys.
  have unique := ls.all (ls.lift.all ((p.fst.eq q.fst).not.or (p.snd.eq q.snd)))
  have keys : Test fun a => ((L a).map Prod.fst).Nodup := by
    convert (testNodup ls).and unique using 1
    funext a
    apply propext
    constructor
    · intro h
      exact ⟨List.Nodup.of_map _ h, fun _ he _ hf => imp_iff_not_or.mp fun hfst =>
        congrArg Prod.snd (List.inj_on_of_nodup_map h he hf hfst)⟩
    · exact fun ⟨h, hp⟩ => h.map_on fun e he f hf hfst =>
        Prod.ext hfst ((hp e he f hf).resolve_left (not_not.mpr hfst))
  have e := (fieldId (A := α × (ℕ × ℕ))).snd
  have same := (p.snd.eq q.snd).not.or ((p.fst.eq q.fst).or
    (testLinked es.lift.lift p.fst q.fst))
  have rows := ls.all ((testLinked es.lift e.fst e.snd).and
    (ls.lift.all ((p.snd.eq q.fst).not.and same)))
  simpa only [stars, ne_eq, imp_iff_not_or, not_not] using keys.and rows

end Tests

private theorem testValid : Test fun p : PartitionIntoCliquesInstance × Certificate =>
    Valid p.1 p.2 := by
  have t := fieldId (A := PartitionIntoCliquesInstance × Certificate)
  have n := t.fst.fst
  have es := t.fst.snd.fst
  have k := t.fst.snd.snd
  have d := t.snd.snd.fst
  have ls := t.snd.snd.snd
  have e := (fieldId (A := (PartitionIntoCliquesInstance × Certificate) × (ℕ × ℕ))).snd
  have edges := es.all ((e.fst.lt n.lift).and ((e.snd.lt n.lift).and
    ((e.fst.eq e.snd).not.and (e.snd.edge e.fst es.lift).not)))
  have wf := ((testNodup es).and edges).and (((fieldConst 0).lt k).and (n.lt k).not)
  simpa only [Valid, WellFormed, not_lt, ne_eq] using wf.and ((testSide es t.snd.fst).and
    ((testStars es ls).and ((ls.count d).and (testSum k d n))))

private theorem polyVerify : IsPolyTime verify := by
  obtain ⟨T, ht, spec⟩ := testValid
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs polyDecodable_nat)
  have hc := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_prod polyDecodable_nat pairs)
  have hp := combine Bool.and (combine Bool.and (hi _ x) (hc _ w)) ((polyPack x w).comp ht)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hp fun ⟨s, r⟩ => ?_
  rw [show bitEncode (s, r) = delimit (bitEncode s) ++ bitEncode r from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]
  cases hs : bitDecode (α := PartitionIntoCliquesInstance) s with
  | none => simp
  | some i =>
    cases hr : bitDecode (α := Certificate) r with
    | none => simp
    | some c =>
      rw [Option.isSome_some, Option.isSome_some, Bool.true_and, Bool.true_and,
        Bool.eq_iff_iff, decide_eq_true_eq]
      exact spec _ (i, c) (by simp [GraphColoring.Verification.Top.decode_delimit_append, hs, hr])

/-- **PARTITION INTO CLIQUES on monopolar graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesMonopolar_mem_NP :
    partitionIntoCliquesMonopolarDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 30 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  rw [partitionIntoCliquesMonopolarDec_iff]
  cases hx : bitDecode (α := PartitionIntoCliquesInstance) x with
  | none => simp [verify, hx]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨hw, hm, hf⟩
      obtain ⟨B, hb, hsize⟩ := short_side hx hw hm
      obtain ⟨L, hl, hstar⟩ := stars_of_feasible hw hf
      refine ⟨bitEncode (B, L.length, L), ?_, ?_⟩
      · have hs := PartitionIntoCliquesMaxDegree.short hx hw hstar hl
        change (delimit (bitEncode B) ++ bitEncode (L.length, L)).length ≤ _
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have : 0 < (x.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
        omega
      · simp only [verify, hx, bitDecode_bitEncode, decide_eq_true_eq]
        exact ⟨hw, hb, hstar, rfl, hl⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hx, hw] at hv
      | some c =>
        simp only [verify, hx, hw, decide_eq_true_eq] at hv
        obtain ⟨hi, hb, hs, hd, he⟩ := hv
        exact ⟨hi, monopolar_of_side hb, feasible_of_stars hi hs (hd.symm ▸ he)⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolar
