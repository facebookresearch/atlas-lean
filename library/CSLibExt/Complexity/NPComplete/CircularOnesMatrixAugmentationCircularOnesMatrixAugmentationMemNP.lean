/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Data.Fintype.Prod
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

public import CSLibExt.Complexity.NPComplete.CircularOnesSubmatrixMemNP
public import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# CIRCULAR ONES MATRIX AUGMENTATION belongs to NP

The theorem `circularOnesMatrixAugmentation_mem_NP` proves membership in NP with a certificate
of ranked columns, row indices and changed cells. Its framed-list verifier checks the matrix
shape, the change budget and consecutive ones or consecutive zeros in each row.

The certificate has a cubic size bound in the encoded input length. With no rows, a constant
certificate avoids any bound on the number of columns.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation

open MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation

/-- A matrix `B` with rows `Fin m` and columns `Fin n` has the circular ones property: some
permutation `σ` of the columns makes, in every row of the permuted matrix, the `1`'s
consecutive or the `0`'s consecutive. -/
def HasCircularOnes {m n : ℕ} (B : Fin m → Fin n → Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ r : Fin m,
    CircularOnesSubmatrix.EntriesConsecutive (List.ofFn (B r)) σ true ∨
      CircularOnesSubmatrix.EntriesConsecutive (List.ofFn (B r)) σ false

/-- Some matrix `A'` (`B`) that agrees with `A` except at `K` or fewer entries where `A` has a
`0` and `A'` has a `1` has the circular ones property. -/
def CircularOnesMatrixAugmentationFeasible
    (i : ConsecutiveOnesMatrixAugmentationInstance) : Prop :=
  ∃ B : Fin i.2.1.length → Fin i.1 → Bool,
    (∀ r c, entry i r c = true → B r c = true) ∧
      (Finset.univ.filter fun p : Fin i.2.1.length × Fin i.1 =>
        entry i p.1 p.2 = false ∧ B p.1 p.2 = true).card ≤ i.2.2 ∧
      HasCircularOnes B

open Classical in
/-- CIRCULAR ONES MATRIX AUGMENTATION as a decision problem over bitstrings. -/
noncomputable def circularOnesMatrixAugmentationDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ConsecutiveOnesMatrixAugmentationInstance) x with
  | some i => decide (ConsecutiveOnesMatrixAugmentation.WellFormed i ∧
      CircularOnesMatrixAugmentationFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (Decodable size_le_self)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise)

private abbrev Certificate := ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

private def augmented (i : ConsecutiveOnesMatrixAugmentationInstance) (d : List (ℕ × ℕ))
    (r c : ℕ) : Bool :=
  (i.2.1.getD r []).getD c false || decide ((r, c) ∈ d)

private def interval (i : ConsecutiveOnesMatrixAugmentationInstance) (d : List (ℕ × ℕ)) (u : List
    (ℕ × ℕ)) (r : ℕ) (b : Bool) : Bool :=
  u.all fun p => u.all fun q => u.all fun t =>
    decide (q.1 < p.1) || decide (t.1 < q.1) || !(augmented i d r p.2 == b) ||
      !(augmented i d r t.2 == b) || (augmented i d r q.2 == b)

private theorem interval_iff {i : ConsecutiveOnesMatrixAugmentationInstance} {d : List (ℕ × ℕ)}
    {u : List (ℕ × ℕ)} {r : ℕ} {b : Bool} :
    interval i d u r b = true ↔
      ∀ p ∈ u, ∀ q ∈ u, ∀ t ∈ u, p.1 ≤ q.1 → q.1 ≤ t.1 →
        augmented i d r p.2 = b → augmented i d r t.2 = b → augmented i d r q.2 = b := by
  simp [interval, imp_iff_not_or, or_assoc]

private def abstractCheck (i : ConsecutiveOnesMatrixAugmentationInstance)
    (v : Certificate) : Bool :=
  (i.2.1.all (fun a => decide (a.length = i.1)) && decide (0 < i.2.2)) &&
    (decide (i.2.1.length = 0) ||
      (decide (v.1 = i.2.1.length) && decide (v.2.1.length = v.1) &&
        (decide (v.2.1 = []) || ascending id v.2.1 v.1) &&
        decide (v.2.2.1.length = i.1) &&
        (decide (v.2.2.1 = []) || ascending Prod.fst v.2.2.1 (i.1, 0)) &&
        v.2.2.1.all (fun p => decide (p.2 < i.1) && v.2.2.1.all fun q =>
          !decide (p.2 = q.2) || decide (p.1 = q.1)) &&
        decide (v.2.2.2.length ≤ i.2.2) &&
        v.2.1.all fun r => interval i v.2.2.2 v.2.2.1 r true ||
          interval i v.2.2.2 v.2.2.1 r false))

private theorem sorted_facts {α : Type} {l : List α} {s : α} {key : α → ℕ}
    (h : l = [] ∨ ascending key l s = true) :
    (l.map key).Pairwise (· < ·) ∧ ∀ p ∈ l, key p < key s := by
  rcases h with rfl | h
  · simp
  · exact (ascending_iff.mp h).2

private theorem augmented_entry (i : ConsecutiveOnesMatrixAugmentationInstance) (d : List (ℕ × ℕ))
    (r : Fin i.2.1.length) (c : Fin i.1) :
    augmented i d r c = (entry i r c || decide ((r.val, c.val) ∈ d)) := by
  simp only [augmented, entry, List.getD_eq_getElem _ _ r.isLt, List.get_eq_getElem]

private theorem abstract_sound {i : ConsecutiveOnesMatrixAugmentationInstance} {v : Certificate}
    (h : abstractCheck i v = true) : WellFormed i ∧ CircularOnesMatrixAugmentationFeasible i := by
  classical
  obtain ⟨n, rows, k⟩ := i
  obtain ⟨m, rs, u, d⟩ := v
  simp only [abstractCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨hw, hz | h⟩ := h
  · refine ⟨hw, entry (n, rows, k), fun _ _ => id, by simp, Equiv.refl _, fun r => ?_⟩
    have hr : r.val < rows.length := r.isLt
    omega
  obtain ⟨⟨⟨⟨⟨⟨⟨hm, hrlen⟩, hr⟩, hulen⟩, hu⟩, hc⟩, hd⟩, hi⟩ := h
  subst m
  subst n
  obtain ⟨hrpair, hrbound⟩ := sorted_facts hr
  obtain ⟨hupair, _⟩ := sorted_facts hu
  have hmono : StrictMono (fun j : Fin u.length => (u.get j).1) :=
    List.pairwise_iff_get.mp (List.pairwise_map.mp hupair)
  let f : Fin u.length → Fin u.length := fun j => ⟨(u.get j).2, (hc _ (u.get_mem j)).1⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply hmono.injective
    exact ((hc _ (u.get_mem a)).2 _ (u.get_mem b)).resolve_left
      (not_not.mpr (congrArg Fin.val hab))
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let B : Fin rows.length → Fin u.length → Bool := fun r c => augmented (u.length, rows, k) d r c
  refine ⟨hw, B, ?_, ?_, σ, ?_⟩
  · intro r c he
    simp [B, augmented_entry, he]
  · apply le_trans _ ((List.toFinset_card_le d).trans hd)
    apply Finset.card_le_card_of_injOn (fun p => (p.1.val, p.2.val))
    · intro p hp
      obtain ⟨_, hzero, hone⟩ := Finset.mem_filter.mp hp
      simpa [B, augmented_entry, hzero] using hone
    · intro p _ q _ he
      exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  · intro r
    have hmem : r.val ∈ rs := mem_of_pairwise (by simpa using hrpair) hrbound hrlen r.isLt
    have transfer {b : Bool} (hb : interval (u.length, rows, k) d u r b = true) :
        CircularOnesSubmatrix.EntriesConsecutive (List.ofFn (B r)) σ b := by
      intro a e t hae het ha ht
      have h := interval_iff.mp hb _ (u.get_mem a) _ (u.get_mem e) _ (u.get_mem t)
        (hmono.monotone hae) (hmono.monotone het)
      have lookup (j : Fin u.length) :
          (List.ofFn (B r)).getD (σ j) false = B r (σ j) := by
        rw [List.getD_eq_getElem _ _ (by simp)]
        simp
      simp only [lookup] at ha ht ⊢
      exact h ha ht
    exact (hi r hmem).imp transfer transfer

section Tests

variable {α : Type} [enc : BitstringEncoding α]

-- The row indices must increase up to the sentinel m. Each comparison is on two
-- consecutive frames, so a large binary value of m need not be enumerated.
private theorem testRowOrder {rs : α → List ℕ} {m : α → ℕ} (hr : Readable rs) (hm : Readable m) :
    Test fun z => ascending id (rs z) (m z) = true := by
  obtain ⟨_, hR, eR⟩ := hr
  obtain ⟨_, hM, eM⟩ := hm
  refine ⟨_, ListChecks.polyChainToRaw (P := fun _ a b => decide (decodeNat a < decodeNat b))
    (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (Cslib.Complexity.isPolyTime_const []) hR hM, fun s z h => ?_⟩
  rw [ListChecks.chainToRaw_eq (Q := fun a b => decide (a < b)) (eR s z h) (eM s z h)
    (fun _ _ _ _ ha hb => by rw [Option.some.inj ha, Option.some.inj hb]), ListChecks.chainTo_def]
  rfl

private theorem testCell {i : α → ConsecutiveOnesMatrixAugmentationInstance}
    {d : α → List (ℕ × ℕ)} {r c : α → ℕ} (hi : Readable i) (hd : Readable d)
    (hr : Readable r) (hc : Readable c) (b : Bool) :
    Test fun z => augmented (i z) (d z) (r z) (c z) = b := by
  have ht : Test fun z => augmented (i z) (d z) (r z) (c z) = true := by
    simp only [augmented, Bool.or_eq_true, decide_eq_true_eq]
    apply Test.or
    · obtain ⟨_, hp, he⟩ := (hi.snd.fst.get hr []).get hc false
      exact ⟨_, polyHead hp, fun s z h => by rw [bool_eq_of_decode (he s z h)]; rfl⟩
    · exact DecodedInputTests.Checks.edge hd hr hc
  cases b
  · simpa only [Bool.not_eq_true] using ht.not
  · exact ht

private theorem testInterval {i : α → ConsecutiveOnesMatrixAugmentationInstance}
    {d u : α → List (ℕ × ℕ)} {r : α → ℕ} (hi : Readable i) (hd : Readable d)
    (hu : Readable u) (hr : Readable r) (b : Bool) :
    Test fun z => interval (i z) (d z) (u z) (r z) b = true := by
  simp only [interval_iff]
  apply Test.all hu
  apply Test.all hu.lift
  apply Test.all hu.lift.lift
  have z := Readable.input (Γ := ((α × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ))
  have p := z.fst.fst.snd
  have q := z.fst.snd
  have t := z.snd
  apply Test.imp (Test.le p.fst q.fst)
  apply Test.imp (Test.le q.fst t.fst)
  apply Test.imp (testCell hi.lift.lift.lift hd.lift.lift.lift hr.lift.lift.lift p.snd b)
  apply Test.imp (testCell hi.lift.lift.lift hd.lift.lift.lift hr.lift.lift.lift t.snd b)
  exact testCell hi.lift.lift.lift hd.lift.lift.lift hr.lift.lift.lift q.snd b

end Tests

private theorem testAbstractCheck : Test fun z : ConsecutiveOnesMatrixAugmentationInstance ×
    Certificate => abstractCheck z.1 z.2 = true := by
  have h := Readable.input (Γ := ConsecutiveOnesMatrixAugmentationInstance × Certificate)
  have n := h.fst.fst
  have rows := h.fst.snd.fst
  have k := h.fst.snd.snd
  have m := h.snd.fst
  have rs := h.snd.snd.fst
  have u := h.snd.snd.snd.fst
  have d := h.snd.snd.snd.snd
  simp only [abstractCheck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ← List.length_eq_zero_iff,
    and_assoc]
  apply Test.and
  · apply Test.all rows
    exact DecodedInputTests.Checks.lengthEq Readable.input.snd n.lift
  apply Test.and (Test.lt (Readable.const 0) k)
  apply Test.or (Test.eq rows.len (Readable.const 0))
  apply Test.and (Test.eq m rows.len)
  apply Test.and (Test.eq rs.len m)
  apply Test.and ((Test.eq rs.len (Readable.const 0)).or (testRowOrder rs m))
  apply Test.and (Test.eq u.len n)
  apply Test.and
  · apply Test.or (Test.eq u.len (Readable.const 0))
    exact DecodedInputTests.Checks.ordered (d := 0) u n
  apply Test.and
  · apply Test.all u
    apply Test.and (Test.lt Readable.input.snd.snd n.lift)
    apply Test.all u.lift
    exact (Test.eq Readable.input.fst.snd.snd Readable.input.snd.snd).not.or
      (Test.eq Readable.input.fst.snd.fst Readable.input.snd.fst)
  apply Test.and
  · exact DecodedInputTests.Checks.lengthLe d k
  apply Test.all rs
  exact (testInterval h.fst.lift d.lift u.lift Readable.input.snd true).or
    (testInterval h.fst.lift d.lift u.lift Readable.input.snd false)

private def columnRecords {n : ℕ} (σ : Equiv.Perm (Fin n)) : List (ℕ × ℕ) :=
  List.ofFn fun j => (j.val, (σ j).val)

private theorem abstract_complete {i : ConsecutiveOnesMatrixAugmentationInstance}
    (hw : WellFormed i)
    (hf : CircularOnesMatrixAugmentationFeasible i) :
    ∃ σ : Equiv.Perm (Fin i.1), ∃ s : Finset (Fin i.2.1.length × Fin i.1),
      abstractCheck i (i.2.1.length, List.range i.2.1.length, columnRecords σ,
        s.toList.map fun p => (p.1.val, p.2.val)) = true := by
  classical
  obtain ⟨B, hkeep, hcost, σ, hσ⟩ := hf
  let s := Finset.univ.filter fun p : Fin i.2.1.length × Fin i.1 =>
    entry i p.1 p.2 = false ∧ B p.1 p.2 = true
  let d := s.toList.map fun p => (p.1.val, p.2.val)
  have he (r : Fin i.2.1.length) (c : Fin i.1) : augmented i d r c = B r c := by
    have hmem : (r.val, c.val) ∈ d ↔ (r, c) ∈ s := by
      simp only [d, List.mem_map, Finset.mem_toList, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a, b⟩, hab, ha, hb⟩
        exact (Prod.ext (Fin.ext ha) (Fin.ext hb) : (a, b) = (r, c)) ▸ hab
      · intro h
        exact ⟨(r, c), h, rfl, rfl⟩
    rw [augmented_entry, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, hmem]
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : entry i r c <;> simp [h, hkeep r c]
  refine ⟨σ, s, ?_⟩
  simp only [abstractCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨hw, Or.inr ?_⟩
  refine ⟨⟨⟨⟨⟨⟨⟨True.intro, List.length_range⟩, ?_⟩, List.length_ofFn⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_cases hm : i.2.1.length = 0
    · exact Or.inl (by simp [hm])
    · right
      apply ascending_iff.mpr
      simp only [List.map_id]
      exact ⟨by simpa using hm, List.pairwise_lt_range, fun _ h => List.mem_range.mp h⟩
  · by_cases hn : i.1 = 0
    · left
      simp [columnRecords, hn]
    · right
      apply ascending_iff.mpr
      refine ⟨?_, ?_, ?_⟩
      · simpa [columnRecords, List.ofFn_eq_nil_iff] using hn
      · rw [columnRecords, List.map_ofFn]
        exact List.pairwise_ofFn.mpr fun _ _ h => h
      · intro p hp
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
        exact j.isLt
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨(σ j).isLt, fun q hq => ?_⟩
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    exact or_iff_not_imp_left.mpr fun h => congrArg Fin.val (σ.injective (Fin.ext (not_not.mp h)))
  · simpa [d] using hcost
  · intro r hr
    let rr : Fin i.2.1.length := ⟨r, List.mem_range.mp hr⟩
    have transfer {b : Bool}
        (hb : CircularOnesSubmatrix.EntriesConsecutive (List.ofFn (B rr)) σ b) :
        interval i d (columnRecords σ) r b = true := by
      refine interval_iff.mpr fun p hp q hq t ht => ?_
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hq
      obtain ⟨z, rfl⟩ := List.mem_ofFn.mp ht
      have lookup (j : Fin i.1) :
          (List.ofFn (B rr)).getD (σ j) false = augmented i d r (σ j) := by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
        exact (he rr (σ j)).symm
      simpa only [lookup, Fin.le_def] using hb a e z
    exact (hσ rr).imp transfer transfer

private theorem dimensions_le {i : ConsecutiveOnesMatrixAugmentationInstance} {x : List Bool}
    (hx : bitDecode x = some i)
    (hw : WellFormed i) (hm : i.2.1.length ≠ 0) :
    i.2.1.length ≤ x.length ∧ i.1 ≤ x.length := by
  have hrows := decoded_middle_list_length_le hx
  obtain ⟨a, t, rfl, _, ht⟩ := decoded_pair_parts hx
  obtain ⟨rows, k, rfl, ha, _⟩ := decoded_pair_parts ht
  obtain ⟨row, hr⟩ := List.exists_mem_of_ne_nil i.2.1 (by simpa using hm)
  have hs := sum_le_of_decode (List.length (α := Bool))
    (fun _ _ h => decoded_list_length_le h) ha
  have hn := (hw.1 row hr).symm.le.trans
    ((List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hs)
  simp only [List.length_append, length_delimit] at hrows ⊢
  exact ⟨hrows, by omega⟩

private theorem witness_length {i : ConsecutiveOnesMatrixAugmentationInstance} {x : List Bool}
    (hx : bitDecode x = some i)
    (hw : WellFormed i) (hm : i.2.1.length ≠ 0) (σ : Equiv.Perm (Fin i.1))
    (s : Finset (Fin i.2.1.length × Fin i.1)) :
    (bitEncode (i.2.1.length, List.range i.2.1.length, columnRecords σ,
      s.toList.map fun p => (p.1.val, p.2.val))).length ≤ 100 * (x.length + 1) ^ 3 := by
  obtain ⟨hr, hn⟩ := dimensions_le hx hw hm
  have size {a : ℕ} (ha : a ≤ x.length) : (bitEncode a).length ≤ x.length := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (size_le_self a).trans ha
  have hR := list_bound (l := List.range i.2.1.length) (m := x.length) (a := x.length)
    (by simpa using hr) (fun a ha => size ((List.mem_range.mp ha).le.trans hr))
  have hU := list_bound (l := columnRecords σ) (m := x.length) (a := pairSize x.length x.length)
    (by simpa [columnRecords] using hn) (by
      intro p hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact pair_bound (size (j.isLt.le.trans hn)) (size ((σ j).isLt.le.trans hn)))
  have hs : s.card ≤ x.length * x.length :=
    (show s.card ≤ i.2.1.length * i.1 by simpa using s.card_le_univ).trans
      (Nat.mul_le_mul hr hn)
  have hD := list_bound (l := s.toList.map fun p => (p.1.val, p.2.val))
    (m := x.length * x.length) (a := pairSize x.length x.length) (by simpa using hs) (by
      intro p hp
      obtain ⟨⟨r, c⟩, _, rfl⟩ := List.mem_map.mp hp
      exact pair_bound (size (r.isLt.le.trans hr)) (size (c.isLt.le.trans hn)))
  apply (pair_bound (size hr) (pair_bound hR (pair_bound hU hD))).trans
  unfold pairSize listSize
  nlinarith

/-- **CIRCULAR ONES MATRIX AUGMENTATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem circularOnesMatrixAugmentation_mem_NP :
    circularOnesMatrixAugmentationDec ∈ Cslib.Complexity.NP := by
  classical
  refine DecodedInputTests.mem_NP_of_checks (check := fun i v => abstractCheck i v = true)
    (good := fun i => WellFormed i ∧ CircularOnesMatrixAugmentationFeasible i)
    (fun _ hf => hf.comp (Decodable.isSome (α := ConsecutiveOnesMatrixAugmentationInstance)))
    (fun _ hf => hf.comp (Decodable.isSome (α := Certificate)))
    (Polynomial.C 100 * (Polynomial.X + 1) ^ 3) (fun x => ?_) testAbstractCheck
    (fun _ _ h => abstract_sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := ConsecutiveOnesMatrixAugmentationInstance) x <;>
      simp [circularOnesMatrixAugmentationDec, hx]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    by_cases hm : i.2.1.length = 0
    · refine ⟨(0, [], [], []), ?_, ?_⟩
      · simpa [abstractCheck, hm, WellFormed] using h.1
      · change 3 ≤ 100 * (x.length + 1) ^ 3
        have hp : 0 < (x.length + 1) ^ 3 := pow_pos (by omega) _
        omega
    obtain ⟨σ, s, hs⟩ := abstract_complete h.1 h.2
    exact ⟨_, hs, witness_length hx h.1 hm σ s⟩

end MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation
