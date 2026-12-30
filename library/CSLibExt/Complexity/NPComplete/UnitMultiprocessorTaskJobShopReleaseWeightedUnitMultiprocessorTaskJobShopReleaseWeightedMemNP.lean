/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeightedDefs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# NP membership for two-processor unit multiprocessor-task job shop

The certificate records binary start times, job completion bounds and suffix sums of weighted
completion times. Jobs of weight zero can be scheduled serially after the positive-weight jobs
and after all release dates, yielding a polynomial bound on the length of the certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeighted

open MetaMathlibExt BitstringEncoding Computability
open UnitMultiPurposeJobShopMakespan (Operation eligible IsMPMInstance)
open UnitMultiprocessorTaskJobShopMakespan (IsUnitMPTSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod size_le_self)

private abbrev Instance := UnitMultiprocessorTaskJobShopReleaseWeightedInstance

private def Linked {α : Type} (R : α → α → Prop) (d : α) (xs : List α) : Prop :=
  List.Forall₂ R xs (xs ++ [d]).tail

private theorem linked_cons {α : Type} {R : α → α → Prop} {d a : α} {xs : List α} :
    Linked R d (a :: xs) ↔ R a (xs.headD d) ∧ Linked R d xs := by
  cases xs <;> simp [Linked]

private theorem linked_index {α : Type} {R : α → α → Prop} {d : α} {xs : List α} :
    Linked R d xs ↔ ∀ (k : ℕ) (hk : k < xs.length), R xs[k] (xs.getD (k + 1) d) := by
  induction xs with
  | nil => simp [Linked]
  | cons a xs ih =>
    rw [linked_cons, ih]
    have hh : xs.getD 0 d = xs.headD d := by cases xs <;> rfl
    constructor
    · rintro ⟨h, ht⟩ (k | k) hk
      · rw [List.getElem_cons_zero, List.getD_cons_succ, hh]
        exact h
      · rw [List.getElem_cons_succ, List.getD_cons_succ]
        exact ht k (by simpa using hk)
    · intro h
      have h0 := h 0 (by simp)
      rw [List.getElem_cons_zero, List.getD_cons_succ, hh] at h0
      refine ⟨h0, fun k hk => ?_⟩
      have ht := h (k + 1) (by simpa using hk)
      rwa [List.getElem_cons_succ, List.getD_cons_succ] at ht

/-! ### Schedule certificates and their verifier -/

/-- A release date and weight, the scheduled tasks in order, and a completion bound. -/
private abbrev Base := (ℕ × ℕ) × List (ℕ × List ℕ) × ℕ

/-- A job record, the number of remaining jobs, and their total weighted completion bound. -/
private abbrev Row := Base × ℕ × ℕ

private def baseCost (b : Base) : ℕ := b.1.2 * b.2.2

private def endRow : Row := (((0, 0), [], 0), 0, 0)

private def rowStep (r s : Row) : Prop :=
  r.2.1 = s.2.1 + 1 ∧ r.2.2 = baseCost r.1 + s.2.2

private def rowFits (r : Row) (job : List (List ℕ)) : Prop :=
  List.Forall₂ (fun (e : ℕ × List ℕ) ps => e.2 = ps) r.1.2.1 job ∧
  r.1.1.1 ≤ (r.1.2.1.headD (0, [])).1 ∧
  Linked (fun (e f : ℕ × List ℕ) => e.1 + 1 ≤ f.1) (r.1.2.2, []) r.1.2.1

/-- A processor shared between different jobs must be reserved at different times. -/
private def compatibleRows (pair : Row × Row) : Prop :=
  let (r, s) := pair
  r.2.1 ≠ s.2.1 → ∀ t ∈ r.1.2.1, ∀ u ∈ s.1.2.1,
    (∃ cpu, cpu ∈ t.2 ∧ cpu ∈ u.2) → t.1 ≠ u.1

private def Valid (i : Instance) (rows : List Row) : Prop :=
  i.1.1 = 2 ∧ IsMPMInstance i.1 ∧
  List.Forall₂ rowFits rows i.1.2.1 ∧
  List.Forall₂ (fun (r : Row) p => r.1.1 = p) rows i.2 ∧
  Linked rowStep endRow rows ∧ (rows.headD endRow).2.2 ≤ i.1.2.2 ∧
  ∀ r ∈ rows, ∀ s ∈ rows, compatibleRows (r, s)

private theorem readProduct {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : Readable f) (hg : Readable g) : Readable (fun x => f x * g x) := by
  obtain ⟨_, ha, ea⟩ := hf
  obtain ⟨_, hb, eb⟩ := hg
  refine ⟨_, polyEncodeMul ha hb, fun s x hx => ?_⟩
  rw [Option.some.inj (ea s x hx), Option.some.inj (eb s x hx)]
  exact bitDecode_bitEncode _

-- Append the sentinel before taking the tail, so the successor list is empty for an empty job.
private theorem readSuccessors {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {d : α → β} (hl : Readable l) (hd : Readable d) :
    Readable (fun x => (l x ++ [d x]).tail) := by
  obtain ⟨_, hp, he⟩ := BusRouting.Reads.snoc (l := l) (f := d) hl hd
  refine ⟨_, hp.comp polyAfterFrame, fun s x h => ?_⟩
  obtain ⟨bs, hb, hr⟩ := (KAnonymity.bitDecode_list_iff _ _).mp (he s x h)
  refine (KAnonymity.bitDecode_list_iff _ _).mpr ⟨bs.tail, ?_, ?_⟩
  · rw [Function.comp_apply, hb]
    cases bs <;> simp
  · dsimp only at hr ⊢
    generalize l x ++ [d x] = ys at hr ⊢
    cases hr with
    | nil => exact .nil
    | cons _ h => exact h

-- Compare processor lists entry by entry so different encodings of the same number agree.
-- The same lockstep test checks each job against its row and each row against its successor.
private theorem testValid : Test (fun p : Instance × List Row => Valid p.1 p.2) := by
  unfold Valid IsMPMInstance rowFits Linked rowStep baseCost compatibleRows
  simp only [List.headD_eq_getD, ne_eq, ← List.length_eq_zero_iff, Prod.ext_iff,
    ← List.forall₂_eq_eq_eq (α := ℕ)]
  repeat' first
    | apply Test.and
    | apply Test.not
    | apply Test.imp
    | apply Test.all
    | apply Test.ex
    | apply Test.mem
    | apply Test.eq
    | apply Test.le
    | apply BusRouting.Reads.zip
    | exact Readable.input
    | exact Readable.const _
    | apply Readable.fst
    | apply Readable.snd
    | apply Readable.len
    | apply Readable.get
    | apply Readable.pair
    | apply Readable.add
    | apply readProduct
    | apply readSuccessors

/-! ### Soundness and completeness of the certificate -/

private theorem linked_account {rs : List Row} (h : Linked rowStep endRow rs) :
    (rs.headD endRow).2.1 = rs.length ∧
    (rs.headD endRow).2.2 = (rs.map fun r => baseCost r.1).sum := by
  induction rs with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨hs, ht⟩ := linked_cons.mp h
    obtain ⟨hr, hc⟩ := ih ht
    exact ⟨hs.1.trans (congrArg (· + 1) hr), hs.2.trans (congrArg (baseCost r.1 + ·) hc)⟩

private theorem linked_rank {rs : List Row} (h : Linked rowStep endRow rs)
    (j : ℕ) (hj : j < rs.length) : rs[j].2.1 = rs.length - j := by
  induction rs generalizing j with
  | nil => simp at hj
  | cons r rs ih =>
    cases j with
    | zero => exact (linked_account h).1
    | succ j =>
      have ht := ih (linked_cons.mp h).2 j (by simpa using hj)
      simpa using ht

private theorem linked_budget {rs : List Row} (h : Linked rowStep endRow rs)
    {r : Row} (hr : r ∈ rs) : r.2.2 ≤ (rs.headD endRow).2.2 := by
  induction rs with
  | nil => simp at hr
  | cons s rs ih =>
    obtain ⟨hs, ht⟩ := linked_cons.mp h
    rcases List.mem_cons.mp hr with rfl | hm
    · exact le_rfl
    · change r.2.2 ≤ s.2.2
      exact (ih ht hm).trans (hs.2.symm ▸ Nat.le_add_left _ _)

private theorem increasing {n : ℕ} {f : Fin n → ℕ}
    (h : ∀ k k' : Fin n, k'.val = k.val + 1 → f k + 1 ≤ f k') : StrictMono f := by
  cases n with
  | zero => intro i; exact i.elim0
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact h i.castSucc i.succ rfl

private def lastTask {i : Instance} (hi : IsMPMInstance i.1) (j : Fin i.1.2.1.length) :
    Fin (i.1.2.1.get j).length :=
  ⟨(i.1.2.1.get j).length - 1, by
    have := List.length_pos_iff.mpr (hi.1 _ (List.get_mem _ j))
    omega⟩

private theorem lastTask_spec {i : Instance} (hi : IsMPMInstance i.1)
    (j : Fin i.1.2.1.length) : (lastTask hi j).val + 1 = (i.1.2.1.get j).length := by
  change (i.1.2.1.get j).length - 1 + 1 = _
  exact Nat.sub_add_cancel (List.length_pos_iff.mpr (hi.1 _ (List.get_mem _ j)))

private theorem sound {i : Instance} {rs : List Row} (h : Valid i rs) :
    WellFormed i ∧ UnitMultiprocessorTaskJobShopReleaseWeightedFeasible i := by
  obtain ⟨hm, hi, hfits, hdates, hlinks, hbudget, hapart⟩ := h
  let row (j : Fin i.1.2.1.length) := rs.getD j endRow
  have hjlen := hfits.length_eq
  have hrow (j : Fin i.1.2.1.length) : j.val < rs.length := hjlen.symm ▸ j.isLt
  have hrget (j : Fin i.1.2.1.length) : row j = rs[j.val]'(hrow j) :=
    List.getD_eq_getElem _ _ (hrow j)
  have hfit (j : Fin i.1.2.1.length) : rowFits (row j) (i.1.2.1.get j) := by
    rw [hrget]
    exact (List.forall₂_iff_get.mp hfits).2 j (hrow j) j.isLt
  have hdate (j : Fin i.1.2.1.length) : (row j).1.1 = i.2.getD j (0, 0) := by
    have hj : j.val < i.2.length := hdates.length_eq ▸ hrow j
    rw [hrget, List.getD_eq_getElem _ _ hj]
    exact (List.forall₂_iff_get.mp hdates).2 j (hrow j) hj
  let entries (j : Fin i.1.2.1.length) := (row j).1.2.1
  have helen (j : Fin i.1.2.1.length) :
      (entries j).length = (i.1.2.1.get j).length := (hfit j).1.length_eq
  let entry (t : Operation i.1) := (entries t.1).getD t.2 (0, [])
  have hidx (t : Operation i.1) : t.2.val < (entries t.1).length := by
    rw [helen]; exact t.2.isLt
  have heget (t : Operation i.1) : entry t = (entries t.1)[t.2.val]'(hidx t) :=
    List.getD_eq_getElem _ _ (hidx t)
  have hproc (t : Operation i.1) : (entry t).2 = eligible i.1 t := by
    rw [heget]
    exact (List.forall₂_iff_get.mp (hfit t.1).1).2 t.2 (hidx t) t.2.isLt
  have hnext (t : Operation i.1) := linked_index.mp (hfit t.1).2.2 t.2 (hidx t)
  let σ (t : Operation i.1) := (entry t).1
  have hseq (j : Fin i.1.2.1.length) (k k' : Fin (i.1.2.1.get j).length)
      (hk : k'.val = k.val + 1) : σ ⟨j, k⟩ + 1 ≤ σ ⟨j, k'⟩ := by
    have hn := hnext ⟨j, k⟩
    rw [← hk, List.getD_eq_getElem _ _ (hidx ⟨j, k'⟩)] at hn
    simpa only [σ, heget] using hn
  let C (j : Fin i.1.2.1.length) := σ ⟨j, lastTask hi j⟩ + 1
  have hC (j : Fin i.1.2.1.length) : C j ≤ (row j).1.2.2 := by
    have hn := hnext ⟨j, lastTask hi j⟩
    change _ ≤ ((entries j).getD ((lastTask hi j).val + 1) ((row j).1.2.2, [])).1 at hn
    have hout : (entries j).length ≤ (lastTask hi j).val + 1 := by
      rw [helen, lastTask_spec]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hout] at hn
    simpa only [C, σ, heget, Option.getD_none] using hn
  refine ⟨⟨⟨hm, hi⟩, hdates.length_eq.symm.trans hjlen⟩, σ, ⟨?_, hseq⟩, ?_, C, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨l, u⟩ hne ⟨m, hmk, hmu⟩ he
    by_cases hj : j = l
    · subst l
      have hk : k = u := (increasing (hseq j)).injective he
      subst u
      exact hne rfl
    · have hd : (row j).2.1 ≠ (row l).2.1 := by
        rw [hrget j, hrget l, linked_rank hlinks, linked_rank hlinks]
        have h1 := hrow j
        have h2 := hrow l
        exact fun h => hj (Fin.ext (by omega))
      have hrmem (v : Fin i.1.2.1.length) : row v ∈ rs := by
        rw [hrget]; exact List.getElem_mem _
      have hemem (t : Operation i.1) : entry t ∈ entries t.1 := by
        rw [heget]; exact List.getElem_mem _
      rw [← hproc] at hmk hmu
      exact hapart _ (hrmem j) _ (hrmem l) hd
        _ (hemem ⟨j, k⟩) _ (hemem ⟨l, u⟩) ⟨m, hmk, hmu⟩ he
  · intro j k hk
    rw [← hdate j]
    have hh := (hfit j).2.1
    have he : entry ⟨j, k⟩ = (entries j).headD (0, []) := by
      change (entries j).getD k.val _ = _
      rw [hk]
      cases entries j <;> rfl
    simpa only [σ, he] using hh
  · intro j k hk
    have he : lastTask hi j = k := Fin.ext (by have := lastTask_spec hi j; omega)
    simp [C, he]
  · calc
      ∑ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).2 * C j ≤
          ∑ j : Fin i.1.2.1.length, baseCost (row j).1 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← hdate j]
        exact Nat.mul_le_mul_left _ (hC j)
      _ = (rs.map fun r => baseCost r.1).sum := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem
        · simp [hjlen]
        · intro n h₁ h₂
          simp only [List.getElem_ofFn, List.getElem_map, hrget]
      _ = (rs.headD endRow).2.2 := (linked_account hlinks).2.symm
      _ ≤ _ := hbudget

private def stamp : List Base → List Row
  | [] => []
  | b :: bs =>
    let tail := stamp bs
    (b, bs.length + 1, baseCost b + (tail.headD endRow).2.2) :: tail

private theorem stamp_bases (bs : List Base) : (stamp bs).map Prod.fst = bs := by
  induction bs <;> simp [stamp, *]

private theorem stamp_links (bs : List Base) : Linked rowStep endRow (stamp bs) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    have hlen := congrArg List.length (stamp_bases bs)
    simp only [List.length_map] at hlen
    exact linked_cons.mpr ⟨⟨by rw [(linked_account ih).1, hlen], rfl⟩, ih⟩

private theorem stamp_length (bs : List Base) : (stamp bs).length = bs.length := by
  simpa using congrArg List.length (stamp_bases bs)

private theorem stamp_total (bs : List Base) :
    ((stamp bs).headD endRow).2.2 = (bs.map baseCost).sum := by
  calc
    _ = ((stamp bs).map (fun r => baseCost r.1)).sum := (linked_account (stamp_links bs)).2
    _ = (bs.map baseCost).sum := by
      change ((stamp bs).map (baseCost ∘ Prod.fst)).sum = _
      rw [← List.map_map, stamp_bases]

private def jobBase (i : Instance) (σ : Operation i.1 → ℕ)
    (C : Fin i.1.2.1.length → ℕ) (j : Fin i.1.2.1.length) : Base :=
  (i.2.getD j (0, 0), List.ofFn (fun k => (σ ⟨j, k⟩, eligible i.1 ⟨j, k⟩)), C j)

private theorem jobBases_get {i : Instance} {σ : Operation i.1 → ℕ}
    {C : Fin i.1.2.1.length → ℕ} {n : ℕ} {hn : n < (stamp (List.ofFn (jobBase i σ C))).length}
    (hj : n < i.1.2.1.length) :
    (stamp (List.ofFn (jobBase i σ C)))[n].1 = jobBase i σ C ⟨n, hj⟩ := by
  have h := List.getElem_of_eq (stamp_bases (List.ofFn (jobBase i σ C)))
    (i := n) (by simpa using hn)
  simpa only [List.getElem_map, List.getElem_ofFn] using h

private theorem complete {i : Instance} (hw : WellFormed i) {σ : Operation i.1 → ℕ}
    (hs : IsUnitMPTSchedule i.1 σ)
    (hr : ∀ j (k : Fin (i.1.2.1.get j).length), k.val = 0 →
      (i.2.getD j (0, 0)).1 ≤ σ ⟨j, k⟩)
    {C : Fin i.1.2.1.length → ℕ}
    (hc : ∀ j (k : Fin (i.1.2.1.get j).length), k.val + 1 = (i.1.2.1.get j).length →
      C j = σ ⟨j, k⟩ + 1)
    (hb : ∑ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).2 * C j ≤ i.1.2.2) :
    Valid i (stamp (List.ofFn (jobBase i σ C))) := by
  let rs := stamp (List.ofFn (jobBase i σ C))
  have hlen : rs.length = i.1.2.1.length := by simp [rs, stamp_length]
  have hget (n : ℕ) (hn : n < rs.length) (hj : n < i.1.2.1.length) :
      rs[n].1 = jobBase i σ C ⟨n, hj⟩ := jobBases_get hj
  refine ⟨hw.1.1, hw.1.2, ?_, ?_, stamp_links _, ?_, ?_⟩
  · refine List.forall₂_iff_get.mpr ⟨hlen, fun n hn hj => ?_⟩
    change rowFits rs[n] (i.1.2.1.get ⟨n, hj⟩)
    rw [rowFits, hget n hn hj]
    let j : Fin i.1.2.1.length := ⟨n, hj⟩
    refine ⟨?_, ?_, ?_⟩
    · apply List.forall₂_iff_get.mpr
      simp [jobBase, eligible]
    · let k : Fin (i.1.2.1.get j).length :=
        ⟨0, List.length_pos_iff.mpr (hw.1.2.1 _ (List.get_mem _ j))⟩
      change (i.2.getD j (0, 0)).1 ≤ _
      have hhd : (List.ofFn (fun k : Fin (i.1.2.1.get j).length =>
          (σ ⟨j, k⟩, eligible i.1 ⟨j, k⟩))).headD (0, []) =
            (σ ⟨j, k⟩, eligible i.1 ⟨j, k⟩) := by
        rw [List.headD_eq_getD, List.getD_eq_getElem _ _
          (by rw [List.length_ofFn]; exact k.isLt)]
        exact List.getElem_ofFn _
      rw [jobBase, hhd]
      exact hr j k rfl
    · let make (k : Fin (i.1.2.1.get j).length) : ℕ × List ℕ :=
        (σ ⟨j, k⟩, eligible i.1 ⟨j, k⟩)
      change Linked (fun e f : ℕ × List ℕ => e.1 + 1 ≤ f.1) (C j, []) (List.ofFn make)
      apply linked_index.mpr
      intro k hk
      have hl : (List.ofFn make).length = (i.1.2.1.get j).length := List.length_ofFn
      have hk' : k < (i.1.2.1.get j).length := hl ▸ hk
      have hstart : (List.ofFn make)[k] = make ⟨k, hk'⟩ := List.getElem_ofFn hk
      rw [hstart]
      by_cases hnext : k + 1 < (i.1.2.1.get j).length
      · have hnext' : k + 1 < (List.ofFn make).length := hl.symm ▸ hnext
        rw [List.getD_eq_getElem _ _ hnext', List.getElem_ofFn]
        exact hs.2 j ⟨k, hk'⟩ ⟨k + 1, hnext⟩ rfl
      · have he := le_antisymm (Nat.succ_le_of_lt hk') (Nat.le_of_not_gt hnext)
        have hout : (List.ofFn make).length ≤ k + 1 := hl.symm ▸ he.ge
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hout]
        exact le_of_eq (hc j ⟨k, hk'⟩ he).symm
  · refine List.forall₂_iff_get.mpr ⟨hlen.trans hw.2.symm, fun n hn hj => ?_⟩
    change rs[n].1.1 = i.2.get ⟨n, hj⟩
    rw [hget n hn (hw.2 ▸ hj)]
    exact List.getD_eq_getElem _ _ hj
  · change (rs.headD endRow).2.2 ≤ _
    change ((stamp (List.ofFn (jobBase i σ C))).headD endRow).2.2 ≤ _
    rw [stamp_total]
    simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, baseCost, jobBase] using hb
  · rintro r hmem s hmem' hne e he f hf ⟨m, hm, hm'⟩ ht
    rw [List.mem_iff_getElem] at hmem hmem'
    obtain ⟨j, hj, rfl⟩ := hmem
    obtain ⟨l, hl, rfl⟩ := hmem'
    have hd : j ≠ l := fun e => by subst l; exact hne rfl
    have hj' : j < i.1.2.1.length := hlen ▸ hj
    have hl' : l < i.1.2.1.length := hlen ▸ hl
    rw [hget j hj hj'] at he
    rw [hget l hl hl'] at hf
    simp only [jobBase, List.mem_ofFn] at he hf
    obtain ⟨k, rfl⟩ := he
    obtain ⟨u, rfl⟩ := hf
    apply hs.1 ⟨⟨j, hj'⟩, k⟩ ⟨⟨l, hl'⟩, u⟩ _ ⟨m, hm, hm'⟩ ht
    exact fun h => hd (congrArg (fun t : Operation i.1 => t.1.val) h)

/-! ### Polynomial certificate length -/

private def InputBounds (i : Instance) (N : ℕ) : Prop :=
  i.1.2.1.length ≤ N ∧
  (∀ j : Fin i.1.2.1.length, (i.1.2.1.get j).length ≤ N) ∧
  (∀ t : Operation i.1, (eligible i.1 t).length ≤ N) ∧ i.1.2.2.size ≤ N ∧
  ∀ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).1.size ≤ N ∧
    (i.2.getD j (0, 0)).2.size ≤ N

private theorem inputBounds {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) : InputBounds i (x.length + 1) := by
  obtain ⟨shop, dates, h₁, hs, hd⟩ := decoded_pair_parts hx
  obtain ⟨_, rest, h₂, _, hr⟩ := decoded_pair_parts hs
  obtain ⟨jobs, k, h₃, hj, hk⟩ := decoded_pair_parts hr
  have hlen : jobs.length + k.length + dates.length ≤ x.length := by
    rw [h₁, h₂, h₃]
    simp only [List.length_append, length_delimit]
    omega
  refine ⟨(decoded_list_length_le hj).trans (by omega), ?_, ?_, ?_, ?_⟩
  · intro j
    have hs := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hj
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem _ j))).trans
      (hs.trans (by omega))
  · intro t
    let count (job : List (List ℕ)) := (job.map List.length).sum
    have hs := sum_le_of_decode count (fun _ _ h =>
      sum_le_of_decode List.length (fun _ _ h' => decoded_list_length_le h') h) hj
    have hrow := List.le_sum_of_mem (List.mem_map_of_mem (f := count) (List.get_mem _ t.1))
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem _ t.2))).trans
      (hrow.trans (hs.trans (by omega)))
  · have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, (Option.some.inj hk : decodeNat k = i.1.2.2)] at h
    omega
  · intro j
    -- The bound on the two canonical sizes allows one bit beyond the raw pair length.
    let width (p : ℕ × ℕ) := p.1.size + p.2.size - 1
    have hs := sum_le_of_decode width (by
      rintro b ⟨u, v⟩ h
      have hpair := NatPair.decoded_payload_length_le h
      simp only [BinaryNatEncoding.length_encodeNat] at hpair
      exact Nat.sub_le_of_le_add hpair) hd
    have hj' : j.val < i.2.length := hw.2.symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ hj']
    have h := (List.le_sum_of_mem
      (List.mem_map_of_mem (f := width) (List.getElem_mem hj'))).trans hs
    dsimp only [width] at h
    omega

private theorem boundedSchedule {i : Instance} {N : ℕ} (b : InputBounds i N)
    (hw : WellFormed i) (h : UnitMultiprocessorTaskJobShopReleaseWeightedFeasible i) :
    ∃ σ : Operation i.1 → ℕ, IsUnitMPTSchedule i.1 σ ∧
      (∀ j (k : Fin (i.1.2.1.get j).length), k.val = 0 →
        (i.2.getD j (0, 0)).1 ≤ σ ⟨j, k⟩) ∧
      ∃ C : Fin i.1.2.1.length → ℕ,
        (∀ j (k : Fin (i.1.2.1.get j).length), k.val + 1 = (i.1.2.1.get j).length →
          C j = σ ⟨j, k⟩ + 1) ∧
        (∑ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).2 * C j ≤ i.1.2.2) ∧
        (∀ t, (σ t + 1).size ≤ 2 * N + 2) := by
  obtain ⟨σ, hs, hr, C, hc, hcost⟩ := h
  let weight (j : Fin i.1.2.1.length) := (i.2.getD j (0, 0)).2
  let B := 2 ^ N
  have hNB : N < B := Nat.lt_two_pow_self
  have hB : 0 < B := by omega
  have hK : i.1.2.2 < B := Nat.size_le.mp b.2.2.2.1
  have hpos (t : Operation i.1) (hwgt : weight t.1 ≠ 0) : σ t + 1 ≤ i.1.2.2 := by
    have hterm : weight t.1 * C t.1 ≤ i.1.2.2 :=
      (Finset.single_le_sum (f := fun j => weight j * C j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.1)).trans hcost
    have hc' : C t.1 ≤ i.1.2.2 :=
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hwgt)).trans hterm
    let k := lastTask hw.1.2 t.1
    have hle : t.2 ≤ k := by
      have := lastTask_spec hw.1.2 t.1
      exact Fin.le_iff_val_le_val.mpr (by omega)
    have hmono := (increasing (hs.2 t.1)).monotone hle
    have hlast := hc t.1 k (lastTask_spec hw.1.2 t.1)
    change σ ⟨t.1, t.2⟩ + 1 ≤ _
    omega
  -- Reserve a separate block of slots for each zero-weight job.
  let tailTime (t : Operation i.1) := B + t.1.val * B + t.2.val
  have htail (t : Operation i.1) : t.2.val < B := (t.2.isLt.trans_le (b.2.1 t.1)).trans hNB
  have horder (t u : Operation i.1) (hju : t.1.val < u.1.val) : tailTime t < tailTime u := by
    have hshift := Nat.mul_le_mul_right B (show t.1.val + 1 ≤ u.1.val by omega)
    rw [Nat.add_mul, Nat.one_mul] at hshift
    have := htail t
    unfold tailTime
    omega
  have hinj : Function.Injective tailTime := by
    rintro ⟨j, k⟩ ⟨l, u⟩ he
    have hval : j.val = l.val := le_antisymm
      (Nat.le_of_not_gt (fun h => (horder ⟨l, u⟩ ⟨j, k⟩ h).ne he.symm))
      (Nat.le_of_not_gt (fun h => (horder ⟨j, k⟩ ⟨l, u⟩ h).ne he))
    have hj : j = l := Fin.ext hval
    subst l
    have hk : k = u := Fin.ext (Nat.add_left_cancel he)
    subst u
    rfl
  let τ (t : Operation i.1) := if weight t.1 = 0 then tailTime t else σ t
  let D (j : Fin i.1.2.1.length) := τ ⟨j, lastTask hw.1.2 j⟩ + 1
  refine ⟨τ, ⟨?_, ?_⟩, ?_, D, ?_, ?_, ?_⟩
  · intro t u hne hm
    by_cases ht : weight t.1 = 0 <;> by_cases hu : weight u.1 = 0
    · simpa [τ, ht, hu] using hinj.ne hne
    · have hp := hpos u hu
      simpa [τ, ht, hu] using (show tailTime t ≠ σ u by unfold tailTime; omega)
    · have hp := hpos t ht
      simpa [τ, ht, hu] using (show σ t ≠ tailTime u by unfold tailTime; omega)
    · simpa [τ, ht, hu] using hs.1 t u hne hm
  · intro j k u hku
    by_cases hz : weight j = 0
    · simp only [τ, hz, ↓reduceIte, tailTime]
      omega
    · simpa [τ, hz] using hs.2 j k u hku
  · intro j k hk
    by_cases hz : weight j = 0
    · have hl : (i.2.getD j (0, 0)).1 < B := Nat.size_le.mp (b.2.2.2.2 j).1
      simp only [τ, hz, ↓reduceIte, tailTime]
      omega
    · simpa [τ, hz] using hr j k hk
  · intro j k hk
    have he : lastTask hw.1.2 j = k := Fin.ext (by have := lastTask_spec hw.1.2 j; omega)
    simp [D, he]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hcost
    change weight j * D j = weight j * C j
    by_cases hz : weight j = 0
    · simp [hz]
    · simp only [D, τ, hz, ↓reduceIte, hc j _ (lastTask_spec hw.1.2 j)]
  · intro t
    apply Nat.size_le.mpr
    have hbig : B + N * B < 2 ^ (2 * N + 2) := by
      have hmul := Nat.mul_lt_mul_of_pos_right hNB hB
      rw [show 2 * N + 2 = N + N + 2 by omega, pow_add, pow_add]
      change B + N * B < B * B * 2 ^ 2
      nlinarith [Nat.mul_le_mul_right B (show 1 ≤ B by omega)]
    by_cases hz : weight t.1 = 0
    · have hj := Nat.mul_le_mul_right B (show t.1.val + 1 ≤ N from
        t.1.isLt.trans_le b.1)
      rw [Nat.add_mul, Nat.one_mul] at hj
      have hk := htail t
      simp only [τ, hz, ↓reduceIte, tailTime]
      omega
    · have ht := hpos t hz
      simp only [τ, hz, ↓reduceIte]
      omega

private theorem certificate_length {i : Instance} {N : ℕ} (b : InputBounds i N)
    (hw : WellFormed i) {σ : Operation i.1 → ℕ} {C : Fin i.1.2.1.length → ℕ}
    (ht : ∀ t, (σ t + 1).size ≤ 2 * N + 2)
    (hc : ∀ j, C j = σ ⟨j, lastTask hw.1.2 j⟩ + 1)
    (hv : Valid i (stamp (List.ofFn (jobBase i σ C)))) :
    (bitEncode (stamp (List.ofFn (jobBase i σ C)))).length ≤
      N * (2 * (72 * N ^ 2 + 63 * N + 14) + 1) := by
  let rs := stamp (List.ofFn (jobBase i σ C))
  have hlen : rs.length = i.1.2.1.length := by simp [rs, stamp_length]
  apply list_bound (hlen.trans_le b.1)
  intro r hmem
  have hsum : r.2.2.size ≤ N :=
    (Nat.size_le_size ((linked_budget (stamp_links _) hmem).trans hv.2.2.2.2.2.1)).trans
      b.2.2.2.1
  rw [List.mem_iff_getElem] at hmem
  obtain ⟨j, hj, rfl⟩ := hmem
  let J : Fin i.1.2.1.length := ⟨j, hlen ▸ hj⟩
  have hrank : rs[j].2.1.size ≤ N := by
    rw [linked_rank (stamp_links _)]
    exact (Nat.size_le_size ((Nat.sub_le ..).trans (hlen.trans_le b.1))).trans
      (size_le_self N)
  have hbase : rs[j].1 = jobBase i σ C J := jobBases_get J.isLt
  have hclock : (C J).size ≤ 2 * N + 2 := hc J ▸ ht _
  have hdates : (bitEncode (i.2.getD J (0, 0))).length ≤ 3 * N + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    obtain ⟨a, c⟩ := b.2.2.2.2 J
    omega
  let tasks := (jobBase i σ C J).2.1
  have htasks :
      (bitEncode tasks).length ≤ N * (2 * (2 * (2 * N + 2) + 1 + N * 5) + 1) := by
    apply list_bound (l := tasks)
      (show tasks.length ≤ N by simpa [tasks, jobBase] using b.2.1 J)
    intro e he
    simp only [tasks, jobBase, List.mem_ofFn] at he
    obtain ⟨k, rfl⟩ := he
    let t : Operation i.1 := ⟨J, k⟩
    have hp : (bitEncode (eligible i.1 t)).length ≤ N * 5 := by
      apply (list_nat_encode_length_le _ 2 ?_).trans (Nat.mul_le_mul_right 5 (b.2.2.1 t))
      intro m hm
      have hupper := (hw.1.2.2.2 _ (List.get_mem _ J) _ (List.get_mem _ k) _ hm).2
      rw [hw.1.1] at hupper
      exact (Nat.size_le_size hupper).trans (by decide)
    have hstart := (Nat.size_le_size (Nat.le_succ (σ t))).trans (ht t)
    change (bitEncode (σ t, eligible i.1 t)).length ≤ _
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  rw [length_bitEncode_prod, hbase, BinaryNatEncoding.bitEncode_pair_nat_length]
  change 2 * (bitEncode (i.2.getD J (0, 0), tasks, C J)).length + 1 +
    (2 * rs[j].2.1.size + rs[j].2.2.size + 1) ≤ _
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hdates ⊢
  nlinarith only [hdates, htasks, hclock, hrank, hsum]

/-- **MULTIPROCESSOR-TASK JOB SHOP `JMPT2|r_i;p_ij=1|Σw_iC_i` belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitMultiprocessorTaskJobShopReleaseWeighted_mem_NP :
    unitMultiprocessorTaskJobShopReleaseWeightedDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyDecodable Instance := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  have hc : PolyDecodable (List Row) := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  let Y : Polynomial ℕ := Polynomial.X + 1
  refine DecodedInputTests.mem_NP_of_checks (check := Valid)
    (good := fun i => WellFormed i ∧ UnitMultiprocessorTaskJobShopReleaseWeightedFeasible i)
    hi hc (Y * (2 * (72 * Y ^ 2 + 63 * Y + 14) + 1)) (fun x => ?_)
    testValid (fun _ _ => sound) (fun x i hx hg => ?_)
  · cases h : bitDecode (α := Instance) x <;>
      simp [unitMultiprocessorTaskJobShopReleaseWeightedDec, h]
  · obtain ⟨hw, hf⟩ := hg
    have hb := inputBounds hx hw
    obtain ⟨σ, hs, hr, C, hc, hcost, ht⟩ := boundedSchedule hb hw hf
    have hv := complete hw hs hr hc hcost
    refine ⟨_, hv, ?_⟩
    simpa [Y] using certificate_length hb hw ht (fun j => hc j _ (lastTask_spec hw.1.2 j)) hv

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeighted
