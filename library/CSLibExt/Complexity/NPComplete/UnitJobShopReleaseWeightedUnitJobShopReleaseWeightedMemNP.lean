/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitJobShopReleaseWeightedDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Forall2
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Two-machine unit-time job shop with release dates belongs to NP

This module proves `unitJobShopReleaseWeighted_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted

section Helpers

open BitstringEncoding Computability JobShopScheduling DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode)
open MetaMathlibExt.TM2Recursive (encodeNat_eq_cons)

private abbrev Bits := List Bool

private def through {α : Type} (P : Option α → Option α → Prop) (prev : Option α) :
    List α → Prop
  | [] => P prev none
  | x :: xs => P prev (some x) ∧ through P (some x) xs

private abbrev DigitRow := ℕ × ℕ

private def mulRel (n p w : ℕ) : Option DigitRow → Option DigitRow → Prop
  | none, none => False
  | none, some (k, q) => n = k ∧ p = q
  | some (k, q), none => k = 0 ∧ q = 0
  | some (k, q), some (k', q') => k / 2 = k' ∧ 2 * q' + (k % 2) * w = q

private theorem mulRel_sound (n p w : ℕ) (tr : List DigitRow)
    (h : through (mulRel n p w) none tr) : p = w * n := by
  have step (a : DigitRow) (l : List DigitRow)
      (ht : through (mulRel n p w) (some a) l) : a.2 = w * a.1 := by
    induction l generalizing a with
    | nil =>
      obtain ⟨ha, hb⟩ := ht
      simp [ha, hb]
    | cons b l ih =>
      obtain ⟨⟨hk, hp⟩, ht⟩ := ht
      calc
        a.2 = 2 * b.2 + a.1 % 2 * w := hp.symm
        _ = w * a.1 := by
          rw [ih b ht, ← hk]
          have he := Nat.mod_add_div a.1 2
          calc
            2 * (w * (a.1 / 2)) + a.1 % 2 * w = w * (a.1 % 2 + 2 * (a.1 / 2)) := by
              simp [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm, Nat.add_comm]
            _ = w * a.1 := by rw [he]
  cases tr with
  | nil => exact False.elim h
  | cons a tr =>
    obtain ⟨⟨hn, hp⟩, ht⟩ := h
    rw [hn, hp]
    exact step a tr ht

private def trace (w k : ℕ) : List DigitRow :=
  (k, w * k) :: if h : k = 0 then [] else trace w (k / 2)
termination_by k
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem trace_link (n p w k : ℕ) :
    through (mulRel n p w) (some (k, w * k)) (trace w (k / 2)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k / 2 = 0
    · rw [trace, dite_eq_left hk]
      refine ⟨⟨rfl, ?_⟩, by simp [through, mulRel, hk]⟩
      have he : k % 2 = k := by omega
      simp [hk, he, Nat.mul_comm]
    · rw [trace, dite_eq_right hk]
      refine ⟨⟨rfl, ?_⟩, ih (k / 2) (Nat.div_lt_self (by omega) (by decide))⟩
      calc
        2 * (w * (k / 2)) + k % 2 * w = w * (k % 2 + 2 * (k / 2)) := by
          simp [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm, Nat.add_comm]
        _ = w * k := by rw [Nat.mod_add_div]

private theorem trace_correct (w k : ℕ) :
    through (mulRel k (w * k) w) none (trace w k) := by
  rw [trace]
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  split
  · rename_i h
    simp [through, mulRel, h]
  · exact trace_link _ _ _ _

private abbrev JobRow := ℕ × ℕ × ℕ × ℕ × List DigitRow × List DigitRow

private abbrev jobId (r : JobRow) : ℕ := r.1
private abbrev completion (r : JobRow) : ℕ := r.2.1
private abbrev cost (r : JobRow) : ℕ := r.2.2.1
private abbrev total (r : JobRow) : ℕ := r.2.2.2.1
private abbrev timings (r : JobRow) : List DigitRow := r.2.2.2.2.1
private abbrev productTrace (r : JobRow) : List DigitRow := r.2.2.2.2.2

private def taskRel (C : ℕ) : Option DigitRow → Option DigitRow → Prop
  | none, none => False
  | none, some _ => True
  | some t, none => t.2 + 1 = C
  | some t, some t' => t.1 ≠ t'.1 ∧ t.2 < t'.2

private def taskMatches (a b : DigitRow) : Prop :=
  a.1 = 1 ∧ (b.1 = 1 ∨ b.1 = 2) ∧ a.2 = b.1

private def jobRel (tasks : List DigitRow) (row : JobRow) : Prop :=
  List.Forall₂ taskMatches tasks (timings row) ∧
    through (taskRel (completion row)) none (timings row)

private def releaseRel (rw : DigitRow) (r : JobRow) : Prop :=
  rw.1 ≤ ((timings r).headD (0, 0)).2 ∧
    through (mulRel (completion r) (cost r) rw.2) none (productTrace r)

private def rowRel (K : ℕ) : Option JobRow → Option JobRow → Prop
  | none, none => True
  | none, some b => cost b = total b
  | some a, none => total a ≤ K
  | some a, some b => jobId a < jobId b ∧ total a + cost b = total b

private def rowsRel (a b : JobRow) : Prop :=
  jobId a = jobId b ∨ ∀ v ∈ timings b, ∀ u ∈ timings a, v ≠ u

private def certificate (i : UnitJobShopReleaseWeightedInstance) (rs : List JobRow) : Prop :=
  i.1.1 = 2 ∧ List.Forall₂ jobRel i.1.2.1 rs ∧ List.Forall₂ releaseRel i.2 rs ∧
    through (rowRel i.1.2.2) none rs ∧ ∀ u ∈ rs, ∀ v ∈ rs, rowsRel u v

private theorem aligned {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (j : Fin xs.length) :
    R (xs.get j) (ys.get ⟨j, h.length_eq ▸ j.isLt⟩) := by
  induction h with
  | nil => exact Fin.elim0 j
  | cons hr _ ih =>
    cases j using Fin.cases with
    | zero => exact hr
    | succ j => exact ih j

private theorem aligned_ofFn {α β : Type} {R : α → β → Prop} (xs : List α)
    (f : Fin xs.length → β) (h : ∀ j, R (xs.get j) (f j)) : List.Forall₂ R xs (List.ofFn f) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.ofFn_succ]
    exact .cons (h 0) (ih (f ∘ Fin.succ) fun j => h j.succ)

private theorem with_last {α : Type} (P : Option α → Option α → Prop)
    (a : α) (xs : List α) :
    through P (some a) xs ↔
      (a :: xs).IsChain (fun x y => P (some x) (some y)) ∧
        P (some ((a :: xs).getLast (List.cons_ne_nil _ _))) none := by
  induction xs generalizing a with
  | nil => simp [through]
  | cons b xs ih => simp [through, ih, List.isChain_cons_cons, and_assoc]

private theorem endpoints {α : Type} {P : Option α → Option α → Prop} {xs : List α}
    (hn : xs ≠ []) :
    through P none xs ↔ P none (some (xs.head hn)) ∧
      xs.IsChain (fun x y => P (some x) (some y)) ∧ P (some (xs.getLast hn)) none := by
  cases xs with
  | nil => exact (hn rfl).elim
  | cons a xs => simp only [through, with_last, List.head_cons]

/-! ### Polynomial-time tests on the decoded rows -/

section Tests

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- Canonicalize just the field to which a raw polynomial-time map is applied.
private theorem readMap [Decodable β] {f : α → β} {g : β → γ}
    (hf : Reads f) (hg : PolyRaw g) : Reads (fun x => g (f x)) := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨C, hC, hc⟩ := Decodable.canon (α := β)
  obtain ⟨G, hG, he⟩ := hg
  refine ⟨_, (hF.comp hC).comp hG, fun hx => ?_⟩
  simp only [Function.comp_apply, hc _ _ (h hx), he, bitDecode_bitEncode]

private theorem checkAligned [Decodable β] [Decodable γ] {l : α → List β} {r : α → List γ}
    {P : α → β → γ → Prop} (hl : Reads l) (hr : Reads r)
    (hp : Checks (fun z : α × β × γ => P z.1 z.2.1 z.2.2)) :
    Checks (fun x => List.Forall₂ (P x) (l x) (r x)) := by
  have hz := readMap (hl.pair hr) PolyRaw.zip
  have ha := Checks.all (p := fun x q => P x q.1 q.2) hz hp
  simpa only [List.forall₂_iff_zip, Prod.forall] using
    (Checks.lengthEq hl (Decoded.Readable.len hr)).and ha

-- Read the endpoints separately. The interior links align the list without its last
-- entry with the list without its first entry.
private theorem checkThrough [Decodable β] {l : α → List β}
    {P : α → Option β → Option β → Prop} (hl : Reads l) (d : β)
    (hn : Checks (fun x => P x none none))
    (hf : ∀ {f}, Reads f → Checks (fun x => P x none (some (f x))))
    (ht : ∀ {f}, Reads f → Checks (fun x => P x (some (f x)) none))
    (hp : Checks (fun z : α × β × β => P z.1 (some z.2.1) (some z.2.2))) :
    Checks (fun x => through (P x) none (l x)) := by
  have he := Checks.lengthEq hl (Reads.const 0)
  have hfirst := hf (Decoded.Readable.get hl (Reads.const 0) d)
  have hlast := ht (readMap hl (g := fun xs => xs.getD (xs.length - 1) d) (by fun_prop))
  have hleft : Reads (fun x => (l x).dropLast) := by
    simp only [List.dropLast_eq_take]
    exact readMap hl (g := fun xs => xs.take (xs.length - 1)) (by fun_prop)
  have hright : Reads (fun x => (l x).tail) := by
    simpa using readMap hl (g := fun xs => xs.drop 1) (by fun_prop)
  have hm := checkAligned (P := fun x a b => P x (some a) (some b)) hleft hright hp
  convert (he.and hn).or (he.not.and (hfirst.and (hm.and hlast))) using 1
  funext x
  apply propext
  by_cases h : l x = []
  · simp [h, through]
  · have hpos := List.length_pos_iff_ne_nil.mpr h
    simp only [endpoints h, List.isChain_iff_forall₂, List.length_eq_zero_iff, h, false_and,
      not_false_eq_true, true_and, false_or, List.getD_eq_getElem _ _ hpos,
      List.getD_eq_getElem _ _ (show (l x).length - 1 < (l x).length by omega),
      List.head_eq_getElem, List.getLast_eq_getElem]

private theorem checkTrue : Checks (fun _ : α => True) := by
  simpa using (Checks.eq (α := α) (Reads.const 0) (Reads.const 0))

private theorem checkJob {ts : α → List DigitRow} {r : α → JobRow}
    (hs : Reads ts) (hr : Reads r) : Checks (fun x => jobRel (ts x) (r x)) := by
  have ht := hr.snd.snd.snd.snd.fst
  unfold jobRel
  apply Checks.and
  · apply checkAligned (P := fun _ => taskMatches) hs ht
    have h : Reads (fun z : α × DigitRow × DigitRow => z.2) := Reads.self.snd
    exact (Checks.eq h.fst.fst (Reads.const 1)).and
      (((Checks.eq h.snd.fst (Reads.const 1)).or (Checks.eq h.snd.fst (Reads.const 2))).and
        (Checks.eq h.fst.snd h.snd.fst))
  · apply checkThrough (P := fun x => taskRel (completion (r x))) ht (0, 0)
    · simpa only [taskRel, not_true_eq_false] using (checkTrue (α := α)).not
    · exact fun _ => checkTrue
    · exact fun h => Checks.eq (Decoded.Readable.add h.snd (Reads.const 1)) hr.snd.fst
    · have h : Reads (fun z : α × DigitRow × DigitRow => z.2) := Reads.self.snd
      exact (Checks.eq h.fst.fst h.snd.fst).not.and (Checks.lt h.fst.snd h.snd.snd)

private theorem checkRelease {rw : α → DigitRow} {r : α → JobRow}
    (hw : Reads rw) (hr : Reads r) : Checks (fun x => releaseRel (rw x) (r x)) := by
  have ht := hr.snd.snd.snd.snd
  unfold releaseRel
  apply Checks.and (Decoded.Test.le hw.fst (readMap ht.fst
    (g := fun ts => (ts.headD (0, 0)).2) (by fun_prop)))
  apply checkThrough (P := fun x => mulRel (completion (r x)) (cost (r x)) (rw x).2) ht.snd (0, 0)
  · simpa only [mulRel, not_true_eq_false] using (checkTrue (α := α)).not
  · exact fun h => (Checks.eq hr.snd.fst h.fst).and (Checks.eq hr.snd.snd.fst h.snd)
  · exact fun h => (Checks.eq h.fst (Reads.const 0)).and (Checks.eq h.snd (Reads.const 0))
  · have h : Reads (fun z : α × DigitRow × DigitRow => z.2) := Reads.self.snd
    have hk := readMap h.fst.fst (g := fun k => k / 2) (by fun_prop)
    have hb := readMap h.fst.fst (g := fun k => k % 2) (BinaryNatGcd.mod2 PolyRaw.id (.const 2))
    have hq := readMap h.snd.snd (g := fun q => 2 * q) (by fun_prop)
    have hm := readMap (hb.pair hw.snd.lift) BinaryNatGcd.raw_natMul
    exact (Checks.eq hk h.snd.fst).and (Checks.eq (Decoded.Readable.add hq hm) h.fst.snd)

end Tests

private theorem checkCertificate : Checks (fun z : UnitJobShopReleaseWeightedInstance ×
    List JobRow => certificate z.1 z.2) := by
  have h : Reads (fun z : UnitJobShopReleaseWeightedInstance × List JobRow => z) := Reads.self
  have hi := h.fst
  have hs := h.snd
  unfold certificate
  apply Checks.and (Checks.eq hi.fst.fst (Reads.const 2))
  apply Checks.and (checkAligned (P := fun _ => jobRel) hi.fst.snd.fst hs
    (checkJob Reads.self.snd.fst Reads.self.snd.snd))
  apply Checks.and (checkAligned (P := fun _ => releaseRel) hi.snd hs
    (checkRelease Reads.self.snd.fst Reads.self.snd.snd))
  apply Checks.and
  · apply checkThrough (P := fun z => rowRel z.1.1.2.2) hs (0, 0, 0, 0, [], [])
    · exact checkTrue
    · exact fun a => Checks.eq a.snd.snd.fst a.snd.snd.snd.fst
    · exact fun a => Decoded.Test.le a.snd.snd.snd.fst hi.fst.snd.snd
    · have p : Reads (fun z : (UnitJobShopReleaseWeightedInstance × List JobRow) ×
          JobRow × JobRow => z.2) := Reads.self.snd
      exact (Checks.lt p.fst.fst p.snd.fst).and (Checks.eq
        (Decoded.Readable.add p.fst.snd.snd.snd.fst p.snd.snd.snd.fst) p.snd.snd.snd.snd.fst)
  · apply Checks.all hs
    apply Checks.all hs.lift
    unfold rowsRel
    apply Checks.or (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst)
    apply Checks.all Reads.self.snd.snd.snd.snd.snd.fst
    apply Checks.all Reads.self.fst.fst.snd.snd.snd.snd.snd.fst
    simp only [ne_eq, Prod.ext_iff]
    exact ((Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst).and
      (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.snd)).not

private theorem timings_nonempty {tasks : List DigitRow} {r : JobRow} (h : jobRel tasks r) :
    timings r ≠ [] := by
  intro he
  have h' := h.2
  rw [he] at h'
  exact h'

private theorem total_bound (K : ℕ) (rs : List JobRow) (h : through (rowRel K) none rs) :
    (rs.map cost).sum ≤ K := by
  have step (r : JobRow) (rs : List JobRow) (h : through (rowRel K) (some r) rs) :
      total r + (rs.map cost).sum ≤ K := by
    induction rs generalizing r with
    | nil => simpa [through, rowRel] using h
    | cons s rs ih =>
      obtain ⟨⟨_, he⟩, hs⟩ := h
      simpa [← he, Nat.add_assoc] using ih s hs
  cases rs with
  | nil => simp
  | cons r rs =>
    obtain ⟨he, hr⟩ := h
    change cost r = total r at he
    rw [List.map_cons, List.sum_cons, he]
    exact step r rs hr

private theorem jobId_chain {rs : List JobRow} {K : ℕ} (h : through (rowRel K) none rs) :
    rs.IsChain (fun a b => jobId a < jobId b) := by
  by_cases hn : rs = []
  · simp [hn]
  · exact ((endpoints hn).mp h).2.1.imp fun _ _ hab => hab.1

private theorem strictMono_fin {n : ℕ} (f : Fin n → ℕ)
    (h : ∀ j k : Fin n, k.val = j.val + 1 → f j < f k) : StrictMono f := by
  cases n with
  | zero => intro j; exact Fin.elim0 j
  | succ n => exact Fin.strictMono_iff_lt_succ.mpr fun _ => h _ _ rfl

private theorem rowId_strict {rs : List JobRow} {K : ℕ} (h : through (rowRel K) none rs) :
    StrictMono (fun j : Fin rs.length => jobId (rs.get j)) := by
  apply strictMono_fin
  intro j k he
  have hk : j.val + 1 < rs.length := he ▸ k.isLt
  simpa only [List.get_eq_getElem, he] using (jobId_chain h).getElem (i := j.val) hk

private theorem length_one {i : UnitJobShopReleaseWeightedInstance} (h : WellFormed i)
    (t : Task i.1) : taskLength i.1 t = 1 :=
  (h.2.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _)).1

private theorem certificate_sound {i : UnitJobShopReleaseWeightedInstance} {rs : List JobRow}
    (h : certificate i rs) : WellFormed i ∧ UnitJobShopReleaseWeightedFeasible i := by
  obtain ⟨hm, hjobs, hrel, htotal, hsep⟩ := h
  let r (j : Fin i.1.2.1.length) : JobRow := rs.get ⟨j, hjobs.length_eq ▸ j.isLt⟩
  have hj (j : Fin i.1.2.1.length) : jobRel (i.1.2.1.get j) (r j) := aligned hjobs j
  have hlen : i.2.length = i.1.2.1.length := hrel.length_eq.trans hjobs.length_eq.symm
  have hr (j : Fin i.1.2.1.length) : releaseRel (i.2.getD j (0, 0)) (r j) := by
    have hj' : j.val < i.2.length := hlen.symm ▸ j.isLt
    simpa [r, List.getD_eq_getElem, hj'] using aligned hrel ⟨j, hj'⟩
  let certTask (t : Task i.1) :=
    (timings (r t.1)).get ⟨t.2, (hj t.1).1.length_eq ▸ t.2.isLt⟩
  have ht (t : Task i.1) : taskMatches ((i.1.2.1.get t.1).get t.2) (certTask t) :=
    aligned (hj t.1).1 t.2
  have hchain (j : Fin i.1.2.1.length) :=
    ((endpoints (timings_nonempty (hj j))).mp (hj j).2).2.1
  have hin (j : Fin i.1.2.1.length) : i.1.2.1.get j ≠ [] := by
    have hne := timings_nonempty (hj j)
    have hlength := (hj j).1.length_eq
    exact List.length_pos_iff_ne_nil.mp (hlength.symm ▸ List.length_pos_iff_ne_nil.mpr hne)
  have hstep (j : Fin i.1.2.1.length) (k k' : Fin (i.1.2.1.get j).length)
      (he : k'.val = k.val + 1) :
      (certTask ⟨j, k⟩).1 ≠ (certTask ⟨j, k'⟩).1 ∧
        (certTask ⟨j, k⟩).2 < (certTask ⟨j, k'⟩).2 := by
    have hk' : k.val + 1 < (i.1.2.1.get j).length := he ▸ k'.isLt
    have hbound : k.val + 1 < (timings (r j)).length := (hj j).1.length_eq ▸ hk'
    have hh := (hchain j).getElem (i := k.val) hbound
    simpa [taskRel, certTask, he] using hh
  have hwf : WellFormed i := by
    refine ⟨hm, ?_, ?_, ?_, hlen⟩
    · intro ts hts
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hts
      exact hin j
    · intro ts hts t htt
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hts
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp htt
      obtain ⟨hl, hp, he⟩ := ht ⟨j, k⟩
      change ((i.1.2.1.get j).get k).2 = (certTask ⟨j, k⟩).1 at he
      change (certTask ⟨j, k⟩).1 = 1 ∨ (certTask ⟨j, k⟩).1 = 2 at hp
      exact ⟨hl, by rcases hp with hp | hp <;> omega, by rcases hp with hp | hp <;> omega⟩
    · intro ts hts
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hts
      rw [List.isChain_iff_getElem]
      intro k hk
      have h := (hstep j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl).1
      simpa [← (ht ⟨j, ⟨k, by omega⟩⟩).2.2, ← (ht ⟨j, ⟨k + 1, hk⟩⟩).2.2] using h
  refine ⟨hwf, fun t => (certTask t).2, ?_, ?_, ?_, ?_, fun j => completion (r j), ?_, ?_⟩
  · intro t t' hp hs
    have hp' : (certTask t).1 = (certTask t').1 :=
      (ht t).2.2.symm.trans (hp.trans (ht t').2.2)
    have heq : certTask t = certTask t' := Prod.ext hp' hs
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := t'
    by_cases he : j = j'
    · subst j'
      have hmono : StrictMono (fun k : Fin (i.1.2.1.get j).length => (certTask ⟨j, k⟩).2) :=
        strictMono_fin _ (fun k k' h => (hstep j k k' h).2)
      have hk := hmono.injective hs
      cases hk
      rfl
    · have hd : jobId (r j) ≠ jobId (r j') :=
        fun hh => he (Fin.ext (congrArg (fun k : Fin rs.length => k.val)
          ((rowId_strict htotal).injective hh)))
      have hdis := hsep (r j) (List.get_mem _ _) (r j') (List.get_mem _ _)
      exact ((hdis.resolve_left hd) _ (List.get_mem _ _) _ (List.get_mem _ _) heq.symm).elim
  · intro _ t' _ hs
    rw [length_one hwf t']
    omega
  · intro j k k' he
    rw [length_one hwf]
    exact (hstep j k k' he).2
  · intro j k hk
    have h₀ := (hr j).1
    rcases hts : timings (r j) with _ | ⟨t, ts⟩
    · exact (timings_nonempty (hj j) hts).elim
    · simpa [certTask, List.get_eq_getElem, hk, hts] using h₀
  · intro j k hk
    rw [length_one hwf]
    have hh := ((endpoints (timings_nonempty (hj j))).mp (hj j).2).2.2
    change ((timings (r j)).getLast _).2 + 1 = completion (r j) at hh
    have hn := (hj j).1.length_eq
    rw [List.getLast_eq_getElem] at hh
    have he : k.val = (timings (r j)).length - 1 := by omega
    change completion (r j) = ((timings (r j)).get _).2 + 1
    simpa only [List.get_eq_getElem, he] using hh.symm
  · have hsum := total_bound _ _ htotal
    have he : rs = List.ofFn r := by
      apply List.ext_getElem
      · simp [hjobs.length_eq]
      · intro n hn hnr
        simp [r]
    rw [he, List.map_ofFn, List.sum_ofFn] at hsum
    have hcost (j : Fin i.1.2.1.length) :
        cost (r j) = (i.2.getD j (0, 0)).2 * completion (r j) := mulRel_sound _ _ _ _ (hr j).2
    simpa only [Function.comp_apply, hcost] using hsum

private def lastTask {i : UnitJobShopReleaseWeightedInstance} (h : WellFormed i)
    (j : Fin i.1.2.1.length) : Fin (i.1.2.1.get j).length :=
  ⟨(i.1.2.1.get j).length - 1, by
    have hn := h.2.1 _ (List.get_mem _ j)
    have hl := List.length_pos_iff_ne_nil.mpr hn
    omega⟩

private theorem val_lastTask {i : UnitJobShopReleaseWeightedInstance} (h : WellFormed i)
    (j : Fin i.1.2.1.length) : (lastTask h j).val + 1 = (i.1.2.1.get j).length := by
  have := (lastTask h j).isLt
  change (i.1.2.1.get j).length - 1 + 1 = _
  omega

private theorem decoded_nat_size {x : Bits} {a : ℕ} (h : bitDecode x = some a) :
    a.size ≤ x.length + 1 := by
  have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le x
  rwa [normalizeNat_eq_encode_decode, Option.some.inj h, BinaryNatEncoding.length_encodeNat] at hn

private theorem instance_sizes {x : Bits} {i : UnitJobShopReleaseWeightedInstance}
    (hi : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ Fintype.card (Task i.1) ≤ x.length ∧
    i.1.2.2.size ≤ x.length + 1 ∧
    ∀ r ∈ i.2, r.1.size ≤ x.length + 1 := by
  obtain ⟨⟨m, jobs, K⟩, rs⟩ := i
  obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hi
  obtain ⟨_, c, rfl, -, hc⟩ := decoded_pair_parts ha
  obtain ⟨_, k, rfl, hjobs, hk⟩ := decoded_pair_parts hc
  have hl := decoded_list_length_le hjobs
  have hs := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hjobs
  have hK := decoded_nat_size hk
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, ?_, by omega, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have he : jobs.map List.length =
        List.ofFn (fun j : Fin jobs.length => (jobs.get j).length) := by
      simp
    rw [he, List.sum_ofFn] at hs
    exact hs.trans (by omega)
  · intro r hr
    have hd := sum_le_of_decode (fun p : DigitRow => p.1.size) (fun s p hp => by
      obtain ⟨_, _, rfl, h, -⟩ := decoded_pair_parts hp
      have := decoded_nat_size h
      rw [List.length_append, length_delimit]
      omega) hb
    exact (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans (hd.trans (by omega))

-- Above the largest release date and the objective bound, retain the order of
-- distinct occupied times by replacing each time with its rank in that suffix.
private theorem compress {i : UnitJobShopReleaseWeightedInstance} (h : WellFormed i)
    (hf : UnitJobShopReleaseWeightedFeasible i) (B : ℕ) (hK : i.1.2.2 ≤ B)
    (hB : ∀ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).1 ≤ B) :
    ∃ τ : Task i.1 → ℕ, (∀ t, τ t ≤ B + Fintype.card (Task i.1)) ∧
      (∀ t t', taskProcessor i.1 t = taskProcessor i.1 t' → τ t = τ t' → t = t') ∧
      (∀ j (k k' : Fin (i.1.2.1.get j).length), k'.val = k.val + 1 → τ ⟨j, k⟩ < τ ⟨j, k'⟩) ∧
      (∀ j (k : Fin (i.1.2.1.get j).length), k.val = 0 → (i.2.getD j (0, 0)).1 ≤ τ ⟨j, k⟩) ∧
      ∑ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).2 * (τ ⟨j, lastTask h j⟩ + 1) ≤ i.1.2.2 := by
  classical
  obtain ⟨σ, hsep, _, hstep, hrel, C, hC, hsum⟩ := hf
  let times := Finset.univ.image σ
  let past (u : ℕ) := times.filter fun v => B ≤ v ∧ v < u
  let f (u : ℕ) := min u B + (past u).card
  have fixed (u : ℕ) (hu : u ≤ B) : f u = u := by
    have he : past u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hh := (Finset.mem_filter.mp hv).2
      omega
    simp [f, he, min_eq_left hu]
  have mono (t t' : Task i.1) (htt : σ t < σ t') : f (σ t) < f (σ t') := by
    by_cases ht : σ t < B
    · have hmin : σ t < min (σ t') B := lt_min htt ht
      rw [fixed _ ht.le]
      exact hmin.trans_le (Nat.le_add_right _ _)
    · have hsub : past (σ t) ⊂ past (σ t') := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro v hv
          obtain ⟨hm, hb, hh⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hm, hb, hh.trans htt⟩
        · intro he
          have hmem : σ t ∈ past (σ t') :=
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩,
              Nat.le_of_not_gt ht, htt⟩
          rw [← he] at hmem
          exact (Nat.lt_irrefl _ (Finset.mem_filter.mp hmem).2.2)
      have hl := Finset.card_lt_card hsub
      exact Nat.add_lt_add_of_le_of_lt (min_le_min_right _ htt.le) hl
  let τ (t : Task i.1) := f (σ t)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hc : (past (σ t)).card ≤ Fintype.card (Task i.1) :=
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq Finset.card_univ)
    change min (σ t) B + (past (σ t)).card ≤ _
    exact Nat.add_le_add (min_le_right _ _) hc
  · intro t t' hp he
    apply hsep _ _ hp
    rcases lt_trichotomy (σ t) (σ t') with hlt | hh | hgt
    · exact ((mono _ _ hlt).ne he).elim
    · exact hh
    · exact ((mono _ _ hgt).ne he.symm).elim
  · intro j k k' he
    have hh := hstep j k k' he
    rw [length_one h] at hh
    exact mono _ _ hh
  · intro j k hk
    exact (le_min (hrel j k hk) (hB j)).trans (Nat.le_add_right _ _)
  · convert hsum using 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hw : (i.2.getD j (0, 0)).2 = 0
    · rw [hw, Nat.zero_mul, Nat.zero_mul]
    · have hcost : (i.2.getD j (0, 0)).2 * C j ≤ i.1.2.2 :=
        (Finset.single_le_sum (f := fun j : Fin i.1.2.1.length => (i.2.getD j (0, 0)).2 * C j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum
      have hc : C j ≤ B :=
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hw)).trans (hcost.trans hK)
      have he := hC j (lastTask h j) (val_lastTask h j)
      rw [length_one h] at he
      change _ * (f (σ ⟨j, lastTask h j⟩) + 1) = _
      rw [fixed _ (by omega), ← he]

private def nthCost {n : ℕ} (f : Fin n → ℕ) (j : ℕ) : ℕ :=
  if h : j < n then f ⟨j, h⟩ else 0

private def certRows {i : UnitJobShopReleaseWeightedInstance} (h : WellFormed i)
    (τ : Task i.1 → ℕ) : List JobRow :=
  let C (j : Fin i.1.2.1.length) := τ ⟨j, lastTask h j⟩ + 1
  let w (j : Fin i.1.2.1.length) := (i.2.getD j (0, 0)).2
  List.ofFn fun j => (j.val, C j, w j * C j,
    ∑ k ∈ Finset.range (j.val + 1), nthCost (fun j => w j * C j) k,
    List.ofFn fun k : Fin (i.1.2.1.get j).length => (taskProcessor i.1 ⟨j, k⟩, τ ⟨j, k⟩),
    trace (w j) (C j))

private theorem certRows_correct {i : UnitJobShopReleaseWeightedInstance} (h : WellFormed i)
    (τ : Task i.1 → ℕ)
    (hsep : ∀ t t', taskProcessor i.1 t = taskProcessor i.1 t' → τ t = τ t' → t = t')
    (hstep : ∀ j (k k' : Fin (i.1.2.1.get j).length), k'.val = k.val + 1 → τ ⟨j, k⟩ < τ ⟨j, k'⟩)
    (hrel : ∀ j (k : Fin (i.1.2.1.get j).length), k.val = 0 → (i.2.getD j (0, 0)).1 ≤ τ ⟨j, k⟩)
    (hcost : ∑ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).2 * (τ ⟨j, lastTask h j⟩ + 1) ≤
      i.1.2.2) :
    certificate i (certRows h τ) := by
  let n := i.1.2.1.length
  let C (j : Fin n) := τ ⟨j, lastTask h j⟩ + 1
  let w (j : Fin n) := (i.2.getD j (0, 0)).2
  let f (j : Fin n) := w j * C j
  let ts (j : Fin n) := List.ofFn fun k : Fin (i.1.2.1.get j).length =>
    (taskProcessor i.1 ⟨j, k⟩, τ ⟨j, k⟩)
  let r (j : Fin n) : JobRow := (j.val, C j, f j,
    ∑ k ∈ Finset.range (j.val + 1), nthCost f k, ts j, trace (w j) (C j))
  change certificate i (List.ofFn r)
  have ht (j : Fin n) : ts j ≠ [] := by
    have hh := (lastTask h j).isLt
    simpa [ts, ← List.length_pos_iff_ne_nil] using (by omega : 0 < (i.1.2.1.get j).length)
  have hre (j : Fin n) (hj : j.val < i.2.length) : i.2[j.val] = i.2.getD j (0, 0) :=
    (List.getD_eq_getElem _ _ hj).symm
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · apply aligned_ofFn
    intro j
    refine ⟨aligned_ofFn _ _ (fun k => ?_), ?_⟩
    · obtain ⟨hl, hp, hp'⟩ := h.2.2.1 _ (List.get_mem _ j) _ (List.get_mem _ k)
      change 1 ≤ ((i.1.2.1.get j).get k).2 at hp
      change ((i.1.2.1.get j).get k).2 ≤ 2 at hp'
      exact ⟨hl, by
        change ((i.1.2.1.get j).get k).2 = 1 ∨ ((i.1.2.1.get j).get k).2 = 2
        omega, rfl⟩
    · change through (taskRel (C j)) none (ts j)
      rw [endpoints (ht j)]
      refine ⟨trivial, ?_, ?_⟩
      · rw [List.isChain_iff_getElem]
        intro k hk
        have hk' : k + 1 < (i.1.2.1.get j).length := by simpa [ts] using hk
        have hc := (h.2.2.2.1 _ (List.get_mem _ j)).getElem (i := k) hk'
        have hs := hstep j ⟨k, by omega⟩ ⟨k + 1, hk'⟩ rfl
        simpa [ts, taskRel, taskProcessor, List.get_eq_getElem] using And.intro hc hs
      · change ((ts j).getLast _).2 + 1 = C j
        rw [List.getLast_eq_getElem]
        simp [ts, C, lastTask]
  · apply List.forall₂_of_length_eq_of_get
    · simpa using h.2.2.2.2
    · intro j hj hj'
      let jf : Fin n := ⟨j, by simpa using hj'⟩
      change releaseRel i.2[j] ((List.ofFn r)[j])
      rw [List.getElem_ofFn, hre jf hj]
      change _ ≤ ((ts jf).headD (0, 0)).2 ∧ _
      refine ⟨?_, trace_correct (w jf) (C jf)⟩
      have hk : 0 < (i.1.2.1.get jf).length := Nat.zero_lt_of_lt (lastTask h jf).isLt
      have hh : (ts jf).headD (0, 0) = (ts jf)[0]'(by simpa [ts] using hk) := by
        rw [List.headD_eq_head?_getD, List.head?_eq_getElem?]
        rw [List.getElem?_eq_getElem (by simpa [ts] using hk)]
        rfl
      rw [hh]
      simpa only [ts, List.getElem_ofFn] using hrel jf ⟨0, hk⟩ rfl
  · by_cases hn : n = 0
    · have he : List.ofFn r = [] := List.eq_nil_of_length_eq_zero (by simpa using hn)
      rw [he]
      trivial
    · have hne : List.ofFn r ≠ [] := by
        apply List.length_pos_iff_ne_nil.mp
        simpa only [List.length_ofFn] using Nat.pos_of_ne_zero hn
      rw [endpoints hne]
      have hhead : (List.ofFn r).head hne = r ⟨0, Nat.pos_of_ne_zero hn⟩ := by
        rw [List.head_eq_getElem, List.getElem_ofFn]
      refine ⟨?_, ?_, ?_⟩
      · rw [hhead]
        simp [r, rowRel, nthCost, Nat.pos_of_ne_zero hn]
      · rw [List.isChain_iff_getElem]
        intro j hj
        have hfin : j + 1 < n := by simpa using hj
        simp only [List.getElem_ofFn, r, rowRel]
        refine ⟨Nat.lt_succ_self _, ?_⟩
        change (∑ k ∈ Finset.range (j + 1), nthCost f k) + f ⟨j + 1, hfin⟩ =
          ∑ k ∈ Finset.range (j + 1 + 1), nthCost f k
        rw [Finset.sum_range_succ (nthCost f) (j + 1)]
        simp only [nthCost, dite_eq_left hfin]
      · rw [List.getLast_eq_getElem, List.getElem_ofFn]
        change (∑ k ∈ Finset.range (((List.ofFn r).length - 1) + 1), nthCost f k) ≤ _
        have he : ((List.ofFn r).length - 1) + 1 = n := by
          rw [List.length_ofFn]
          omega
        rw [he, ← Fin.sum_univ_eq_sum_range]
        simpa [nthCost, f, w, C] using hcost
  · intro a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hb
    by_cases he : j = j'
    · subst j'
      exact Or.inl rfl
    · refine Or.inr (fun v hv u hu huv => ?_)
      change v ∈ ts j' at hv
      change u ∈ ts j at hu
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hu
      obtain ⟨k', rfl⟩ := List.mem_ofFn.mp hv
      exact he (congrArg Sigma.fst (hsep ⟨j, k⟩ ⟨j', k'⟩
        (congrArg Prod.fst huv.symm) (congrArg Prod.snd huv.symm)))

private theorem trace_bounds (w k : ℕ) :
    (trace w k).length ≤ k.size + 1 ∧ ∀ q ∈ trace w k, q.1 ≤ k ∧ q.2 ≤ w * k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [trace]
    split
    · rename_i hk
      subst k
      simp
    · rename_i hk
      have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide : 1 < 2)
      obtain ⟨hl, hb⟩ := ih _ hlt
      have hs := congrArg List.length (encodeNat_eq_cons hk)
      simp only [BinaryNatEncoding.length_encodeNat, List.length_cons] at hs
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨h₁, h₂⟩ := hb q hq
        exact ⟨h₁.trans hlt.le, h₂.trans (Nat.mul_le_mul_left _ hlt.le)⟩

private def rowSize (m : ℕ) : ℕ := 8 * m + 5 + 3 * ((m + 1) * (2 * (3 * m + 1) + 1))

private theorem encode_row_bound (m : ℕ) (r : JobRow)
    (hj : (jobId r).size ≤ m) (hC : (completion r).size ≤ m)
    (hc : (cost r).size ≤ m) (ht : (total r).size ≤ m)
    (hTs : (timings r).length ≤ m + 1)
    (hTr : (productTrace r).length ≤ m + 1)
    (hT : ∀ q ∈ timings r, q.1.size ≤ m ∧ q.2.size ≤ m)
    (hR : ∀ q ∈ productTrace r, q.1.size ≤ m ∧ q.2.size ≤ m) :
    (bitEncode r).length ≤ rowSize m := by
  have bound (l : List DigitRow) (hl : l.length ≤ m + 1)
      (hs : ∀ q ∈ l, q.1.size ≤ m ∧ q.2.size ≤ m) :
      (bitEncode l).length ≤ (m + 1) * (2 * (3 * m + 1) + 1) := by
    refine (length_bitEncode_list_le (l := l) (m := 3 * m + 1) (fun q hq => ?_)).trans
      (Nat.mul_le_mul_right _ hl)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    obtain ⟨ha, hb⟩ := hs q hq
    omega
  have ha := bound _ hTs hT
  have hb := bound _ hTr hR
  obtain ⟨j, C, c, t, ts, tr⟩ := r
  simp only [jobId, completion, cost, total, timings, productTrace] at hj hC hc ht ha hb
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, rowSize]
  omega

private noncomputable def witnessPolynomial : Polynomial ℕ :=
  let n : Polynomial ℕ := Polynomial.X
  let m := n + 3
  n * (2 * (8 * m + 5 + 3 * ((m + 1) * (2 * (3 * m + 1) + 1))) + 1)

private theorem witnessPolynomial_eval (n : ℕ) :
    witnessPolynomial.eval n = n * (2 * rowSize (n + 3) + 1) := by
  simp [witnessPolynomial, rowSize, Polynomial.eval_add, Polynomial.eval_mul]

private theorem bounded_certificate {x : Bits} {i : UnitJobShopReleaseWeightedInstance}
    (hi : bitDecode x = some i) (h : WellFormed i) (hf : UnitJobShopReleaseWeightedFeasible i) :
    ∃ rs, (bitEncode (α := List JobRow) rs).length ≤ witnessPolynomial.eval x.length ∧
      certificate i rs := by
  obtain ⟨hJobs, hTasks, hK, hRelease⟩ := instance_sizes hi
  let n := x.length
  let m := n + 3
  let B : ℕ := 2 ^ (n + 1)
  have hK' : i.1.2.2 < B := Nat.size_le.mp hK
  have rBound (j : Fin i.1.2.1.length) : (i.2.getD j (0, 0)).1 ≤ B := by
    have hj : j.val < i.2.length := h.2.2.2.2.symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    exact (Nat.size_le.mp (hRelease _ (List.getElem_mem hj))).le
  obtain ⟨τ, hb, hsep, hstep, hrel, hsum⟩ := compress h hf B hK'.le rBound
  refine ⟨certRows h τ, ?_, certRows_correct h τ hsep hstep hrel hsum⟩
  rw [witnessPolynomial_eval]
  refine (length_bitEncode_list_le (l := certRows h τ) (m := rowSize m) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [certRows] using hJobs))
  change ∀ r ∈ certRows h τ, (bitEncode r).length ≤ rowSize m
  intro r hr
  unfold certRows at hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  let C (j : Fin i.1.2.1.length) := τ ⟨j, lastTask h j⟩ + 1
  let f (j : Fin i.1.2.1.length) := (i.2.getD j (0, 0)).2 * C j
  let times := List.ofFn fun k : Fin (i.1.2.1.get j).length =>
    (taskProcessor i.1 ⟨j, k⟩, τ ⟨j, k⟩)
  have mall (a : ℕ) (ha : a ≤ B + n + 1) : a.size ≤ m := by
    apply Nat.size_le.mpr
    have hn : n + 1 < B := Nat.lt_two_pow_self
    change a < 2 ^ (n + 3)
    rw [show n + 3 = (n + 1) + 2 by omega, pow_add]
    change a < B * 4
    omega
  have hC : (C j).size ≤ m :=
    mall _ (Nat.add_le_add_right ((hb _).trans (Nat.add_le_add_left hTasks _)) _)
  have hTot : (∑ k ∈ Finset.range (j.val + 1), nthCost f k) ≤ i.1.2.2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_of_lt j.isLt)) (fun _ _ _ => Nat.zero_le _)) ?_
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [nthCost, f, C] using hsum
  have hc : f j ≤ i.1.2.2 :=
    (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum
  have ht : times.length ≤ m + 1 := by
    have hj : (i.1.2.1.get j).length ≤ Fintype.card (Task i.1) := by
      rw [← Fintype.card_fin (n := (i.1.2.1.get j).length)]
      exact Fintype.card_le_of_injective (fun k => (⟨j, k⟩ : Task i.1))
        (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
    simp only [times, List.length_ofFn]
    omega
  have htr := trace_bounds (i.2.getD j (0, 0)).2 (C j)
  refine encode_row_bound m _
    (mall _ (by
      change j.val ≤ _
      have := j.isLt
      omega))
    hC (mall _ (by change f j ≤ _; omega)) (mall _ (hTot.trans (by omega))) ht
    (htr.1.trans (Nat.add_le_add_right hC 1)) ?_ ?_
  · intro q hq
    change q ∈ times at hq
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
    have hcl := (h.2.2.1 _ (List.get_mem _ j) _ (List.get_mem _ k)).2.2
    have hB : n + 1 < B := Nat.lt_two_pow_self
    refine ⟨mall _ (hcl.trans (by omega)), mall _ ?_⟩
    exact (hb ⟨j, k⟩).trans ((Nat.add_le_add_left hTasks B).trans (Nat.le_succ _))
  · intro q hq
    obtain ⟨h₁, h₂⟩ := htr.2 q hq
    change q.2 ≤ f j at h₂
    exact ⟨(Nat.size_le_size h₁).trans hC, mall _ (by omega)⟩

private theorem membership : unitJobShopReleaseWeightedDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hd := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable UnitJobShopReleaseWeightedInstance := polyDecodable_prod
    (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hd) hn)) hd
  have hr : PolyDecodable JobRow := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hd hd))))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ UnitJobShopReleaseWeightedFeasible i)
    (check := certificate) hi (polyDecodable_list hr) witnessPolynomial (fun x => ?_)
    checkCertificate (fun _ _ h => certificate_sound h) (fun _ _ hx h => ?_)
  · cases hx : bitDecode (α := UnitJobShopReleaseWeightedInstance) x <;>
      simp [unitJobShopReleaseWeightedDec, hx]
  · obtain ⟨rs, hl, hc⟩ := bounded_certificate hx h.1 h.2
    exact ⟨rs, hc, hl⟩

end Helpers

/-- **J2|p_ij=1;r_j|Σw_jC_j belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem unitJobShopReleaseWeighted_mem_NP :
    unitJobShopReleaseWeightedDec ∈ Cslib.Complexity.NP
    := by
  exact membership

end MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted
