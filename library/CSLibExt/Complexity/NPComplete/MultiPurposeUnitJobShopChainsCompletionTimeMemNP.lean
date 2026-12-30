/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTimeDefs
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.GaleRyser

/-!
# Two-machine unit-time multi-purpose job shops with chains belong to NP

Each certificate row gives the completion time of a job, the cumulative completion time through
that job, and the machine and start time of each operation. Strict growth of completion times
along the arcs certifies acyclicity. All loops run over lists, including a supplied list of
indices: checking that it contains the relevant lengths and is closed under predecessors
prevents skipped checks. Neither the verifier nor the certificate enumerates the time horizon.

The verifier comes from `Test.verifier` of `PolynomialEncoding.Decoded`. It rejects an instance
or a certificate that does not decode, which is a polynomial-time check for both types, and
otherwise runs the certificate check, composed from that module's `Readable` maps and `Test`
predicates. These are correct on every successful decoding, so even noncanonical payloads are
interpreted by the decision problem's decoder.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open MultiPurposeJobShopThreeJobs (MPMWellFormed Operation IsMPMJobShopSchedule opLength eligible)

/-! ### The certificate and its checks -/

private abbrev Instance := MultiPurposeUnitJobShopChainsCompletionTimeInstance
private abbrev Job := List (ℕ × List ℕ)
private abbrev Rows := List (ℕ × ℕ × List (ℕ × ℕ))
private abbrev Certificate := List ℕ × Rows

-- Total lookups also specify how to interpret a short certificate. A missing operation gets
-- machine zero, which fails the eligibility test in any well-formed instance.
private def job (i : Instance) (j : ℕ) : Job := i.1.2.1.getD j []
private def row (w : Certificate) (j : ℕ) := w.2.getD j (0, 0, [])
private def slot (w : Certificate) (j k : ℕ) := (row w j).2.2.getD k (0, 0)

/-- Structural checks other than acyclicity, together with the precedence checks. -/
private def Valid (i : Instance) (w : Certificate) : Prop :=
  MPMWellFormed 2 i.1 ∧ (∀ l ∈ i.1.2.1, ∀ o ∈ l, o.1 = 1) ∧
    (∀ a ∈ i.2, a.1 < i.1.2.1.length ∧ a.2 < i.1.2.1.length) ∧
    (∀ a ∈ i.2, ∀ b ∈ i.2, a.1 = b.1 → a = b) ∧
    (∀ a ∈ i.2, ∀ b ∈ i.2, a.2 = b.2 → a = b) ∧
    ∀ a ∈ i.2, (row w a.1).1 < (row w a.2).1 ∧ (row w a.1).1 ≤ (slot w a.2 0).2

/-- The index list is closed downwards and contains the lengths of the outer and inner lists. -/
private def Covers (i : Instance) (r : List ℕ) : Prop :=
  (∀ n ∈ r, n ≠ 0 → ∃ k ∈ r, k + 1 = n) ∧ (∃ n ∈ r, i.1.2.1.length = n) ∧
    ∀ l ∈ i.1.2.1, ∃ n ∈ r, l.length = n

/-- Local checks for a job: running total, machine eligibility, order and completion time. -/
private def Local (i : Instance) (w : Certificate) (j : ℕ) : Prop :=
  (row w j).2.1 ≤ i.1.2.2 ∧ (j = 0 → (row w j).1 = (row w j).2.1) ∧
    ∀ k ∈ w.1, k < (job i j).length →
      (slot w j k).1 ∈ ((job i j).getD k (0, [])).2 ∧
      ∀ l ∈ w.1, k + 1 = l →
        (l < (job i j).length → (slot w j k).2 < (slot w j l).2) ∧
        ((job i j).length = l → (slot w j k).2 + 1 = (row w j).1)

/-- The cumulative totals link at successive jobs, and a machine at a given start time
identifies a unique operation. The two job indices need not differ. -/
private def Compatible (i : Instance) (w : Certificate) (j j' : ℕ) : Prop :=
  (j + 1 = j' → (row w j).2.1 + (row w j').1 = (row w j').2.1) ∧
    ∀ k ∈ w.1, k < (job i j).length → ∀ k' ∈ w.1, k' < (job i j').length →
      slot w j k = slot w j' k' → j = j' ∧ k = k'

private def Check (i : Instance) (w : Certificate) : Prop :=
  Valid i w ∧ Covers i w.1 ∧
    ∀ j ∈ w.1, j < i.1.2.1.length → Local i w j ∧
      ∀ j' ∈ w.1, j' < i.1.2.1.length → Compatible i w j j'

section Polynomial

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {i : α → Instance}
  {w : α → Certificate} {j k : α → ℕ}

private theorem testPairEq {u v : α → ℕ × ℕ} (hu : Readable u) (hv : Readable v) :
    Test fun a => u a = v a := by
  simpa only [Prod.ext_iff] using (Test.eq hu.fst hv.fst).and (.eq hu.snd hv.snd)

private theorem testNonempty {l : α → List β} (hl : Readable l) : Test fun a => l a ≠ [] := by
  simpa only [List.length_pos_iff] using Test.lt (.const 0) hl.len

private theorem readJob (hi : Readable i) (hj : Readable j) :
    Readable fun a => job (i a) (j a) := hi.fst.snd.fst.get hj []

private theorem readRow (hw : Readable w) (hj : Readable j) :
    Readable fun a => row (w a) (j a) := hw.snd.get hj (0, 0, [])

private theorem readSlot (hw : Readable w) (hj : Readable j) (hk : Readable k) :
    Readable fun a => slot (w a) (j a) (k a) := (readRow hw hj).snd.snd.get hk (0, 0)

private theorem testValid : Test fun a : Instance × Certificate => Valid a.1 a.2 := by
  unfold Valid MPMWellFormed
  have h : Readable (fun a : Instance × Certificate => a) := .input
  have hJ := h.fst.fst.snd.fst
  have hA := h.fst.snd
  refine .and (.and (.eq h.fst.fst.fst (.const 2)) (.and (.all hJ ?_)
    (.and (.all hJ ?_) (.all hJ ?_)))) (.and (.all hJ ?_) (.and (.all hA ?_)
    (.and (.all hA ?_) (.and (.all hA ?_) (.all hA ?_)))))
  · exact testNonempty Readable.input.snd
  · exact .all Readable.input.snd (testNonempty Readable.input.snd.snd)
  · refine .all Readable.input.snd (.all Readable.input.snd.snd ?_)
    exact .and (.le (.const 1) Readable.input.snd)
      (.le Readable.input.snd Readable.input.fst.fst.fst.fst.fst.fst)
  · exact .all Readable.input.snd (.eq Readable.input.snd.fst (.const 1))
  · exact .and (.lt Readable.input.snd.fst hJ.lift.len) (.lt Readable.input.snd.snd hJ.lift.len)
  · exact .all hA.lift (.imp (.eq Readable.input.fst.snd.fst Readable.input.snd.fst)
      (testPairEq Readable.input.fst.snd Readable.input.snd))
  · exact .all hA.lift (.imp (.eq Readable.input.fst.snd.snd Readable.input.snd.snd)
      (testPairEq Readable.input.fst.snd Readable.input.snd))
  · have t : Readable (fun a : (Instance × Certificate) × ℕ × ℕ => a) := .input
    have c := (readRow t.fst.snd t.snd.fst).fst
    exact .and (.lt c (readRow t.fst.snd t.snd.snd).fst)
      (.le c (readSlot t.fst.snd t.snd.snd (.const 0)).snd)

private theorem testCovers : Test fun a : Instance × Certificate => Covers a.1 a.2.1 := by
  have h : Readable (fun a : Instance × Certificate => a) := .input
  refine .and (.all h.snd.fst ?_) (.and (.ex h.snd.fst ?_) (.all h.fst.fst.snd.fst ?_))
  · exact .imp (Test.eq Readable.input.snd (.const 0)).not (.ex h.snd.fst.lift
      (.eq (Readable.input.snd.add (.const 1)) Readable.input.fst.snd))
  · exact .eq h.fst.fst.snd.fst.lift.len Readable.input.snd
  · exact .ex h.snd.fst.lift (.eq Readable.input.fst.snd.len Readable.input.snd)

private theorem testLocal : Test fun a : (Instance × Certificate) × ℕ =>
    Local a.1.1 a.1.2 a.2 := by
  have h : Readable (fun a : (Instance × Certificate) × ℕ => a) := .input
  have r := readRow h.fst.snd h.snd
  refine .and (.le r.snd.fst h.fst.fst.fst.snd.snd) (.and
    (.imp (.eq h.snd (.const 0)) (.eq r.fst r.snd.fst)) (.all h.fst.snd.fst ?_))
  have t : Readable (fun a : ((Instance × Certificate) × ℕ) × ℕ => a) := .input
  have l := readJob t.fst.fst.fst t.fst.snd
  have s := readSlot t.fst.fst.snd t.fst.snd t.snd
  refine .imp (.lt t.snd l.len) (.and (.mem s.fst (l.get t.snd (0, [])).snd)
    (.all t.fst.fst.snd.fst ?_))
  have u : Readable (fun a : (((Instance × Certificate) × ℕ) × ℕ) × ℕ => a) := .input
  have w := u.fst.fst.fst.snd
  have j := u.fst.fst.snd
  have m := readJob u.fst.fst.fst.fst j
  have start := (readSlot w j u.fst.snd).snd
  exact .imp (.eq (u.fst.snd.add (.const 1)) u.snd) (.and
    (.imp (.lt u.snd m.len) (.lt start (readSlot w j u.snd).snd))
    (.imp (.eq m.len u.snd) (.eq (start.add (.const 1)) (readRow w j).fst)))

private theorem testCompatible : Test fun a : ((Instance × Certificate) × ℕ) × ℕ =>
    Compatible a.1.1.1 a.1.1.2 a.1.2 a.2 := by
  have h : Readable (fun a : ((Instance × Certificate) × ℕ) × ℕ => a) := .input
  have r := readRow h.fst.fst.snd h.fst.snd
  have r' := readRow h.fst.fst.snd h.snd
  refine .and (.imp (.eq (h.fst.snd.add (.const 1)) h.snd)
    (.eq (r.snd.fst.add r'.fst) r'.snd.fst)) (.all h.fst.fst.snd.fst ?_)
  have t : Readable (fun a : (((Instance × Certificate) × ℕ) × ℕ) × ℕ => a) := .input
  refine .imp (.lt t.snd (readJob t.fst.fst.fst.fst t.fst.fst.snd).len)
    (.all t.fst.fst.fst.snd.fst ?_)
  have u : Readable (fun a : ((((Instance × Certificate) × ℕ) × ℕ) × ℕ) × ℕ => a) := .input
  have w := u.fst.fst.fst.fst.snd
  have j := u.fst.fst.fst.snd
  have j' := u.fst.fst.snd
  exact .imp (.lt u.snd (readJob u.fst.fst.fst.fst.fst j').len)
    (.imp (testPairEq (readSlot w j u.fst.snd) (readSlot w j' u.snd))
      (.and (.eq j j') (.eq u.fst.snd u.snd)))

private theorem testCheck : Test fun a : Instance × Certificate => Check a.1 a.2 := by
  refine .and testValid (.and testCovers (.all Readable.input.snd.fst ?_))
  exact .imp (.lt Readable.input.snd Readable.input.fst.fst.fst.snd.fst.len)
    (.and testLocal (.all Readable.input.fst.snd.fst
      (.imp (.lt Readable.input.snd Readable.input.fst.fst.fst.fst.snd.fst.len) testCompatible)))

end Polynomial

/-! ### Recovering a schedule from any accepting certificate -/

variable {i : Instance} {w : Certificate}

private theorem job_get (i : Instance) (j : Fin i.1.2.1.length) :
    job i j = i.1.2.1.get j := List.getD_eq_getElem _ _ j.isLt

private theorem unitLength (hw : WellFormed i) (t : Operation i.1) : opLength i.1 t = 1 :=
  hw.2.1 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)

private theorem Covers.down {r : List ℕ} (h : Covers i r) {m n : ℕ}
    (hn : ∃ k ∈ r, n = k) (hm : m ≤ n) : m ∈ r := by
  obtain ⟨_, hk, rfl⟩ := hn
  refine Nat.decreasingInduction' ?_ hm hk
  intro k _ _ hs
  obtain ⟨l, hl, he⟩ := h.1 _ hs (Nat.succ_ne_zero _)
  exact Nat.succ.inj he ▸ hl

private theorem validWellFormed (h : Valid i w) : WellFormed i := by
  obtain ⟨hm, hu, hb, ht, hh, ha⟩ := h
  refine ⟨hm, hu, hb, ht, hh, fun j hj => ?_⟩
  have hlt := Relation.TransGen.lift (p := fun m n : ℕ => m < n)
    (fun k : Fin i.1.2.1.length => (row w k).1) (r := Arc i)
    (fun _ _ e => (ha _ e).1) j j hj
  rw [Relation.transGen_eq_self] at hlt
  exact lt_irrefl _ hlt

private theorem total_le (h : Check i w) :
    ∑ j : Fin i.1.2.1.length, (row w j).1 ≤ i.1.2.2 := by
  have hm := fun j (hj : j < i.1.2.1.length) => h.2.1.down h.2.1.2.1 hj.le
  have hs : ∀ j, j < i.1.2.1.length →
      ∑ k ∈ Finset.range (j + 1), (row w k).1 = (row w j).2.1 := by
    intro j hj
    rw [Finset.sum_range_succ]
    induction j with
    | zero => simpa using (h.2.2 0 (hm 0 hj) hj).1.2.1 rfl
    | succ j ih =>
      have hj' : j < i.1.2.1.length := by omega
      rw [Finset.sum_range_succ, ih hj']
      exact ((h.2.2 j (hm j hj') hj').2 _ (hm _ hj) hj).1 rfl
  rw [Fin.sum_univ_eq_sum_range (fun k => (row w k).1)]
  cases he : i.1.2.1.length with
  | zero => simp
  | succ j =>
    have hj : j < i.1.2.1.length := by omega
    rw [hs j hj]
    exact (h.2.2 j (hm j hj) hj).1.1

private theorem check_sound (h : Check i w) :
    WellFormed i ∧ MultiPurposeUnitJobShopChainsCompletionTimeFeasible i := by
  have hw := validWellFormed h.1
  have hj := fun j : Fin i.1.2.1.length => h.2.1.down h.2.1.2.1 j.isLt.le
  have hk := fun (j : Fin i.1.2.1.length) {k : ℕ} (hk : k ≤ (i.1.2.1.get j).length) =>
    h.2.1.down (h.2.1.2.2 _ (List.get_mem _ j)) hk
  have hop := fun (j : Fin i.1.2.1.length) (k : Fin (i.1.2.1.get j).length) => by
    have hl := (h.2.2 _ (hj j) j.isLt).1.2.2
    rw [job_get i j] at hl
    exact hl k (hk j k.isLt.le) k.isLt
  refine ⟨hw, fun t => (slot w t.1 t.2).1, fun t => (slot w t.1 t.2).2,
    ⟨?_, ?_, ?_⟩, ?_, fun j => (row w j).1, ?_, total_le h⟩
  · rintro ⟨j, k⟩
    have he := (hop j k).1
    rw [List.getD_eq_getElem _ _ k.isLt] at he
    exact he
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hne ha _ _
    rw [unitLength hw, unitLength hw]
    have hc := ((h.2.2 _ (hj j) j.isLt).2 _ (hj j') j'.isLt).2
    rw [job_get i j, job_get i j'] at hc
    have hs : (slot w j k).2 ≠ (slot w j' k').2 := by
      intro he
      obtain ⟨ej, ek⟩ := hc _ (hk j k.isLt.le) k.isLt _ (hk j' k'.isLt.le) k'.isLt
        (Prod.ext ha he)
      obtain rfl := Fin.ext ej
      obtain rfl := Fin.ext ek
      exact hne rfl
    exact lt_or_gt_of_ne hs
  · intro j k k' he
    rw [unitLength hw]
    exact ((hop j k).2 _ (hk j k'.isLt.le) he.symm).1 k'.isLt
  · intro j j' ha k k' he he'
    rw [unitLength hw]
    have hc := ((hop j k).2 _ (hk j (le_refl _)) he).2 rfl
    change (slot w j k).2 + 1 ≤ (slot w j' k').2
    rw [hc, he']
    exact (h.1.2.2.2.2.2 _ ha).2
  · intro j k he
    rw [unitLength hw]
    exact ((hop j k).2 _ (hk j (le_refl _)) he).2 rfl |>.symm

/-! ### Tabulating a feasible schedule -/

open MathlibExt.Combinatorics.GaleRyserWanted (prefixSum)

private theorem prefix_le {n B : ℕ} {C : Fin n → ℕ} (hs : ∑ j, C j ≤ B) (j : Fin n) :
    prefixSum C (j.val + 1) ≤ B := by
  rw [Finset.sum_fin_eq_sum_range] at hs
  exact (Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)).trans hs

section Table

variable (i : Instance) (a σ : Operation i.1 → ℕ) (C : Fin i.1.2.1.length → ℕ) (n : ℕ)

private def table : Rows :=
  List.ofFn fun j => (C j, prefixSum C (j.val + 1),
    List.ofFn fun k => (a ⟨j, k⟩, σ ⟨j, k⟩))

private def cert : Certificate := (List.range (n + 1), table i a σ C)

private theorem row_cert (j : Fin i.1.2.1.length) :
    row (cert i a σ C n) j = (C j, prefixSum C (j.val + 1),
      List.ofFn fun k => (a ⟨j, k⟩, σ ⟨j, k⟩)) := by
  simp only [row, cert, table]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem slot_cert (j : Fin i.1.2.1.length) (k : Fin (i.1.2.1.get j).length) :
    slot (cert i a σ C n) j k = (a ⟨j, k⟩, σ ⟨j, k⟩) := by
  unfold slot
  rw [row_cert, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

end Table

variable {a σ : Operation i.1 → ℕ} {C : Fin i.1.2.1.length → ℕ}

private theorem start_lt_completion (hw : WellFormed i) (hs : IsMPMJobShopSchedule i.1 a σ)
    (hc : ∀ j (k : Fin (i.1.2.1.get j).length), k.1 + 1 = (i.1.2.1.get j).length →
      C j = σ ⟨j, k⟩ + opLength i.1 ⟨j, k⟩) (t : Operation i.1) : σ t < C t.1 := by
  obtain ⟨j, k⟩ := t
  refine Nat.decreasingInduction' (motive := fun m => ∀ u : Fin (i.1.2.1.get j).length,
    u.val + 1 = m → σ ⟨j, u⟩ < C j) ?_ (Nat.succ_le_of_lt k.isLt) ?_ k rfl
  · intro m hm _ ih u hu
    have he := hs.2.2 j u ⟨m, hm⟩ hu.symm
    rw [unitLength hw] at he
    exact lt_trans he (ih ⟨m, hm⟩ rfl)
  · intro u hu
    rw [hc j u hu, unitLength hw]
    exact Nat.lt_succ_self _

private theorem cert_local (hw : WellFormed i) (hs : IsMPMJobShopSchedule i.1 a σ)
    (hc : ∀ j (k : Fin (i.1.2.1.get j).length), k.1 + 1 = (i.1.2.1.get j).length →
      C j = σ ⟨j, k⟩ + opLength i.1 ⟨j, k⟩)
    (hK : ∑ j, C j ≤ i.1.2.2) (n : ℕ) (j : Fin i.1.2.1.length) :
    Local i (cert i a σ C n) j := by
  unfold Local
  rw [row_cert, job_get]
  refine ⟨prefix_le hK j, ?_, ?_⟩
  · intro hj
    change C j = prefixSum C (j.val + 1)
    rw [prefixSum, Finset.sum_range_succ, dite_eq_left j.isLt]
    simp only [hj, Finset.sum_range_zero, zero_add]
    exact congrArg C (Fin.ext hj)
  intro k _ hk
  rw [slot_cert i a σ C n j ⟨k, hk⟩, List.getD_eq_getElem _ _ hk]
  refine ⟨hs.1 ⟨j, ⟨k, hk⟩⟩, ?_⟩
  intro l _ hl
  constructor
  · intro hl'
    rw [slot_cert i a σ C n j ⟨l, hl'⟩]
    have he := hs.2.2 j ⟨k, hk⟩ ⟨l, hl'⟩ hl.symm
    rw [unitLength hw] at he
    exact he
  · intro he
    have eq := hc j ⟨k, hk⟩ (hl.trans he.symm)
    rw [unitLength hw] at eq
    exact eq.symm

private theorem cert_compatible (hw : WellFormed i) (hs : IsMPMJobShopSchedule i.1 a σ)
    (C : Fin i.1.2.1.length → ℕ) (n : ℕ) (j j' : Fin i.1.2.1.length) :
    Compatible i (cert i a σ C n) j j' := by
  unfold Compatible
  rw [row_cert, row_cert, job_get i j, job_get i j']
  constructor
  · intro he
    change prefixSum C (j.val + 1) + C j' = prefixSum C (j'.val + 1)
    rw [he, prefixSum, prefixSum, Finset.sum_range_succ, dite_eq_left j'.isLt]
  intro k _ hk k' _ hk' he
  rw [slot_cert i a σ C n j ⟨k, hk⟩, slot_cert i a σ C n j' ⟨k', hk'⟩] at he
  obtain ⟨ha, ht⟩ := Prod.mk.inj he
  have eq : (⟨j, ⟨k, hk⟩⟩ : Operation i.1) = ⟨j', ⟨k', hk'⟩⟩ := by
    by_contra hne
    have hno := hs.2.1 _ _ hne ha (by rw [unitLength hw]; decide) (by rw [unitLength hw]; decide)
    rw [unitLength hw, unitLength hw, ht] at hno
    omega
  exact ⟨congrArg (fun t : Operation i.1 => t.1.val) eq,
    congrArg (fun t : Operation i.1 => t.2.val) eq⟩

/-! ### Bounding and supplying the certificate -/

private theorem input_bounds {x : List Bool} (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ (∀ l ∈ i.1.2.1, l.length ≤ x.length) ∧
      i.1.2.2.size ≤ x.length + 1 := by
  obtain ⟨⟨m, jobs, B⟩, arcs⟩ := i
  obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
  obtain ⟨u, v, rfl, -, hv⟩ := decoded_pair_parts hp
  obtain ⟨s, t, rfl, hs, ht⟩ := decoded_pair_parts hv
  have hsum := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hs
  have hn := decoded_list_length_le hs
  have hB := ResourceConstrainedScheduling.size_decodeNat_le t
  have he : decodeNat t = B := Option.some.inj ht
  rw [he] at hB
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, fun l hl => ?_, by omega⟩
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hl)
  omega

private theorem cert_length {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i)
    (ha : ∀ t, a t ∈ eligible i.1 t) (ht : ∀ t, σ t < C t.1) (hK : ∑ j, C j ≤ i.1.2.2) :
    (bitEncode (cert i a σ C x.length)).length ≤ 48 * (x.length + 2) ^ 3 := by
  obtain ⟨hn, hL, hB⟩ := input_bounds hx
  have hr := bounded_nat_list_encode_length_le (List.range (x.length + 1)) (x.length + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  have hC (j : Fin i.1.2.1.length) : C j ≤ i.1.2.2 :=
    (Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hK
  have hsize {b : ℕ} (hb : b ≤ i.1.2.2) : b.size ≤ x.length + 2 :=
    (Nat.size_le_size hb).trans (hB.trans (Nat.le_succ _))
  have hrows := ResourceConstrainedScheduling.length_encode_entries_le (table i a σ C)
    (x.length + 2) x.length (by
      intro e he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      refine ⟨hsize (hC j), hsize (prefix_le hK j), ?_, ?_⟩
      · rw [List.length_ofFn]
        exact hL _ (List.get_mem _ j)
      intro q hq
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
      have hm := (hw.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ k) _ (ha ⟨j, k⟩)).2
      rw [hw.1.1] at hm
      exact ⟨(Nat.size_le_size hm).trans (by change 2 ≤ x.length + 2; omega),
        hsize ((ht ⟨j, k⟩).le.trans (hC j))⟩)
  have hl : (table i a σ C).length ≤ x.length := by simpa [table] using hn
  have hb := hrows.trans (Nat.mul_le_mul_right _ hl)
  change (delimit (bitEncode (List.range (x.length + 1))) ++ (bitEncode (table i a σ C))).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

private theorem check_complete {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : MultiPurposeUnitJobShopChainsCompletionTimeFeasible i) :
    ∃ w : Certificate, (bitEncode w).length ≤ 48 * (x.length + 2) ^ 3 ∧ Check i w := by
  obtain ⟨a, σ, hs, harc, C, hc, hK⟩ := hf
  have ht := start_lt_completion hw hs hc
  refine ⟨cert i a σ C x.length, cert_length hx hw hs.1 ht hK, ?_, ?_, ?_⟩
  · refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, fun e he => ?_⟩
    obtain ⟨hj, hj'⟩ := hw.2.2.1 e he
    let j : Fin i.1.2.1.length := ⟨e.1, hj⟩
    let j' : Fin i.1.2.1.length := ⟨e.2, hj'⟩
    have hpos (b : Fin i.1.2.1.length) : 0 < (i.1.2.1.get b).length :=
      List.length_pos_iff.mpr (hw.1.2.1 _ (List.get_mem _ b))
    let k : Fin (i.1.2.1.get j).length := ⟨(i.1.2.1.get j).length - 1, by have := hpos j; omega⟩
    let k' : Fin (i.1.2.1.get j').length := ⟨0, hpos j'⟩
    have hk : k.val + 1 = (i.1.2.1.get j).length := Nat.sub_add_cancel (hpos j)
    have h := harc j j' he k k' hk rfl
    rw [← hc j k hk] at h
    rw [row_cert i a σ C _ j, row_cert i a σ C _ j', slot_cert i a σ C _ j' k']
    exact ⟨lt_of_le_of_lt h (ht ⟨j', k'⟩), h⟩
  · obtain ⟨hn, hL, -⟩ := input_bounds hx
    refine ⟨fun n hn' hne => ?_, ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩,
      fun l hl => ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le (hL l hl)), rfl⟩⟩
    exact ⟨n - 1, List.mem_range.mpr ((Nat.sub_le n 1).trans_lt (List.mem_range.mp hn')),
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)⟩
  · intro j _ hj
    exact ⟨cert_local hw hs hc hK _ ⟨j, hj⟩, fun j' _ hj' =>
      cert_compatible hw hs C _ ⟨j, hj⟩ ⟨j', hj'⟩⟩

/-- **MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|chains;p_ij=1|ΣC_i` belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem multiPurposeUnitJobShopChainsCompletionTime_mem_NP :
    multiPurposeUnitJobShopChainsCompletionTimeDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hp := polyDecodable_list (polyDecodable_prod hn hn)
  have hJ := polyDecodable_list (polyDecodable_list (polyDecodable_prod hn (polyDecodable_list hn)))
  obtain ⟨V, hV, h⟩ := testCheck.verifier
    (polyDecodable_prod (polyDecodable_prod hn (polyDecodable_prod hJ hn)) hp)
    (polyDecodable_prod (polyDecodable_list hn)
      (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hp))))
  refine ⟨Polynomial.C 48 * (Polynomial.X + Polynomial.C 2) ^ 3, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [multiPurposeUnitJobShopChainsCompletionTimeDec, hx, h]
  | some i =>
    simp only [multiPurposeUnitJobShopChainsCompletionTimeDec, hx, decide_eq_true_eq, h]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hb, hc⟩ := check_complete hx hw hf
      exact ⟨bitEncode w, by simpa using hb, i, w, rfl, bitDecode_bitEncode w, hc⟩
    · rintro ⟨_, -, _, _, ⟨⟩, -, hc⟩
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime
