/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTimeDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# NP membership for two-processor no-wait job-shop total completion time

A row contains the starts of a job followed by its completion time. Thus every finish is
already in the next cell, even for a task of length zero. Another row records prefix sums of
completion times. To iterate over positions with the framed-list verifier, the certificate
also supplies a list of indices. We require it to contain zero and to be closed under each
successor needed for a lookup. It need not be sorted or free of duplicates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open JobShopScheduling (JobShopSchedulingInstance Task taskLength taskProcessor)

/-- Iterate over a list's positions, supplying the successor as a binary payload too. -/
private def Walk {β : Type} (L : List ℕ) (xs : List β) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ n ∈ L, n < xs.length → ∃ m ∈ L, n + 1 = m ∧ P n m

private theorem Walk.run {β : Type} {L : List ℕ} {xs : List β} {P : ℕ → ℕ → Prop}
    (h : Walk L xs P) (hz : 0 ∈ L) (n : ℕ) (hn : n < xs.length) : P n (n + 1) := by
  have mem : n ∈ L := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      obtain ⟨m, hm, rfl, -⟩ := h n (ih (by omega)) (by omega)
      exact hm
  obtain ⟨m, _, rfl, hp⟩ := h n mem hn
  exact hp

private theorem Walk.range {β : Type} {N : ℕ} {xs : List β} {P : ℕ → ℕ → Prop}
    (hl : xs.length ≤ N) (h : ∀ n, n < xs.length → P n (n + 1)) :
    Walk (List.range (N + 1)) xs P :=
  fun n _ hn => ⟨n + 1, List.mem_range.mpr (by omega), rfl, h n hn⟩

private abbrev Jobs := List (List (ℕ × ℕ))
private abbrev Table := List (List ℕ)
private abbrev Cert := List ℕ × List ℕ × Table

private def row (J : Jobs) (j : ℕ) := J.getD j []
private def cell (J : Jobs) (j k : ℕ) := (row J j).getD k (0, 0)
private def time (T : Table) (j k : ℕ) := (T.getD j []).getD k 0

/-- Compare the indicated task to every task on its processor. Equal starts must identify
positions, not just equal task data. -/
private def machine (L : List ℕ) (J : Jobs) (T : Table) (j k s : ℕ) : Prop :=
  Walk L J fun b _ => Walk L (row J b) fun d _ =>
    (cell J j k).2 = (cell J b d).2 →
      (time T j k = time T b d → j = b ∧ k = d) ∧
      (time T j k < time T b d → time T j s ≤ time T b d)

private def checkJob (L S : List ℕ) (J : Jobs) (T : Table) (K j r : ℕ) : Prop :=
  0 < (row J j).length ∧ S.getD r 0 ≤ K ∧
  Walk L (row J j) fun k s =>
    1 ≤ (cell J j k).2 ∧ (cell J j k).2 ≤ 2 ∧
    time T j k + (cell J j k).1 = time T j s ∧
    (s < (row J j).length → (cell J j k).2 ≠ (cell J j s).2) ∧
    (¬ s < (row J j).length → S.getD j 0 + time T j s = S.getD r 0) ∧
    machine L J T j k s

private def check (i : JobShopSchedulingInstance) (w : Cert) : Prop :=
  i.1 = 2 ∧ 0 < i.2.2 ∧ (∃ z ∈ w.1, z = 0) ∧ w.2.1.getD 0 0 = 0 ∧
    Walk w.1 i.2.1 (checkJob w.1 w.2.1 i.2.1 w.2.2 i.2.2)

private theorem testCheck : Tests (fun q : JobShopSchedulingInstance × Cert => check q.1 q.2) := by
  unfold check checkJob machine Walk cell row time
  repeat' first
    | apply Tests.both
    | apply Reads.all
    | apply Reads.ex
    | apply Tests.neg
    | apply Tests.imp
    | apply Reads.ltLen
    | apply Reads.lt
    | apply Reads.le
    | apply Reads.eq
    | exact source
    | apply Reads.left
    | apply Reads.right
    | apply Reads.getD
    | apply Reads.add
    | exact fixed _

/-! ### Reading a schedule from a passing table -/

private theorem row_get (J : Jobs) (j : Fin J.length) : row J j.val = J.get j :=
  List.getD_eq_getElem J [] j.isLt

private theorem cell_get (J : Jobs) (j : Fin J.length) (k : Fin (J.get j).length) :
    cell J j.val k.val = (J.get j).get k := by
  rw [cell, row_get, List.getD_eq_getElem _ _ k.isLt]; rfl

private theorem sound {i : JobShopSchedulingInstance} {w : Cert} (h : check i w) :
    WellFormed i ∧ TwoProcessorNoWaitJobShopTotalCompletionTimeFeasible i := by
  obtain ⟨hm, hK, ⟨_, hz, rfl⟩, hzero, hwalk⟩ := h
  let J := i.2.1
  let S := w.2.1
  let T := w.2.2
  have job (j : Fin J.length) := hwalk.run hz j.val j.isLt
  have len (j : Fin J.length) : 0 < (J.get j).length := by
    rw [← row_get]; exact (job j).1
  have step (j : Fin J.length) (k : Fin (J.get j).length) :=
    (job j).2.2.run hz k.val (by rw [row_get]; exact k.isLt)
  have finish (j : Fin J.length) (k : Fin (J.get j).length) :
      time T j k + taskLength i ⟨j, k⟩ = time T j (k.val + 1) := by
    change time T j k + ((J.get j).get k).1 = _
    rw [← cell_get]; exact (step j k).2.2.1
  have both (j : Fin J.length) (k : Fin (J.get j).length)
      (b : Fin J.length) (d : Fin (J.get b).length) :=
    (((step j k).2.2.2.2.2.run hz b.val b.isLt).run hz d.val (by rw [row_get]; exact d.isLt))
  constructor
  · refine ⟨⟨by omega, ?_, ?_, ?_, hK⟩, hm⟩
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      exact List.ne_nil_of_length_pos (len j)
    · intro a ha t ht
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht
      rw [← cell_get, hm]
      exact ⟨(step j k).1, (step j k).2.1⟩
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      apply List.isChain_iff_getElem.mpr
      intro k hk
      have hn := (step j ⟨k, Nat.lt_of_succ_lt hk⟩).2.2.2.1 (by rw [row_get]; exact hk)
      rw [cell_get, cell_get _ j ⟨k + 1, hk⟩] at hn
      exact hn
  let C : ℕ → ℕ := fun j => time T j (row J j).length
  refine ⟨fun t => time T t.1 t.2, ?_, ?_, ?_, ?_, fun j => C j, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨b, d⟩ hp he
    have hb := both j k b d
    rw [cell_get, cell_get] at hb
    obtain ⟨hj, hk⟩ := (hb hp).1 he
    obtain rfl := Fin.ext hj
    obtain rfl := Fin.ext hk
    rfl
  · rintro ⟨b, d⟩ ⟨j, k⟩ hp he
    have hb := both j k b d
    rw [cell_get, cell_get] at hb
    exact (finish j k).le.trans ((hb hp.symm).2 he)
  · intro j k k' hk
    exact (finish j k).le.trans (by rw [← hk])
  · intro j k k' hk
    exact (show time T j k' = time T j (k.val + 1) by rw [hk]).trans (finish j k).symm
  · intro j k hk
    change time T j (row i.2.1 j).length = _
    rw [row_get, ← hk]
    exact (finish j k).symm
  · have totals (n : ℕ) (hn : n ≤ J.length) :
        ∑ j ∈ Finset.range n, C j = S.getD n 0 ∧ S.getD n 0 ≤ i.2.2 := by
      induction n with
      | zero => exact ⟨by simpa using hzero.symm, hzero.le.trans (Nat.zero_le _)⟩
      | succ n ih =>
        let j : Fin J.length := ⟨n, hn⟩
        let k : Fin (J.get j).length := ⟨(J.get j).length - 1, by have := len j; omega⟩
        have last : k.val + 1 = (row J j).length := by
          rw [row_get]; exact Nat.sub_add_cancel (len j)
        have e := (step j k).2.2.2.2.1 (by rw [last]; exact lt_irrefl _)
        rw [last] at e
        rw [Finset.sum_range_succ, (ih (by omega)).1]
        exact ⟨e, (job j).2.1⟩
    rw [Fin.sum_univ_eq_sum_range]
    exact (totals J.length le_rfl).1.le.trans (totals J.length le_rfl).2

/-! ### Constructing a short certificate -/

private def timeline {i : JobShopSchedulingInstance} (σ : Task i → ℕ)
    (C : Fin i.2.1.length → ℕ) (j : Fin i.2.1.length) (n : ℕ) :=
  if h : n < (i.2.1.get j).length then σ ⟨j, ⟨n, h⟩⟩ else C j

private def matrix {i : JobShopSchedulingInstance} (σ : Task i → ℕ)
    (C : Fin i.2.1.length → ℕ) : Table :=
  List.ofFn fun j : Fin i.2.1.length =>
    List.ofFn fun k : Fin ((i.2.1.get j).length + 1) => timeline σ C j k

private theorem matrix_time {i : JobShopSchedulingInstance} (σ : Task i → ℕ)
    (C : Fin i.2.1.length → ℕ) (j : Fin i.2.1.length) (k : ℕ)
    (hk : k ≤ (i.2.1.get j).length) : time (matrix σ C) j k = timeline σ C j k := by
  unfold time matrix
  rw [List.getD_eq_getElem (n := j.val) _ _ (by simp), List.getElem_ofFn,
    List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]

private def accum {n : ℕ} (C : Fin n → ℕ) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, if h : j < n then C ⟨j, h⟩ else 0

private def sums {n : ℕ} (C : Fin n → ℕ) : List ℕ :=
  List.ofFn fun r : Fin (n + 1) => accum C r

private theorem sums_get {n : ℕ} (C : Fin n → ℕ) (r : ℕ) (hr : r ≤ n) :
    (sums C).getD r 0 = accum C r := by
  unfold sums
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hr), List.getElem_ofFn]

private theorem accum_le {n : ℕ} (C : Fin n → ℕ) (r : ℕ) (hr : r ≤ n) :
    accum C r ≤ ∑ j, C j := by
  rw [Finset.sum_fin_eq_sum_range]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hr)

private theorem complete {x : List Bool} {i : JobShopSchedulingInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : TwoProcessorNoWaitJobShopTotalCompletionTimeFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ 21 * (x.length + 1) ^ 3 ∧ check i w := by
  obtain ⟨⟨_, hnonempty, hproc, hchain, hK⟩, hm⟩ := hw
  obtain ⟨σ, hinj, hsep, _, hnw, C, hlast, hsum⟩ := hf
  have hn := decoded_middle_list_length_le hx
  obtain ⟨m, p, he, _, hp⟩ := decoded_pair_parts hx
  obtain ⟨jobs, K, rfl, hj, hk⟩ := decoded_pair_parts hp
  replace he := congrArg List.length he
  simp only [List.length_append, length_delimit] at he
  have hl (j : Fin i.2.1.length) : (i.2.1.get j).length ≤ x.length := by
    have hs := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hj
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem _ j))).trans
      (hs.trans (by omega))
  have hsize : i.2.2.size ≤ x.length + 1 := by
    have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le K
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hk] at hb
    exact hb.trans (by omega)
  have start (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      time (matrix σ C) j k = σ ⟨j, k⟩ := by
    rw [matrix_time _ _ _ _ k.isLt.le]; simp [timeline]
  have next (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ = timeline σ C j (k.val + 1) := by
    unfold timeline
    split
    · next h => exact (hnw j k ⟨_, h⟩ rfl).symm
    · exact (hlast j k (by omega)).symm
  refine ⟨(List.range (x.length + 1), sums C, matrix σ C), ?_, ?_⟩
  · let a := (x.length + 1) * (2 * (x.length + 1) + 1)
    have hL : (bitEncode (List.range (x.length + 1))).length ≤ a :=
      bounded_nat_list_encode_length_le _ _ (by simp) (fun _ h => List.mem_range.mp h)
    have hS : (bitEncode (sums C)).length ≤ a := by
      refine (list_nat_encode_length_le _ _ ?_).trans (Nat.mul_le_mul_right _ (by
        simpa [sums] using hn))
      intro b hb
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hb
      exact (Nat.size_le_size ((accum_le C r (Nat.le_of_lt_succ r.isLt)).trans hsum)).trans hsize
    have hT : (bitEncode (matrix σ C)).length ≤ (x.length + 1) * (2 * a + 1) := by
      refine (length_bitEncode_list_le ?_).trans (Nat.mul_le_mul_right _ (by
        simpa [matrix] using hn.trans (Nat.le_succ _)))
      intro R hR
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hR
      refine (list_nat_encode_length_le _ _ ?_).trans (Nat.mul_le_mul_right _ (by
        simpa using hl j))
      intro b hb
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
      have leC : timeline σ C j k ≤ C j := by
        refine Nat.decreasingInduction' (motive := fun m => timeline σ C j m ≤ C j)
          ?_ (Nat.le_of_lt_succ k.isLt) ?_
        · intro m hm _ ih
          have e := next j ⟨m, hm⟩
          have he : timeline σ C j m = σ ⟨j, ⟨m, hm⟩⟩ := by
            simp only [timeline, dite_eq_left hm]
          rw [he]
          exact (Nat.le_add_right _ _).trans (e.le.trans ih)
        · simp [timeline]
      have hC : C j ≤ ∑ a, C a :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact (Nat.size_le_size (leC.trans (hC.trans hsum))).trans hsize
    calc
      _ ≤ 2 * a + 1 + (2 * a + 1 + (x.length + 1) * (2 * a + 1)) := by
        simp only [length_bitEncode_prod]
        omega
      _ ≤ 21 * (x.length + 1) ^ 3 := by unfold a; ring_nf; omega
  · refine ⟨hm, hK, ⟨0, List.mem_range.mpr (by omega), rfl⟩, ?_, Walk.range hn ?_⟩
    · change (sums C).getD 0 0 = 0
      rw [sums_get _ _ (Nat.zero_le _)]
      simp [accum]
    intro a ha
    let j : Fin i.2.1.length := ⟨a, ha⟩
    change checkJob _ (sums C) i.2.1 (matrix σ C) i.2.2 j (j.val + 1)
    have hr : (row i.2.1 j).length ≤ x.length := by rw [row_get]; exact hl j
    refine ⟨?_, ?_, Walk.range hr ?_⟩
    · rw [row_get]; exact List.length_pos_iff.mpr (hnonempty _ (List.get_mem _ j))
    · rw [sums_get _ _ j.isLt]; exact (accum_le C _ j.isLt).trans hsum
    intro u hu
    rw [row_get] at hu
    let k : Fin (i.2.1.get j).length := ⟨u, hu⟩
    have hp := hproc _ (List.get_mem _ j) _ (List.get_mem _ k)
    rw [hm] at hp
    have finish := (next j k).trans (matrix_time σ C j (u + 1) hu).symm
    rw [cell_get _ j k, start j k, row_get]
    refine ⟨hp.1, hp.2, finish, ?_, ?_, ?_⟩
    · intro hs
      rw [cell_get _ j ⟨u + 1, hs⟩]
      exact List.isChain_iff_getElem.mp (hchain _ (List.get_mem _ j)) u hs
    · intro hs
      rw [sums_get _ _ j.isLt.le, sums_get _ _ j.isLt, matrix_time _ _ _ _ hu]
      unfold timeline
      split
      · contradiction
      · simp [accum, Finset.sum_range_succ, j.isLt]
    · refine Walk.range hn ?_
      intro b hb
      let p : Fin i.2.1.length := ⟨b, hb⟩
      refine Walk.range (by rw [row_get _ p]; exact hl p) ?_
      intro d hd
      rw [row_get _ p] at hd
      let q : Fin (i.2.1.get p).length := ⟨d, hd⟩
      rw [cell_get _ j k, cell_get _ p q, start j k, start p q]
      intro he
      constructor
      · intro e
        have eq := hinj ⟨j, k⟩ ⟨p, q⟩ he e
        exact ⟨congrArg (fun t : Task i => t.1.val) eq, congrArg (fun t : Task i => t.2.val) eq⟩
      · intro hlt
        exact finish.ge.trans (hsep ⟨p, q⟩ ⟨j, k⟩ he.symm hlt)

/-- **TWO-PROCESSOR NO-WAIT JOB-SHOP TOTAL COMPLETION TIME belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitJobShopTotalCompletionTime_mem_NP :
    twoProcessorNoWaitJobShopTotalCompletionTimeDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hj := polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hn))
  have hi : PolyDecodable JobShopSchedulingInstance :=
    polyDecodable_prod hn (polyDecodable_prod hj hn)
  have hc : PolyDecodable Cert := polyDecodable_prod hl
    (polyDecodable_prod hl (polyDecodable_list hl))
  refine DecodedInputTests.mem_NP_of_checks (check := check)
    (good := fun i => WellFormed i ∧ TwoProcessorNoWaitJobShopTotalCompletionTimeFeasible i)
    hi hc (Polynomial.C 21 * (Polynomial.X + 1) ^ 3) (fun x => ?_) testCheck
    (fun _ _ => sound) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := JobShopSchedulingInstance) x <;>
      simp [twoProcessorNoWaitJobShopTotalCompletionTimeDec, hx]
  · obtain ⟨w, hb, hw⟩ := complete hx hg.1 hg.2
    exact ⟨w, hw, by simpa using hb⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime
