/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsCompletionTimeDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# NP membership for two-processor unit-time job shops with chains

`twoProcessorUnitJobShopChainsCompletionTime_mem_NP` uses a table of start times,
a list of completion times and a shared list of indices for the bounded checks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsCompletionTime

section Helpers

open Cslib.Complexity.PolynomialEncoding.Decoded
open BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

private abbrev Inst := TwoProcessorUnitJobShopChainsCompletionTimeInstance
private abbrev Cert := List ℕ × List (List ℕ) × List ℕ

variable {A : Type}

-- A common index list suffices for every loop. Check closure under successor
-- up to the local list length, so a short list can never omit an obligation.
private def loop (d : List ℕ) (l : List A) (P : ℕ → Prop) : Prop :=
  (¬ ∀ j ∈ d, ¬ j = 0) ∧ ∀ j ∈ d, j < l.length → (¬ ∀ k ∈ d, ¬ k = j + 1) ∧ P j

private theorem loop.mem {d : List ℕ} {l : List A} {P : ℕ → Prop} (h : loop d l P)
    (j : ℕ) (hj : j ≤ l.length) : j ∈ d := by
  induction j with
  | zero => by_contra hn; exact h.1 fun k hk e => hn (e ▸ hk)
  | succ j ih =>
    by_contra hn
    exact (h.2 j (ih (by omega)) hj).1 fun k hk e => hn (e ▸ hk)

private theorem loop.out {d : List ℕ} {l : List A} {P : ℕ → Prop} (h : loop d l P)
    (j : ℕ) (hj : j < l.length) : P j :=
  (h.2 j (h.mem j hj.le) hj).2

private theorem loop.build {n : ℕ} {l : List A} {P : ℕ → Prop} (hl : l.length ≤ n)
    (h : ∀ j, j < l.length → P j) : loop (List.range (n + 1)) l P :=
  ⟨fun e => e 0 (by simp) rfl, fun j _ hj =>
    ⟨fun e => e (j + 1) (List.mem_range.mpr (by omega)) rfl, h j hj⟩⟩

private abbrev row (i : Inst) (j : ℕ) := i.1.2.1.getD j []
private abbrev proc (i : Inst) (j k : ℕ) := ((row i j).getD k (0, 0)).2
private abbrev start (w : Cert) (j k : ℕ) := (w.2.1.getD j []).getD k 0
private abbrev finish (w : Cert) (j : ℕ) := w.2.2.getD j 0

private def arcsOK (i : Inst) (w : Cert) : Prop :=
  ∀ a ∈ i.2, a.1 < i.1.2.1.length ∧ a.2 < i.1.2.1.length ∧
    finish w a.1 < finish w a.2 ∧ ¬ start w a.2 0 < finish w a.1 ∧
    ∀ b ∈ i.2, (a.1 = b.1 → a.2 = b.2) ∧ (a.2 = b.2 → a.1 = b.1)

private def uniqueOK (i : Inst) (w : Cert) (j k : ℕ) : Prop :=
  loop w.1 i.1.2.1 fun u => loop w.1 (row i u) fun v =>
    proc i j k = proc i u v → start w j k = start w u v → j = u ∧ k = v

private def rowsOK (i : Inst) (w : Cert) : Prop :=
  loop w.1 i.1.2.1 fun j => 0 < (row i j).length ∧
    loop w.1 (row i j) fun k =>
      ((row i j).getD k (0, 0)).1 = 1 ∧ 0 < proc i j k ∧ (¬ 2 < proc i j k) ∧
      ((row i j).length = k + 1 → finish w j = start w j k + 1) ∧
      (k + 1 < (row i j).length →
        (¬ proc i j k = proc i j (k + 1)) ∧ start w j k < start w j (k + 1)) ∧
      uniqueOK i w j k

private def check (i : Inst) (w : Cert) : Prop :=
  i.1.1 = 2 ∧ 0 < i.1.2.2 ∧ (¬ i.1.2.2 < w.2.2.sum) ∧
    (∀ j ∈ w.1, i.1.2.1.length = j → w.2.2.length = j) ∧ arcsOK i w ∧ rowsOK i w

set_option maxHeartbeats 1000000 in
-- The nested checks generate a separate composition proof for every field access.
private theorem checkTest : Tests (fun p : Inst × Cert => check p.1 p.2) := by
  unfold check arcsOK rowsOK finish start proc row
  repeat' first
    | apply Tests.both
    | apply Tests.neg
    | apply Reads.all
    | apply Tests.imp
    | apply Reads.ltLen
    | apply Reads.lenEq
    | apply Reads.eq
    | apply Reads.lt
    | apply Reads.getD
    | apply Reads.total
    | apply Reads.add
    | apply Reads.left
    | apply Reads.right
    | exact source
    | apply fixed

open JobShopScheduling (Task taskProcessor taskLength)

private abbrev Job (i : Inst) := Fin i.1.2.1.length
private abbrev Pos (i : Inst) (j : Job i) := Fin (i.1.2.1.get j).length

private theorem row_eq (i : Inst) (j : Job i) : row i j = i.1.2.1.get j :=
  List.getD_eq_getElem _ _ j.isLt

private theorem proc_eq (i : Inst) (j : Job i) (k : Pos i j) :
    proc i j k = taskProcessor i.1 ⟨j, k⟩ := by
  rw [proc, row_eq, List.getD_eq_getElem _ _ k.isLt]
  rfl

private theorem unit_eq {i : Inst} (hw : WellFormed i) (t : Task i.1) :
    taskLength i.1 t = 1 :=
  hw.2.2.1 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)

private theorem sum_finish (i : Inst) (w : Cert) (h : w.2.2.length = i.1.2.1.length) :
    ∑ j : Job i, finish w j = w.2.2.sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [h]
  intro j hj hj'
  simp only [List.getElem_ofFn, finish, List.getD_eq_getElem _ _ hj']

private theorem sound {i : Inst} {w : Cert} (h : check i w) :
    WellFormed i ∧ TwoProcessorUnitJobShopChainsCompletionTimeFeasible i := by
  obtain ⟨hm, hb, hs, hc, ha, hr⟩ := h
  have rows (j : Job i) := hr.out j j.isLt
  have nonempty (j : Job i) : 0 < (i.1.2.1.get j).length := by
    rw [← row_eq]
    exact (rows j).1
  have task (j : Job i) (k : Pos i j) := (rows j).2.out k (by rw [row_eq]; exact k.isLt)
  have arc (j u : Job i) (e : Arc i j u) := ha (j.val, u.val) e
  have inc (j u : Job i) (e : Relation.TransGen (Arc i) j u) :
      finish w j < finish w u := by
    induction e with
    | single e => exact (arc _ _ e).2.2.1
    | tail _ e ih => exact lt_trans ih (arc _ _ e).2.2.1
  have hw : WellFormed i := by
    refine ⟨⟨by omega, ?_, ?_, ?_, hb⟩, hm, ?_, ?_, ?_, ?_, fun j e => lt_irrefl _ (inc j j e)⟩
    · intro l hl
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hl
      exact List.ne_nil_of_length_pos (nonempty j)
    · intro l hl t ht
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hl
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht
      change 1 ≤ taskProcessor i.1 ⟨j, k⟩ ∧ taskProcessor i.1 ⟨j, k⟩ ≤ i.1.1
      rw [← proc_eq, hm]
      exact ⟨(task j k).2.1, le_of_not_gt (task j k).2.2.1⟩
    · intro l hl
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hl
      apply List.isChain_iff_getElem.mpr
      intro k hk
      have ht := ((task j ⟨k, by omega⟩).2.2.2.2.1 (by rw [row_eq]; exact hk)).1
      have hk' : k < (i.1.2.1.get j).length := by omega
      unfold proc at ht
      simp only [row_eq, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at ht
      exact ht
    · intro l hl t ht
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hl
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht
      have ht := (task j k).1
      rw [row_eq, List.getD_eq_getElem _ _ k.isLt] at ht
      exact ht
    · exact fun a e => ⟨(ha a e).1, (ha a e).2.1⟩
    · exact fun a e b f he => Prod.ext he (((ha a e).2.2.2.2 b f).1 he)
    · exact fun a e b f he => Prod.ext (((ha a e).2.2.2.2 b f).2 he) he
  have last (j : Job i) (k : Pos i j) (e : k.val + 1 = (i.1.2.1.get j).length) :
      finish w j = start w j k + 1 :=
    (task j k).2.2.2.1 (by rw [row_eq, e])
  refine ⟨hw, fun t => start w t.1 t.2, ?_, ?_, ?_, ?_, fun j => finish w j, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨u, v⟩ hp ht
    have hu := (task j k).2.2.2.2.2
    have he := (hu.out u u.isLt).out v (by rw [row_eq]; exact v.isLt)
      (by rw [proc_eq, proc_eq]; exact hp) ht
    have hju : j = u := Fin.ext he.1
    subst u
    exact congrArg (Sigma.mk j) (Fin.ext he.2)
  · intro t u _ hlt
    rw [unit_eq hw]
    exact hlt
  · intro j k r e
    rw [unit_eq hw]
    change start w j k + 1 ≤ start w j r
    rw [e]
    exact ((task j k).2.2.2.2.1 (by rw [row_eq, ← e]; exact r.isLt)).2
  · intro j u e k r hk hr'
    rw [unit_eq hw]
    change start w j k + 1 ≤ start w u r
    rw [← last j k hk, hr']
    exact le_of_not_gt (arc j u e).2.2.2.1
  · intro j k e
    rw [unit_eq hw]
    exact last j k e
  · rw [sum_finish i w (hc _ (hr.mem _ le_rfl) rfl)]
    exact le_of_not_gt hs

private def cert (i : Inst) (n : ℕ) (σ : Task i.1 → ℕ) (C : Job i → ℕ) : Cert :=
  (List.range (n + 1), List.ofFn fun j : Job i => List.ofFn fun k : Pos i j => σ ⟨j, k⟩,
    List.ofFn C)

private theorem ofFn_get {Y : Type} {n : ℕ} (f : Fin n → Y) (j : Fin n) (a : Y) :
    (List.ofFn f).getD j a = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem complete {i : Inst} {n : ℕ} (hn : i.1.2.1.length ≤ n)
    (hn' : ∀ j : Job i, (i.1.2.1.get j).length ≤ n)
    (hw : WellFormed i) (hf : TwoProcessorUnitJobShopChainsCompletionTimeFeasible i) :
    ∃ (σ : Task i.1 → ℕ) (C : Job i → ℕ), check i (cert i n σ C) ∧
      (∀ t, σ t ≤ i.1.2.2) ∧ ∀ j, C j ≤ i.1.2.2 := by
  obtain ⟨σ, hinj, -, hnext, harc, C, hend, hsum⟩ := hf
  let w := cert i n σ C
  have st (j : Job i) (k : Pos i j) : start w j k = σ ⟨j, k⟩ := by
    simp only [start, w, cert, ofFn_get]
  have ft (j : Job i) : finish w j = C j := ofFn_get C j 0
  have pos (j : Job i) : 0 < (i.1.2.1.get j).length :=
    List.length_pos_of_ne_nil (hw.1.2.1 _ (List.get_mem _ j))
  let last := fun j : Job i => (⟨(i.1.2.1.get j).length - 1, by have := pos j; omega⟩ : Pos i j)
  have lastEq (j : Job i) : (last j).val + 1 = (i.1.2.1.get j).length := by
    have := pos j
    simp only [last]
    omega
  have before (j : Job i) (k : Pos i j) : σ ⟨j, k⟩ < C j := by
    have mono (d : ℕ) : ∀ r : Pos i j, r.val + d + 1 = (i.1.2.1.get j).length →
        σ ⟨j, r⟩ ≤ σ ⟨j, last j⟩ := by
      induction d with
      | zero =>
        intro r hr
        have e : r = last j := Fin.ext (by have := lastEq j; omega)
        rw [e]
      | succ d ih =>
        intro r hr
        have h1 := hnext j r ⟨r.val + 1, by omega⟩ rfl
        have h2 := ih ⟨r.val + 1, by omega⟩ (by dsimp only; omega)
        omega
    rw [hend j (last j) (lastEq j), unit_eq hw]
    exact Nat.lt_succ_of_le (mono ((last j).val - k.val) k (by have := lastEq j; omega))
  have cb (j : Job i) : C j ≤ i.1.2.2 :=
    le_trans (Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hsum
  refine ⟨σ, C, ?_, fun t => (before t.1 t.2).le.trans (cb t.1), cb⟩
  change check i w
  refine ⟨hw.2.1, hw.1.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · change ¬ i.1.2.2 < (List.ofFn C).sum
    rw [List.sum_ofFn]
    exact not_lt_of_ge hsum
  · intro j _ hj
    change (List.ofFn C).length = j
    rw [List.length_ofFn, hj]
  · intro a e
    obtain ⟨hu, hv⟩ := hw.2.2.2.1 a e
    let u : Job i := ⟨a.1, hu⟩
    let v : Job i := ⟨a.2, hv⟩
    let k : Pos i v := ⟨0, pos v⟩
    have hle : C u ≤ σ ⟨v, k⟩ := by
      rw [hend u (last u) (lastEq u)]
      exact harc u v e (last u) k (lastEq u) rfl
    refine ⟨hu, hv, ?_, ?_, fun b hb => ?_⟩
    · change finish w u < finish w v
      rw [ft, ft]
      exact lt_of_le_of_lt hle (before v k)
    · change ¬ start w v k < finish w u
      rw [st, ft]
      exact not_lt_of_ge hle
    · exact ⟨fun h => congrArg Prod.snd (hw.2.2.2.2.1 a e b hb h),
        fun h => congrArg Prod.fst (hw.2.2.2.2.2.1 a e b hb h)⟩
  · refine loop.build hn fun x hx => ?_
    let j : Job i := ⟨x, hx⟩
    have rj : row i x = i.1.2.1.get j := row_eq i j
    refine ⟨by rw [rj]; exact pos j, loop.build (by rw [rj]; exact hn' j) fun y hy => ?_⟩
    rw [rj] at hy
    let k : Pos i j := ⟨y, hy⟩
    have hp := hw.1.2.2.1 _ (List.get_mem _ j) _ (List.get_mem _ k)
    have ep : proc i x y = taskProcessor i.1 ⟨j, k⟩ := proc_eq i j k
    have es : start w x y = σ ⟨j, k⟩ := st j k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rj, List.getD_eq_getElem _ _ hy]
      exact unit_eq hw ⟨j, k⟩
    · rw [ep]
      exact hp.1
    · rw [ep, ← hw.2.1]
      exact not_lt_of_ge hp.2
    · intro he
      rw [rj] at he
      change finish w j = start w x y + 1
      rw [ft, es, hend j k he.symm, unit_eq hw]
    · intro he
      rw [rj] at he
      let r : Pos i j := ⟨y + 1, he⟩
      change (¬ proc i x y = proc i j r) ∧ start w x y < start w j r
      rw [ep, proc_eq, es, st]
      have h := hnext j k r rfl
      rw [unit_eq hw] at h
      exact ⟨List.isChain_iff_getElem.mp (hw.1.2.2.2.1 _ (List.get_mem _ j)) y he, h⟩
    · refine loop.build hn fun a ha => ?_
      let u : Job i := ⟨a, ha⟩
      have ru : row i a = i.1.2.1.get u := row_eq i u
      refine loop.build (by rw [ru]; exact hn' u) fun b hb => ?_
      rw [ru] at hb
      let v : Pos i u := ⟨b, hb⟩
      change proc i x y = proc i u v → start w x y = start w u v → _
      rw [ep, proc_eq, es, st]
      intro he ht
      have eq := hinj ⟨j, k⟩ ⟨u, v⟩ he ht
      exact ⟨congrArg (fun t : Task i.1 => t.1.val) eq,
        congrArg (fun t : Task i.1 => t.2.val) eq⟩

-- Only the type of a task differs between the two chain job-shop inputs.
theorem inputBounds [enc : BitstringEncoding A] {x : List Bool}
    {i : (ℕ × List (List A) × ℕ) × List (ℕ × ℕ)} (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ (∀ job ∈ i.1.2.1, job.length ≤ x.length) ∧
      i.1.2.2.size ≤ x.length + 1 := by
  obtain ⟨a, b, rfl, ha, -⟩ := decoded_pair_parts hx
  obtain ⟨m, c, rfl, -, hc⟩ := decoded_pair_parts ha
  obtain ⟨js, k, rfl, hj, hk⟩ := decoded_pair_parts hc
  have he : decodeNat k = i.1.2.2 := Option.some.inj hk
  have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, he] at hs
  have hn := decoded_list_length_le hj
  simp only [List.length_append, length_delimit]
  refine ⟨hn.trans (by omega), ?_, hs.trans (by omega)⟩
  intro job h
  have hs' := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hj
  have hu := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) h)
  exact hu.trans (hs'.trans (by omega))

-- Both certificates store the same indices, start times and completion times. The two
-- orders of the last two fields frame different payloads, so bound both encodings.
theorem short {jobs : List (List A)} {N K : ℕ} (hn : jobs.length ≤ N)
    (hl : ∀ job ∈ jobs, job.length ≤ N) (hk : K.size ≤ N + 1)
    (σ : ((j : Fin jobs.length) × Fin (jobs.get j).length) → ℕ) (C : Fin jobs.length → ℕ)
    (hs : ∀ t, σ t ≤ K) (hc : ∀ j, C j ≤ K) :
    let T := List.ofFn fun j : Fin jobs.length => List.ofFn fun k : Fin (jobs.get j).length =>
      σ ⟨j, k⟩
    (bitEncode (List.range (N + 1), T, List.ofFn C)).length ≤ 20 * (N + 1) ^ 3 ∧
    (bitEncode (List.range (N + 1), List.ofFn C, T)).length ≤ 20 * (N + 1) ^ 3 := by
  intro T
  have hr := bounded_nat_list_encode_length_le (List.range (N + 1)) (N + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  have rowBound {n : ℕ} (f : Fin n → ℕ) (h : n ≤ N) (hf : ∀ j, f j ≤ K) :
      (bitEncode (List.ofFn f)).length ≤ N * (2 * (N + 1) + 1) := by
    refine (list_nat_encode_length_le _ (N + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · exact List.forall_mem_ofFn_iff.mpr fun j => (Nat.size_le_size (hf j)).trans hk
    · simpa using h
  have hC := rowBound C hn hc
  have hT : (bitEncode T).length ≤ N * (2 * (N * (2 * (N + 1) + 1)) + 1) := by
    refine (length_bitEncode_list_le (m := N * (2 * (N + 1) + 1)) ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · refine List.forall_mem_ofFn_iff.mpr fun j => ?_
      exact rowBound _ (hl _ (List.get_mem _ j)) fun k => hs ⟨j, k⟩
    · simpa [T] using hn
  simp only [length_bitEncode_prod]
  constructor <;> nlinarith [Nat.zero_le (N ^ 3)]

end Helpers

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- **TWO-PROCESSOR UNIT-TIME JOB-SHOP TOTAL COMPLETION TIME WITH CHAINS belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitJobShopChainsCompletionTime_mem_NP :
    twoProcessorUnitJobShopChainsCompletionTimeDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine DecodedInputTests.mem_NP_of_checks (check := check)
    (good := fun i => WellFormed i ∧ TwoProcessorUnitJobShopChainsCompletionTimeFeasible i)
    ?input ?witness (Polynomial.C 20 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    checkTest (fun _ _ => sound) ?_
  case input | witness =>
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  · cases hx : bitDecode (α := Inst) x <;>
      simp [twoProcessorUnitJobShopChainsCompletionTimeDec, hx]
  · rintro x i hx ⟨hw, hf⟩
    obtain ⟨hn, hl, hk⟩ := inputBounds hx
    obtain ⟨σ, C, hv, hs, hc⟩ := complete hn (fun j => hl _ (List.get_mem _ j)) hw hf
    exact ⟨_, hv, by simpa using! (short hn hl hk σ C hs hc).1⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsCompletionTime
