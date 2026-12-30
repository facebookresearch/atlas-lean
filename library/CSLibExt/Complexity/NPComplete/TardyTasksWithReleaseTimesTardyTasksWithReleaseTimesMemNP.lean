/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TardyTasksWithReleaseTimesDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.GetD

/-!
# Sequencing to minimize tardy tasks with release times belongs to NP

`tardyTasksWithReleaseTimes_mem_NP` uses a certificate that lists at most K exceptions
and records start and finish times for the other tasks. Those times are bounded by
the deadlines. The exceptions can run after all the recorded intervals.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod size_le_self)
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)

private abbrev Bits := List Bool
private abbrev Inst := TardyTasksWithReleaseTimesInstance
private abbrev Job := ℕ × ℕ × ℕ
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ

-- The first list contains zero and is closed under successors below the task count.
-- Thus checking all its entries visits every task, even on an untrusted certificate.
private def Good (i : Inst) (c : Cert) : Prop :=
  let (ids, late, s, e) := c
  WellFormed i ∧ late.length ≤ i.2 ∧ 0 ∈ ids ∧
    (∀ j ∈ ids, j < i.1.length → ∃ k ∈ ids, j + 1 = k) ∧
    (∀ j ∈ ids, j < i.1.length → j ∉ late →
      let a := i.1.getD j (0, 0, 0)
      a.2.1 ≤ s.getD j 0 ∧ s.getD j 0 + a.1 = e.getD j 0 ∧ e.getD j 0 ≤ a.2.2 ∧
      ∀ k ∈ ids, k < i.1.length → k ∉ late → j ≠ k →
        e.getD j 0 ≤ s.getD k 0 ∨ e.getD k 0 ≤ s.getD j 0)

private theorem checkGood : Test fun z : Inst × Cert => Good z.1 z.2 := by
  have z := Readable.input (Γ := Inst × Cert)
  have jobs := z.fst.fst
  have bound := z.fst.snd
  have ids := z.snd.fst
  have late := z.snd.snd.fst
  have s := z.snd.snd.snd.fst
  have e := z.snd.snd.snd.snd
  have a : Readable (fun z : (Inst × Cert) × Job => z.2) := Readable.input.snd
  have wf : Test fun z : Inst × Cert => WellFormed z.1 := by
    unfold WellFormed
    refine Test.and (Test.all jobs ?_) ((Test.lt (.const 0) bound).and (Test.le bound jobs.len))
    exact (Test.lt (.const 0) a.fst).and (Test.lt (.const 0) a.snd.snd)
  have j : Readable (fun z : (Inst × Cert) × ℕ => z.2) := Readable.input.snd
  have k : Readable (fun z : ((Inst × Cert) × ℕ) × ℕ => z.2) := Readable.input.snd
  have valid := Test.lt j jobs.len.lift
  unfold Good
  refine wf.and ((Test.le late.len bound).and ((Test.mem (.const 0) ids).and ?_))
  refine Test.and (Test.all ids (valid.imp (Test.ex ids.lift ?_))) ?_
  · exact Test.eq (j.lift.add (.const 1)) k
  have job := jobs.lift.get j (0, 0, 0)
  have sj := s.lift.get j 0
  have ej := e.lift.get j 0
  refine Test.all ids (valid.imp ((Test.mem j late.lift).not.imp ?_))
  refine (Test.le job.snd.fst sj).and ((Test.eq (sj.add job.fst) ej).and
    ((Test.le ej job.snd.snd).and ?_))
  refine Test.all ids.lift ((Test.lt k jobs.len.lift.lift).imp
    ((Test.mem k late.lift.lift).not.imp ((Test.eq j.lift k).not.imp ?_)))
  exact (Test.le ej.lift (s.lift.lift.get k 0)).or (Test.le (e.lift.lift.get k 0) sj.lift)

private theorem job_get (i : Inst) (j : Task i) :
    i.1.getD j.val (0, 0, 0) = (taskLength i j, releaseTime i j, deadline i j) := by
  rw [List.getD_eq_getElem _ _ j.isLt]
  rfl

private theorem sound {i : Inst} {c : Cert} (h : Good i c) :
    WellFormed i ∧ TardyTasksWithReleaseTimesFeasible i := by
  obtain ⟨ids, late, s, e⟩ := c
  obtain ⟨hw, hl, hz, hc, hr⟩ := h
  have cover (n : ℕ) (hn : n ≤ i.1.length) : n ∈ ids := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      obtain ⟨k, hk, rfl⟩ := hc n (ih (by omega)) hn
      exact hk
  have row (j : Task i) (hj : j.val ∉ late) := hr j.val (cover _ j.isLt.le) j.isLt hj
  have pos (j : Task i) : 0 < taskLength i j := (hw.1 _ (List.get_mem i.1 j)).1
  -- Reserve a slot of width B for each exception, after all deadlines and releases.
  let B := Finset.univ.sup fun j : Task i => deadline i j + releaseTime i j + taskLength i j
  have big (j : Task i) : deadline i j + releaseTime i j + taskLength i j ≤ B :=
    Finset.le_sup (f := fun j => deadline i j + releaseTime i j + taskLength i j)
      (Finset.mem_univ j)
  let σ (j : Task i) := if j.val ∈ late then B + j.val * B else s.getD j.val 0
  have early (j : Task i) (hj : j.val ∉ late) :
      releaseTime i j ≤ σ j ∧ σ j + taskLength i j = e.getD j.val 0 ∧
      e.getD j.val 0 ≤ deadline i j := by
    have r := row j hj
    rw [job_get i j] at r
    rw [show σ j = s.getD j.val 0 from ite_eq_right hj]
    exact ⟨r.1, r.2.1, r.2.2.1⟩
  have before (j k : Task i) (hj : j.val ∉ late) (hk : k.val ∈ late) :
      σ j + taskLength i j ≤ σ k := by
    obtain ⟨-, he, hd⟩ := early j hj
    rw [he, show σ k = B + k.val * B from ite_eq_left hk]
    have := big j
    omega
  have slots (j k : Task i) (hj : j.val ∈ late) (hk : k.val ∈ late) (hlt : j.val < k.val) :
      σ j + taskLength i j ≤ σ k := by
    simp only [σ, ite_eq_left hj, ite_eq_left hk]
    have hm := Nat.mul_le_mul_right B (show j.val + 1 ≤ k.val from hlt)
    rw [Nat.add_mul, one_mul] at hm
    have := big j
    omega
  have sep (j k : Task i) (hne : j ≠ k) :
      σ j + taskLength i j ≤ σ k ∨ σ k + taskLength i k ≤ σ j := by
    have hval : j.val ≠ k.val := fun he => hne (Fin.ext he)
    by_cases hj : j.val ∈ late <;> by_cases hk : k.val ∈ late
    · rcases lt_or_gt_of_ne hval with hlt | hlt
      · exact .inl (slots j k hj hk hlt)
      · exact .inr (slots k j hk hj hlt)
    · exact .inr (before k j hk hj)
    · exact .inl (before j k hj hk)
    · rw [(early j hj).2.1, (early k hk).2.1]
      simp only [σ, ite_eq_right hj, ite_eq_right hk]
      exact (row j hj).2.2.2 _ (cover _ k.isLt.le) k.isLt hk hval
  refine ⟨hw, σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j k he
    by_contra hn
    have := sep j k hn
    have := pos j
    have := pos k
    omega
  · intro j k hlt
    have hn : k ≠ j := fun he => (ne_of_lt hlt) (congrArg σ he)
    rcases sep k j hn with hkj | hjk
    · exact hkj
    · omega
  · intro j
    by_cases hj : j.val ∈ late
    · rw [show σ j = B + j.val * B from ite_eq_left hj]
      have := big j
      omega
    exact (early j hj).1
  · refine le_trans ?_ ((List.toFinset_card_le ..).trans hl)
    apply Finset.card_le_card_of_injOn Fin.val
    · intro j hj
      apply List.mem_toFinset.mpr
      by_contra hn
      obtain ⟨-, he, hd⟩ := early j hn
      exact (Nat.not_lt_of_ge (he.le.trans hd)) (Finset.mem_filter.mp hj).2
    · exact fun _ _ _ _ he => Fin.ext he

private theorem deadline_size {x : Bits} {i : Inst} (hx : bitDecode x = some i) (j : Task i) :
    (deadline i j).size ≤ x.length + 1 := by
  obtain ⟨p, r, he, hp, -⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
  let width (a : Job) := a.2.2.size - 1
  have hb : (i.1.map width).sum ≤ p.length := by
    apply sum_le_of_decode width _ hp
    rintro b ⟨l, u, d⟩ h
    obtain ⟨_, _, rfl, -, h'⟩ := decoded_pair_parts h
    obtain ⟨_, q, rfl, -, hq⟩ := decoded_pair_parts h'
    have hd : d.size ≤ q.length + 1 := by
      simpa only [normalizeNat_eq_encode_decode, Option.some.inj hq,
        BinaryNatEncoding.length_encodeNat] using length_normalizeNat_le q
    simp only [width, List.length_append]
    omega
  have ht : (deadline i j).size - 1 ≤ p.length :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := width) (List.get_mem i.1 j))).trans hb
  rw [he, List.length_append, length_delimit]
  omega

private theorem table_get {n : ℕ} (u : Fin n → ℕ) (j : Fin n) :
    (List.ofFn u).getD j.val 0 = u j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : TardyTasksWithReleaseTimesFeasible i) :
    ∃ c, Good i c ∧ (bitEncode c).length ≤ 32 * (x.length + 1) ^ 2 := by
  obtain ⟨σ, hs, hr, ht⟩ := hf
  let bad := Finset.univ.filter fun j => deadline i j < σ j + taskLength i j
  let late := bad.toList.map Fin.val
  have mem (j : Task i) : j.val ∈ late ↔ deadline i j < σ j + taskLength i j := by
    simp [late, bad, Fin.val_inj]
  have hl : late.length ≤ i.2 := by simpa [late, bad] using ht
  let s (j : Task i) := min (σ j) (deadline i j)
  let e (j : Task i) := min (σ j + taskLength i j) (deadline i j)
  have ontime (j : Task i) (hj : j.val ∉ late) :
      s j = σ j ∧ e j = σ j + taskLength i j ∧ σ j + taskLength i j ≤ deadline i j := by
    have hd := Nat.le_of_not_gt (mt (mem j).mpr hj)
    exact ⟨min_eq_left (by omega), min_eq_left hd, hd⟩
  let ids := List.range (i.1.length + 1)
  refine ⟨(ids, late, List.ofFn s, List.ofFn e), ?_, ?_⟩
  · refine ⟨hw, hl, by simp [ids], ?_, ?_⟩
    · exact fun j _ hj => ⟨j + 1, List.mem_range.mpr (by omega), rfl⟩
    intro n _ hn hgood
    let j : Task i := ⟨n, hn⟩
    obtain ⟨sj, ej, dj⟩ := ontime j hgood
    have gj : i.1.getD n (0, 0, 0) = (taskLength i j, releaseTime i j, deadline i j) :=
      job_get i j
    have ts : (List.ofFn s).getD n 0 = σ j := (table_get s j).trans sj
    have te : (List.ofFn e).getD n 0 = σ j + taskLength i j := (table_get e j).trans ej
    simp only [gj, ts, te]
    refine ⟨hr j, by trivial, dj, ?_⟩
    intro m _ hm hother hne
    let k : Task i := ⟨m, hm⟩
    obtain ⟨sk, ek, -⟩ := ontime k hother
    rw [show (List.ofFn s).getD m 0 = σ k from (table_get s k).trans sk,
      show (List.ofFn e).getD m 0 = σ k + taskLength i k from (table_get e k).trans ek]
    have hdiff : σ j ≠ σ k := fun he => hne (congrArg Fin.val (hs.1 he))
    rcases lt_or_gt_of_ne hdiff with hlt | hlt
    · exact .inl (hs.2 k j hlt)
    · exact .inr (hs.2 j k hlt)
  · have hn := decoded_fst_list_length_le (as := i.1) (b := i.2) hx
    have bound (l : List ℕ) (h : l.length ≤ x.length + 1)
        (hb : ∀ a ∈ l, a.size ≤ x.length + 1) :
        (bitEncode l).length ≤ 3 * (x.length + 1) ^ 2 := by
      refine (list_nat_encode_length_le _ _ hb).trans ?_
      rw [pow_two, ← mul_assoc, mul_comm (3 * _)]
      exact Nat.mul_le_mul h (by omega)
    have hi := bound ids (by simpa [ids] using hn) (by
      intro a ha
      have := List.mem_range.mp ha
      exact (size_le_self a).trans (by omega))
    have hb := bound late (by have := hw.2.2; omega) (by
      intro a ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      exact (size_le_self j.val).trans (by omega))
    have tbl (u : Task i → ℕ) (hu : ∀ j, u j ≤ deadline i j) :=
      bound (List.ofFn u) (by rw [List.length_ofFn]; omega) (by
        intro a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact (Nat.size_le_size (hu j)).trans (deadline_size hx j))
    have h₁ := tbl s (fun _ => min_le_right ..)
    have h₂ := tbl e (fun _ => min_le_right ..)
    simp only [length_bitEncode_prod]
    have : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega

/-- **SEQUENCING TO MINIMIZE TARDY TASKS WITH RELEASE TIMES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem tardyTasksWithReleaseTimes_mem_NP :
    tardyTasksWithReleaseTimesDec ∈ Cslib.Complexity.NP
    := by
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have hi : PolyDecodable Inst :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n n))) n
  have hc : PolyDecodable Cert :=
    polyDecodable_prod l (polyDecodable_prod l (polyDecodable_prod l l))
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ TardyTasksWithReleaseTimesFeasible i)
    (check := Good) hi hc (Polynomial.C 32 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkGood (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hd : bitDecode (α := Inst) x <;> simp [tardyTasksWithReleaseTimesDec, hd]
  · obtain ⟨c, hc, hl⟩ := complete hx hg.1 hg.2
    exact ⟨c, hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes
