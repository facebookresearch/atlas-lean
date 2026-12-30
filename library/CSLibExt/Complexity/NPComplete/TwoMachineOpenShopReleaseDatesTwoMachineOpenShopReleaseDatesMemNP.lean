/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDatesDefs

import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Tactic.FinCases

/-!
# Two-machine open-shop scheduling with release dates belongs to NP

* `twoMachineOpenShopReleaseDates_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates

open TwoMachineFlowShopReleaseDates (TwoMachineFlowShopReleaseDatesInstance WellFormed)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded ListChecks
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod size_le_self)
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)

-- The count and index list let the verifier enumerate pairs of distinct job positions.
-- Each schedule row gives the start and finish on machine 0, then on machine 1.
private abbrev Certificate := ℕ × List ℕ × List (List ℕ)

private def jobSpec (d : ℕ) (job : List ℕ) (r : ℕ) (row : List ℕ) : Prop :=
  job.length = 2 ∧
    row.getD 0 0 + job.getD 0 0 = row.getD 1 0 ∧
    row.getD 2 0 + job.getD 1 0 = row.getD 3 0 ∧
    row.getD 1 0 ≤ d ∧ row.getD 3 0 ≤ d ∧ r ≤ row.getD 0 0 ∧ r ≤ row.getD 2 0 ∧
    (row.getD 1 0 ≤ row.getD 2 0 ∨ row.getD 3 0 ≤ row.getD 0 0)

private def pairSpec (a b : List ℕ) : Prop :=
  (a.getD 1 0 ≤ b.getD 0 0 ∨ b.getD 1 0 ≤ a.getD 0 0) ∧
    (a.getD 3 0 ≤ b.getD 2 0 ∨ b.getD 3 0 ≤ a.getD 2 0)

private def ScheduleChecks (J : List (List ℕ)) (d : ℕ) (R : List ℕ) (S : List (List ℕ)) : Prop :=
  (∀ j < J.length, jobSpec d (J.getD j []) (R.getD j 0) (S.getD j [])) ∧
    ∀ j < J.length, ∀ k < J.length, j ≠ k → pairSpec (S.getD j []) (S.getD k [])

private def check (i : TwoMachineFlowShopReleaseDatesInstance) (c : Certificate) : Prop :=
  i.1.1 = 2 ∧ i.1.2.1.length = c.1 ∧ i.2.length = c.1 ∧ c.2.2.length = c.1 ∧
    c.2.1 = List.range c.1 ∧
    (∀ j ∈ c.2.1, jobSpec i.1.2.2 (i.1.2.1.getD j []) (i.2.getD j 0) (c.2.2.getD j [])) ∧
    ∀ j ∈ c.2.1, ∀ k ∈ c.2.1, j ≠ k → pairSpec (c.2.2.getD j []) (c.2.2.getD k [])

private theorem checkPoly :
    Test (fun z : TwoMachineFlowShopReleaseDatesInstance × Certificate => check z.1 z.2) := by
  have h : Readable (fun z : TwoMachineFlowShopReleaseDatesInstance × Certificate => z) :=
    Readable.input
  have hn := h.snd.fst
  have hjs := h.snd.snd.fst
  -- The shared count-up test requires a nonempty list. Zero jobs require an empty one.
  have pos : Test (fun z : TwoMachineFlowShopReleaseDatesInstance × Certificate =>
      0 < z.2.1 ∧ z.2.2.1 = List.range z.2.1) := by
    obtain ⟨_, hN, eN⟩ := hn
    obtain ⟨_, hJ, eJ⟩ := hjs
    exact ⟨_, polyIsRangeRaw hJ hN, fun s z hz => by
      rw [isRangeRaw_eq (eJ s z hz) (eN s z hz), isRange_eq_true_iff]⟩
  have indices : Test (fun z : TwoMachineFlowShopReleaseDatesInstance × Certificate =>
      z.2.2.1 = List.range z.2.1) := by
    have zero := (Test.eq hn (.const 0)).and (Test.eq hjs.len (.const 0))
    convert zero.or pos using 1
    funext ⟨i, n, js, rows⟩
    cases n <;> simp
  unfold check jobSpec pairSpec Ne
  repeat' first
    | exact indices
    | apply Test.and | apply Test.or | apply Test.all | apply Test.not | apply Test.imp
    | apply Test.eq | apply Test.le
    | exact Readable.input | apply Readable.fst | apply Readable.snd | apply Readable.get
    | apply Readable.len | apply Readable.add | exact Readable.const _

private theorem schedule_sound {J S : List (List ℕ)} {d : ℕ} {R : List ℕ}
    (hR : R.length = J.length) (h : ScheduleChecks J d R S) :
    WellFormed ((2, J, d), R) ∧ TwoMachineOpenShopReleaseDatesFeasible ((2, J, d), R) := by
  refine ⟨⟨rfl, ?_, hR⟩, ?_⟩
  · intro row hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    have hrow := (h.1 j hj).1
    change (J.getD j []).length = 2 at hrow
    rwa [List.getD_eq_getElem _ _ hj] at hrow
  let σ : Fin 2 → Fin J.length → ℕ := fun p j => (S.getD j []).getD (2 * p.val) 0
  have hfinish (p : Fin 2) (j : Fin J.length) :
      σ p j + FlowShopScheduling.len (2, J, d) p j = (S.getD j []).getD (2 * p.val + 1) 0 := by
    fin_cases p
    · exact (h.1 j j.isLt).2.1
    · exact (h.1 j j.isLt).2.2.1
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro p j
    change σ p j + FlowShopScheduling.len (2, J, d) p j ≤ d
    rw [hfinish]
    fin_cases p
    · exact (h.1 j j.isLt).2.2.2.1
    · exact (h.1 j j.isLt).2.2.2.2.1
  · intro p j k hjk
    change σ p j + FlowShopScheduling.len (2, J, d) p j ≤ σ p k ∨
      σ p k + FlowShopScheduling.len (2, J, d) p k ≤ σ p j
    rw [hfinish, hfinish]
    have hp := h.2 j j.isLt k k.isLt (fun e => hjk (Fin.ext e))
    fin_cases p
    · exact hp.1
    · exact hp.2
  · intro j p q hpq
    change σ p j + FlowShopScheduling.len (2, J, d) p j ≤ σ q j ∨
      σ q j + FlowShopScheduling.len (2, J, d) q j ≤ σ p j
    rw [hfinish, hfinish]
    have hs := (h.1 j j.isLt).2.2.2.2.2.2.2
    fin_cases p <;> fin_cases q
    · exact (hpq rfl).elim
    · exact hs
    · exact hs.symm
    · exact (hpq rfl).elim
  · intro p j
    obtain ⟨_, _, _, _, _, hr₀, hr₁, _⟩ := h.1 j j.isLt
    fin_cases p
    · exact hr₀
    · exact hr₁

private def scheduleRows (J : List (List ℕ)) (d : ℕ) (σ : Fin 2 → Fin J.length → ℕ) :
    List (List ℕ) :=
  List.ofFn fun j =>
    [σ 0 j, σ 0 j + FlowShopScheduling.len (2, J, d) 0 j,
      σ 1 j, σ 1 j + FlowShopScheduling.len (2, J, d) 1 j]

private theorem scheduleRows_getD (J : List (List ℕ)) (d : ℕ)
    (σ : Fin 2 → Fin J.length → ℕ) (j : ℕ) (hj : j < J.length) :
    (scheduleRows J d σ).getD j [] =
      [σ 0 ⟨j, hj⟩, σ 0 ⟨j, hj⟩ + FlowShopScheduling.len (2, J, d) 0 ⟨j, hj⟩,
        σ 1 ⟨j, hj⟩, σ 1 ⟨j, hj⟩ + FlowShopScheduling.len (2, J, d) 1 ⟨j, hj⟩] := by
  rw [scheduleRows, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]

private theorem schedule_complete {J : List (List ℕ)} {d : ℕ} {R : List ℕ}
    (hw : WellFormed ((2, J, d), R)) {σ : Fin 2 → Fin J.length → ℕ}
    (hd : ∀ p j, σ p j + FlowShopScheduling.len (2, J, d) p j ≤ d)
    (hm : ∀ p j k, j ≠ k → σ p j + FlowShopScheduling.len (2, J, d) p j ≤ σ p k ∨
      σ p k + FlowShopScheduling.len (2, J, d) p k ≤ σ p j)
    (hs : ∀ j p q, p ≠ q → σ p j + FlowShopScheduling.len (2, J, d) p j ≤ σ q j ∨
      σ q j + FlowShopScheduling.len (2, J, d) q j ≤ σ p j)
    (hr : ∀ (p : Fin 2) (j : Fin J.length), R.getD j 0 ≤ σ p j) :
    ScheduleChecks J d R (scheduleRows J d σ) := by
  constructor
  · intro j hj
    have hlen : (J.getD j []).length = 2 := by
      rw [List.getD_eq_getElem _ _ hj]
      exact hw.2.1 _ (List.getElem_mem hj)
    rw [scheduleRows_getD _ _ _ j hj]
    exact ⟨hlen, rfl, rfl, hd 0 ⟨j, hj⟩, hd 1 ⟨j, hj⟩, hr 0 ⟨j, hj⟩, hr 1 ⟨j, hj⟩,
      hs ⟨j, hj⟩ 0 1 (by decide)⟩
  · intro j hj k hk hjk
    have hne : (⟨j, hj⟩ : Fin J.length) ≠ ⟨k, hk⟩ := fun h => hjk (congrArg Fin.val h)
    rw [scheduleRows_getD _ _ _ j hj, scheduleRows_getD _ _ _ k hk]
    exact ⟨hm 0 _ _ hne, hm 1 _ _ hne⟩

private theorem inputBounds {x : List Bool} {J : List (List ℕ)} {d : ℕ} {R : List ℕ}
    (hx : bitDecode (α := TwoMachineFlowShopReleaseDatesInstance) x = some ((2, J, d), R)) :
    J.length ≤ x.length ∧ d.size ≤ x.length + 1 := by
  obtain ⟨shop, rp, rfl, hs, _⟩ := decoded_pair_parts hx
  obtain ⟨m, tail, rfl, _, ht⟩ := decoded_pair_parts hs
  obtain ⟨jobs, bound, rfl, hj, hd⟩ := decoded_pair_parts ht
  have hcount := decoded_list_length_le hj
  have hsize := length_normalizeNat_le bound
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    Option.some.inj hd] at hsize
  simp only [length_delimit, List.length_append]
  omega

private theorem certificate_length_le {J : List (List ℕ)} {d : ℕ}
    (σ : Fin 2 → Fin J.length → ℕ)
    (hd : ∀ p j, σ p j + FlowShopScheduling.len (2, J, d) p j ≤ d)
    {L : ℕ} (hn : J.length ≤ L) (hD : d.size ≤ L + 1) :
    (bitEncode ((J.length, List.range J.length, scheduleRows J d σ) : Certificate)).length ≤
      40 * (L + 1) ^ 2 := by
  have hN := (size_le_self J.length).trans hn
  have hI := bounded_nat_list_encode_length_le (List.range J.length) L (by simpa using hn)
    (fun _ ha => (List.mem_range.mp ha).trans_le hn)
  have hS : (bitEncode (scheduleRows J d σ)).length ≤ listSize L (listSize 4 (L + 1)) := by
    refine list_bound (by simpa [scheduleRows] using hn) ?_
    simp only [scheduleRows, List.forall_mem_ofFn_iff]
    intro j
    refine list_bound (by simp) fun a ha => ?_
    rw [BinaryNatEncoding.length_bitEncode]
    have h₀ := hd 0 j
    have h₁ := hd 1 j
    refine (Nat.size_le_size ?_).trans hD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> omega
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  unfold listSize at hS
  nlinarith

/-- **OPEN SHOP O2|r_i|Cmax belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem twoMachineOpenShopReleaseDates_mem_NP :
    twoMachineOpenShopReleaseDatesDec ∈ Cslib.Complexity.NP
    := by
  refine DecodedInputTests.mem_NP_of_checks (check := check)
    (good := fun i => WellFormed i ∧ TwoMachineOpenShopReleaseDatesFeasible i)
    ?input ?cert (Polynomial.C 40 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun i c h => ?_) (fun x i hx h => ?_)
  case input | cert =>
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases hx : bitDecode (α := TwoMachineFlowShopReleaseDatesInstance) x <;>
      simp [twoMachineOpenShopReleaseDatesDec, hx]
  · obtain ⟨⟨m, J, d⟩, R⟩ := i
    obtain ⟨n, js, S⟩ := c
    simp only [check] at h
    obtain ⟨rfl, hJ, hR, -, rfl, hs⟩ := h
    apply schedule_sound (S := S) (hR.trans hJ.symm)
    simpa only [ScheduleChecks, List.mem_range, hJ] using hs
  · obtain ⟨⟨m, J, d⟩, R⟩ := i
    obtain ⟨hw, hf⟩ := h
    have hm : m = 2 := hw.1
    subst m
    obtain ⟨σ, hd, hm, hs, hr⟩ := hf
    obtain ⟨hcount, hsize⟩ := inputBounds hx
    refine ⟨(J.length, List.range J.length, scheduleRows J d σ),
      ⟨rfl, rfl, hw.2.2, by simp [scheduleRows], rfl, ?_⟩, ?_⟩
    · simpa only [ScheduleChecks, List.mem_range] using schedule_complete hw hd hm hs hr
    · simpa using certificate_length_le σ hd hcount hsize

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates
