/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import Mathlib.Data.Fintype.BigOperators

/-!
# Three-job multipurpose job shop

`multiPurposeJobShopThreeJobs_mem_NP` uses a list of job, position, machine and start
tuples. Successor checks ensure coverage. Comparing every pair makes it safe to select
one representative per operation, even when several rows name the same operation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs

open BitstringEncoding Computability
open DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

section Helpers

private abbrev Word := List Bool
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Shop := MPMJobShopInstance
private abbrev DataSet := Shop × List Row

private def Present (w : List Row) (j k : ℕ) :=
  ∃ r ∈ w, r.1 = j ∧ r.2.1 = k

private def stepData (i : Shop) (r : Row) :=
  (i.2.1.getD r.1 []).getD r.2.1 (0, [])

private def ends (i : Shop) (r : Row) := r.2.2.2 + (stepData i r).1

private def Compatible (i : Shop) (r s : Row) : Prop :=
  (r.1 = s.1 → s.2.1 = r.2.1 + 1 → ends i r ≤ s.2.2.2) ∧
  (¬ (r.1 = s.1 ∧ r.2.1 = s.2.1) → r.2.2.1 = s.2.2.1 →
    0 < (stepData i r).1 → 0 < (stepData i s).1 →
    ends i r ≤ s.2.2.2 ∨ ends i s ≤ r.2.2.2)

private def Valid (i : Shop) (w : List Row) : Prop :=
  WellFormed i ∧ Present w 0 0 ∧ Present w 1 0 ∧ Present w 2 0 ∧
    ∀ r ∈ w, r.2.2.1 ∈ (stepData i r).2 ∧ ends i r ≤ i.2.2 ∧
      (r.2.1 + 1 < (i.2.1.getD r.1 []).length → Present w r.1 (r.2.1 + 1)) ∧
      ∀ s ∈ w, Compatible i r s

private theorem testValid : Checks (fun z : DataSet => Valid z.1 z.2) := by
  unfold Valid WellFormed MPMWellFormed Present Compatible ends stepData
  simp only [ne_eq, ← List.length_eq_zero_iff]
  repeat' first
    | apply Checks.and
    | apply Checks.all
    | apply Checks.any
    | apply Checks.not
    | apply Checks.imp
    | apply Checks.or
    | apply Checks.mem
    | apply Checks.lengthEq
    | apply Decoded.Reads.ltLen
    | apply Checks.lt
    | apply Decoded.Reads.le
    | apply Checks.eq
    | exact Reads.self
    | apply Reads.fst
    | apply Reads.snd
    | apply Decoded.Reads.getD
    | apply Decoded.Reads.add
    | exact Reads.const _

variable {i : MPMJobShopInstance} {w : List (ℕ × ℕ × ℕ × ℕ)}

private def entry (t : Operation i) (m s : ℕ) : Row := (t.1.val, t.2.val, m, s)

private theorem job_eq (j : Fin i.2.1.length) :
    i.2.1.getD j.val [] = i.2.1.get j := List.getD_eq_getElem _ _ j.isLt

private theorem entry_data (t : Operation i) (m s : ℕ) :
    stepData i (entry t m s) = (opLength i t, eligible i t) := by
  unfold stepData entry
  dsimp only
  rw [job_eq, List.getD_eq_getElem _ _ t.2.isLt]
  rfl

private theorem sameIndex (t u : Operation i) :
    (t.1.val = u.1.val ∧ t.2.val = u.2.val) ↔ t = u := by
  obtain ⟨j, k⟩ := t
  obtain ⟨l, b⟩ := u
  constructor
  · rintro ⟨h, e⟩
    obtain rfl : j = l := Fin.ext h
    obtain rfl : k = b := Fin.ext e
    rfl
  · rintro h
    cases h
    exact ⟨rfl, rfl⟩

private theorem covers (h : Valid i w) (t : Operation i) :
    ∃ m s, entry t m s ∈ w := by
  obtain ⟨hf, h₀, h₁, h₂, rows⟩ := h
  obtain ⟨j, k⟩ := t
  have all (n : ℕ) (hn : n < (i.2.1.get j).length) : Present w j n := by
    induction n with
    | zero =>
      have hj : j.val < 3 := j.isLt.trans_le hf.2.le
      rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with e | e | e
      · rw [e]; exact h₀
      · rw [e]; exact h₁
      · rw [e]; exact h₂
    | succ n ih =>
      obtain ⟨r, hr, hj, hk⟩ := ih (by omega)
      have next := (rows r hr).2.2.1
      rw [hj, hk, job_eq] at next
      exact next hn
  obtain ⟨⟨a, b, m, s⟩, hr, hj, hk⟩ := all k k.isLt
  change a = j.val at hj
  change b = k.val at hk
  subst a b
  exact ⟨m, s, hr⟩

private theorem realize (h : Valid i w) : MultiPurposeJobShopThreeJobsFeasible i := by
  choose a σ ha using covers h
  have localCheck (t : Operation i) :
      a t ∈ eligible i t ∧ σ t + opLength i t ≤ i.2.2 := by
    have e := h.2.2.2.2 _ (ha t)
    simp only [ends, entry_data] at e
    exact ⟨e.1, e.2.1⟩
  have pair (t u : Operation i) := (h.2.2.2.2 _ (ha t)).2.2.2 _ (ha u)
  refine ⟨a, σ, ⟨fun t => (localCheck t).1, ?_, ?_⟩, fun j k _ => (localCheck ⟨j, k⟩).2⟩
  · intro t u hne
    have e := (pair t u).2 (mt (sameIndex t u).mp hne)
    simp only [ends, entry_data] at e
    exact e
  · intro j k l hkl
    have e := (pair ⟨j, k⟩ ⟨j, l⟩).1 rfl hkl
    rw [ends, entry_data] at e
    exact e

private noncomputable def plan (a σ : Operation i → ℕ) :=
  (Finset.univ : Finset (Operation i)).toList.map fun t => entry t (a t) (σ t)

private theorem makePlan (hf : WellFormed i) {a σ : Operation i → ℕ}
    (hs : IsMPMJobShopSchedule i a σ) (hb : ∀ t, σ t + opLength i t ≤ i.2.2) :
    Valid i (plan a σ) := by
  have has (t : Operation i) : Present (plan a σ) t.1 t.2 :=
    ⟨entry t (a t) (σ t), List.mem_map.mpr ⟨t, by simp, rfl⟩, rfl, rfl⟩
  have init (j : ℕ) (hj : j < 3) : Present (plan a σ) j 0 := by
    let b : Fin i.2.1.length := ⟨j, hj.trans_le hf.2.ge⟩
    have ne := hf.1.2.1 _ (i.2.1.get_mem b)
    exact has ⟨b, ⟨0, List.length_pos_iff.mpr ne⟩⟩
  refine ⟨hf, init 0 (by decide), init 1 (by decide), init 2 (by decide), ?_⟩
  intro r hr
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [entry_data]
    exact hs.1 t
  · rw [ends, entry_data]
    exact hb t
  · change t.2.val + 1 < (i.2.1.getD t.1.val []).length → _
    rw [job_eq]
    exact fun h => has ⟨t.1, ⟨t.2.val + 1, h⟩⟩
  · intro s hw
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    simp only [Compatible, ends, entry_data]
    constructor
    · rcases t with ⟨j, k⟩
      rcases u with ⟨l, b⟩
      intro hj hk
      obtain rfl : j = l := Fin.ext hj
      exact hs.2.2 j k b hk
    · intro h
      exact hs.2.1 t u (mt (sameIndex t u).mpr h)

private theorem finishBound {a σ : Operation i → ℕ} (hs : IsMPMJobShopSchedule i a σ)
    (last : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + opLength i ⟨j, k⟩ ≤ i.2.2) (t : Operation i) :
    σ t + opLength i t ≤ i.2.2 := by
  obtain ⟨j, k⟩ := t
  generalize hd : (i.2.1.get j).length - k.val = d
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    by_cases h : k.val + 1 = (i.2.1.get j).length
    · exact last j k h
    let u : Fin (i.2.1.get j).length := ⟨k.val + 1, by omega⟩
    exact (hs.2.2 j k u rfl).trans ((Nat.le_add_right _ _).trans (ih u (by dsimp only [u]; omega)))

private theorem inputBounds {x : Word} (hx : bitDecode x = some i) :
    i.2.2.size ≤ x.length + 1 ∧ ∀ j : Fin i.2.1.length, (i.2.1.get j).length ≤ x.length := by
  obtain ⟨p, q, rfl, _, hq⟩ := decoded_pair_parts hx
  obtain ⟨y, z, rfl, hy, hz⟩ := decoded_pair_parts hq
  simp only [List.length_append, length_delimit]
  constructor
  · rw [← show decodeNat z = i.2.2 from Option.some.inj hz, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le z
    omega
  · intro j
    have total := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hy
    have one := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (i.2.1.get_mem j))
    exact (one.trans total).trans (by omega)

private theorem cost {x : Word} (hx : bitDecode x = some i) (hf : WellFormed i)
    {a σ : Operation i → ℕ} (hs : IsMPMJobShopSchedule i a σ)
    (hb : ∀ t, σ t + opLength i t ≤ i.2.2) :
    (bitEncode (plan a σ)).length ≤ 90 * (x.length + 1) ^ 2 := by
  obtain ⟨deadline, jobs⟩ := inputBounds hx
  have count : (plan a σ).length ≤ 3 * x.length := by
    simp only [plan, List.length_map, Finset.length_toList, Finset.card_univ, Operation,
      Fintype.card_sigma]
    simp only [Fintype.card_fin]
    simpa [hf.2] using Finset.sum_le_card_nsmul Finset.univ
      (fun j => (i.2.1.get j).length) x.length (fun j _ => jobs j)
  have rows (r : Row) (hr : r ∈ plan a σ) : (bitEncode r).length ≤ 7 * x.length + 12 := by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
    have j := (size_le_self t.1.val).trans (t.1.isLt.le.trans (decoded_middle_list_length_le hx))
    have k := (size_le_self t.2.val).trans (t.2.isLt.le.trans (jobs t.1))
    have m := (size_le_self (a t)).trans ((hf.1.2.2.2 _ (i.2.1.get_mem t.1)
      _ ((i.2.1.get t.1).get_mem t.2) _ (hs.1 t)).2.trans hf.1.1.le)
    have s := (Nat.size_le_size ((Nat.le_add_right _ _).trans (hb t))).trans deadline
    simp only [entry, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  refine (length_bitEncode_list_le rows).trans ?_
  calc
    _ ≤ (3 * (x.length + 1)) * (30 * (x.length + 1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by rw [Nat.mul_mul_mul_comm, sq]

end Helpers

/-- **MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|n=3|C_max` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiPurposeJobShopThreeJobs_mem_NP :
    multiPurposeJobShopThreeJobsDec ∈ Cslib.Complexity.NP
    := by
  classical
  have nat := polyDecodable_nat
  have shop : PolyDecodable Shop := polyDecodable_prod nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod nat (polyDecodable_list nat)))) nat)
  have cert : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod nat (polyDecodable_prod nat (polyDecodable_prod nat nat)))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MultiPurposeJobShopThreeJobsFeasible i)
    (check := Valid) shop cert (Polynomial.C 90 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) testValid (fun _ _ h => ⟨h.1, realize h⟩) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Shop) x <;> simp [multiPurposeJobShopThreeJobsDec, hx]
  · obtain ⟨hf, a, σ, hs, hl⟩ := hg
    have hb := finishBound hs hl
    exact ⟨plan a σ, makePlan hf hs hb, by simpa using cost hx hf hs hb⟩

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs
