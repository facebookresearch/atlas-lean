/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Membership in NP for the three-job multiprocessor-task job shop with total completion time

The verifier checks that the instance has three machines and three nonempty jobs, with nonempty
machine sets in `1..3`. A certificate gives one completion bound per job and a list of rows
`(j, k, s)` giving start times for tasks. The bounds must sum to at most `K`. The verifier looks
for a row for each task, checks each row against its job's bound and checks every pair of rows
for precedence and machine conflicts. Only distinct tasks of positive length sharing a machine
must pass the nonoverlap test. The loops range over lists or their indices, never up to `K`.

For a feasible well-formed instance, the schedule gives an accepted certificate with one row per
task. Its encoded length is at most `32 * (n + 1) ^ 2` for canonical instance length `n`.
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` handles decoding both inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletion

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible MPMWellFormed)
open MultiprocessorTaskJobShopThreeJobs (WellFormed IsMPTJobShopSchedule)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Row := ℕ × ℕ × ℕ
private abbrev Cert := List ℕ × List Row

private def wfCheck (i : MPMJobShopInstance) : Bool :=
  decide (i.1 = 3) && decide (i.2.1.length = 3) && i.2.1.all fun job =>
    decide (0 < job.length) && job.all fun o =>
      decide (0 < o.2.length) && o.2.all fun m => decide (1 ≤ m ∧ m ≤ i.1)

private def covers (i : MPMJobShopInstance) (rows : List Row) : Bool :=
  (List.range i.2.1.length).all fun j =>
    (List.range (i.2.1.getD j []).length).all fun k =>
      rows.any fun r => decide (r.1 = j ∧ r.2.1 = k)

private def taskAt (i : MPMJobShopInstance) (r : Row) : ℕ × List ℕ :=
  (i.2.1.getD r.1 []).getD r.2.1 (0, [])

private def pairOK (i : MPMJobShopInstance) (r s : Row) : Bool :=
  let a := taskAt i r
  let b := taskAt i s
  let consecutive := decide (r.1 = s.1 ∧ r.2.1 + 1 = s.2.1)
  let conflict := !decide ((r.1, r.2.1) = (s.1, s.2.1)) &&
    (a.2.any fun m => decide (m ∈ b.2)) && decide (0 < a.1 ∧ 0 < b.1)
  let before := decide (r.2.2 + a.1 ≤ s.2.2)
  (!consecutive || before) && (!conflict || (before || decide (s.2.2 + b.1 ≤ r.2.2)))

private def check (p : MPMJobShopInstance × Cert) : Bool :=
  let i := p.1
  let bounds := p.2.1
  let rows := p.2.2
  wfCheck i && decide (bounds.length = i.2.1.length) && decide (bounds.sum ≤ i.2.2) &&
    covers i rows && rows.all fun r =>
      decide (r.2.2 + (taskAt i r).1 ≤ bounds.getD r.1 0) && rows.all (pairOK i r)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check wfCheck covers pairOK taskAt
  fun_prop

variable {i : MPMJobShopInstance}

private theorem wf_iff : wfCheck i = true ↔ WellFormed i := by
  simp only [wfCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_pos_iff,
    WellFormed, MPMWellFormed, forall_and]
  tauto

private theorem covers_iff {rows : List Row} : covers i rows = true ↔
    ∀ t : Operation i, ∃ s, (t.1.val, t.2.val, s) ∈ rows := by
  simp only [covers, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h t
    have hj := h t.1.val t.1.isLt
    rw [List.getD_eq_get _ _ t.1] at hj
    obtain ⟨r, hr, hj', hk⟩ := hj t.2.val t.2.isLt
    exact ⟨r.2.2, by rw [← hj', ← hk]; exact hr⟩
  · intro h j hj k hk
    rw [List.getD_eq_get _ _ ⟨j, hj⟩] at hk
    obtain ⟨s, hs⟩ := h ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    exact ⟨(j, k, s), hs, rfl, rfl⟩

private theorem check_iff {w : Cert} : check (i, w) = true ↔
    WellFormed i ∧ w.1.length = i.2.1.length ∧ w.1.sum ≤ i.2.2 ∧
    (∀ t : Operation i, ∃ s, (t.1.val, t.2.val, s) ∈ w.2) ∧
    ∀ r ∈ w.2, r.2.2 + (taskAt i r).1 ≤ w.1.getD r.1 0 ∧ ∀ s ∈ w.2, pairOK i r s = true := by
  simp only [check, Bool.and_eq_true, wf_iff, decide_eq_true_eq, covers_iff, List.all_eq_true,
    and_assoc]

-- The row of task `t`: its job, its position and its start time `σ t`.
private def rowOf (σ : Operation i → ℕ) (t : Operation i) : Row := (t.1.val, t.2.val, σ t)

private theorem taskAt_rowOf (σ : Operation i → ℕ) (t : Operation i) :
    taskAt i (rowOf σ t) = (opLength i t, eligible i t) := by
  rw [taskAt, rowOf, List.getD_eq_get _ _ t.1, List.getD_eq_get _ _ t.2]
  rfl

private theorem pairOK_iff (σ : Operation i → ℕ) (t u : Operation i) :
    pairOK i (rowOf σ t) (rowOf σ u) = true ↔
      ((t.1 = u.1 ∧ t.2.val + 1 = u.2.val) → σ t + opLength i t ≤ σ u) ∧
      ((t ≠ u ∧ (∃ M ∈ eligible i t, M ∈ eligible i u) ∧ 0 < opLength i t ∧ 0 < opLength i u) →
        σ t + opLength i t ≤ σ u ∨ σ u + opLength i u ≤ σ t) := by
  have htu : (t.1.val, t.2.val) = (u.1.val, u.2.val) ↔ t = u := by
    rw [Prod.mk.injEq]
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := u
    constructor
    · rintro ⟨h, h'⟩
      obtain rfl : j = j' := Fin.ext h
      rw [show k = k' from Fin.ext h']
    · rintro h
      cases h
      exact ⟨rfl, rfl⟩
  simp only [pairOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    decide_eq_true_eq, List.any_eq_true, and_assoc, ← imp_iff_not_or]
  rw [taskAt_rowOf, taskAt_rowOf]
  simp only [rowOf, htu, Fin.val_inj, decide_eq_true_eq, Ne]

private theorem sound (i : MPMJobShopInstance) (w : Cert) (hc : check (i, w) = true) :
    WellFormed i ∧ MultiprocessorTaskJobShopThreeJobsTotalCompletionFeasible i := by
  obtain ⟨hf, hlen, hsum, hcover, hrows⟩ := check_iff.mp hc
  -- Choose one row per task. All pairs of chosen rows have already been checked.
  choose σ hσ using hcover
  have good (t : Operation i) := hrows (rowOf σ t) (hσ t)
  have both (t u : Operation i) := (pairOK_iff σ t u).mp ((good t).2 _ (hσ u))
  refine ⟨hf, σ, fun j => w.1.getD j.val 0,
    ⟨fun t u h₁ h₂ h₃ h₄ => (both t u).2 ⟨h₁, h₂, h₃, h₄⟩,
      fun j k k' hk => (both ⟨j, k⟩ ⟨j, k'⟩).1 ⟨rfl, hk.symm⟩⟩, ?_, ?_⟩
  · intro j k _
    have h := (good ⟨j, k⟩).1
    rw [taskAt_rowOf] at h
    exact h
  · have hb : List.ofFn (fun j : Fin i.2.1.length => w.1.getD j.val 0) = w.1 := by
      apply List.ext_getElem (by simp [hlen])
      intro j _ hj
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hj]
    rw [← List.sum_ofFn, hb]
    exact hsum

-- The certificate built from the schedule: the completion bounds and one row per task.
private noncomputable def witness (σ : Operation i → ℕ) (C : Fin i.2.1.length → ℕ) : Cert :=
  (List.ofFn C, (Finset.univ.toList : List (Operation i)).map (rowOf σ))

private theorem completion_le {σ : Operation i → ℕ} (hs : IsMPTJobShopSchedule i σ)
    {C : Fin i.2.1.length → ℕ}
    (hl : ∀ j (k : Fin (i.2.1.get j).length), k.1 + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + opLength i ⟨j, k⟩ ≤ C j) (t : Operation i) : σ t + opLength i t ≤ C t.1 := by
  obtain ⟨j, k, hk⟩ := t
  induction h : (i.2.1.get j).length - (k + 1) generalizing k with
  | zero => exact hl j ⟨k, hk⟩ (by dsimp only; omega)
  | succ d ih =>
    have hk' : k + 1 < (i.2.1.get j).length := by omega
    exact (hs.2 j ⟨k, hk⟩ ⟨k + 1, hk'⟩ rfl).trans
      ((Nat.le_add_right _ _).trans (ih (k + 1) hk' (by omega)))

private theorem complete (hf : WellFormed i) {σ : Operation i → ℕ}
    (hs : IsMPTJobShopSchedule i σ) {C : Fin i.2.1.length → ℕ}
    (hfinish : ∀ t, σ t + opLength i t ≤ C t.1) (hC : ∑ j, C j ≤ i.2.2) :
    check (i, witness σ C) = true := by
  apply check_iff.mpr
  simp only [witness, List.length_ofFn, List.sum_ofFn]
  refine ⟨hf, trivial, hC, fun t => ⟨σ t, List.mem_map_of_mem (f := rowOf σ) (by simp)⟩, ?_⟩
  intro r hr
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hr
  refine ⟨?_, fun s hs' => ?_⟩
  · rw [taskAt_rowOf]
    change σ t + opLength i t ≤ (List.ofFn C).getD t.1.val 0
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    exact hfinish t
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hs'
    apply (pairOK_iff σ t u).2
    refine ⟨?_, fun h => hs.1 t u h.1 h.2.1 h.2.2.1 h.2.2.2⟩
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := u
    rintro ⟨rfl, h⟩
    exact hs.2 j k k' h.symm

private theorem witness_length (hjobs : i.2.1.length = 3)
    {σ : Operation i → ℕ} {C : Fin i.2.1.length → ℕ}
    (hfinish : ∀ t, σ t + opLength i t ≤ C t.1) (hC : ∑ j, C j ≤ i.2.2) :
    (bitEncode (witness σ C)).length ≤ 32 * ((bitEncode i).length + 1) ^ 2 := by
  set n := (bitEncode i).length with hn
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hn
  have hKs : i.2.2.size ≤ n := by omega
  have hCj (j : Fin i.2.1.length) : C j ≤ i.2.2 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hC
  have hlen (j : Fin i.2.1.length) : (i.2.1.get j).length ≤ n := by
    have := length_bitEncode_le_of_mem (i.2.1.get_mem j)
    exact (length_le_length_bitEncode _).trans (by omega)
  have hops : (Finset.univ.toList : List (Operation i)).length ≤ 3 * n := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc ∑ j : Fin i.2.1.length, (i.2.1.get j).length ≤ ∑ _j : Fin i.2.1.length, n :=
          Finset.sum_le_sum fun j _ => hlen j
      _ = 3 * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hjobs]
  -- Each constructed row encodes a job below 3, a position below `n` and a start time at most `K`.
  have hrows := length_bitEncode_list_le (m := 3 * n + 8)
      (l := (Finset.univ.toList : List (Operation i)).map (rowOf σ)) fun a ha => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp ha
    have h₀ : t.1.val < 3 := hjobs ▸ t.1.isLt
    have h₁ := (size_le_self t.1.val).trans h₀.le
    have h₂ := (size_le_self t.2.val).trans (t.2.isLt.le.trans (hlen t.1))
    have h₃ := (Nat.size_le_size ((Nat.le_add_right _ _).trans
      ((hfinish t).trans (hCj t.1)))).trans hKs
    simp only [rowOf, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hbounds := length_bitEncode_list_le (m := n) (l := List.ofFn C) fun a ha => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (hCj j)).trans hKs
  rw [List.length_map] at hrows
  rw [show (List.ofFn C).length = 3 by rw [List.length_ofFn, hjobs]] at hbounds
  simp only [witness, length_bitEncode_prod]
  nlinarith [Nat.mul_le_mul_right (2 * (3 * n + 8) + 1) hops]

/-- **MULTIPROCESSOR-TASK JOB SHOP JMPT3|n=3|ΣC_i belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiprocessorTaskJobShopThreeJobsTotalCompletion_mem_NP :
    multiprocessorTaskJobShopThreeJobsTotalCompletionDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list
      (polyCanonical_list (polyCanonical_prod hc (polyCanonical_list hc)))) hc))
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list
      (polyDecodable_list (polyDecodable_prod hd (polyDecodable_list hd)))) hd))
    (polyCanonical_prod (polyCanonical_list hc) (polyCanonical_list
      (polyCanonical_prod hc (polyCanonical_prod hc hc))))
    (polyDecodable_prod (polyDecodable_list hd) (polyDecodable_list
      (polyDecodable_prod hd (polyDecodable_prod hd hd))))
    (P := fun i => WellFormed i ∧ MultiprocessorTaskJobShopThreeJobsTotalCompletionFeasible i)
    ?_ polyCheck sound (Polynomial.C 32 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := MPMJobShopInstance) x <;>
      simp [multiprocessorTaskJobShopThreeJobsTotalCompletionDec, hx]
  · rintro i ⟨hf, σ, C, hs, hl, hC⟩
    have hfinish := completion_le hs hl
    exact ⟨witness σ C, complete hf hs hfinish hC, by simpa using witness_length hf.2 hfinish hC⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletion
