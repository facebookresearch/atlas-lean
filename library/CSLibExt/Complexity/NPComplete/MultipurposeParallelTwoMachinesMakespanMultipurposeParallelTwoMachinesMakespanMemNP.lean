/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespanDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Membership of two-machine multipurpose-machine makespan scheduling in NP

* `multipurposeParallelTwoMachinesMakespan_mem_NP`

The certificate lists a machine and a start time for every job in order. The verifier checks on
decoded values that the instance is well formed, that every job runs on an eligible machine and
completes by the bound, and that two different jobs of positive length on one machine do not
overlap.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespan

open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance MPMWellFormed Operation IsMPMJobShopSchedule eligible opLength)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

-- A certificate: the machine and the start time of each job.
private abbrev Certificate := List (ℕ × ℕ)

-- The first operation of job `j`, as its processing time and its eligible machines, or `(0, [])` if
-- there is none.
private def job (i : MPMJobShopInstance) (j : ℕ) : ℕ × List ℕ := (i.2.1.getD j []).headD (0, [])

-- What the verifier checks: well-formedness, an eligible machine and a completion time of at most
-- the bound for every job, and no overlap of different jobs of positive length on one machine.
private def check (z : MPMJobShopInstance × Certificate) : Bool :=
  decide (z.1.1 = 2) && (z.1.2.1.all fun ops => !ops.isEmpty) &&
  (z.1.2.1.all fun ops => ops.all fun o => !o.2.isEmpty) &&
  (z.1.2.1.all fun ops => ops.all fun o => o.2.all fun M => decide (1 ≤ M) && decide (M ≤ z.1.1)) &&
  (z.1.2.1.all fun ops => decide (ops.length = 1)) &&
  ((List.range z.1.2.1.length).all fun j =>
    decide ((z.2.getD j (0, 0)).1 ∈ (job z.1 j).2) &&
      decide ((z.2.getD j (0, 0)).2 + (job z.1 j).1 ≤ z.1.2.2)) &&
  (List.range z.1.2.1.length).all fun j => (List.range z.1.2.1.length).all fun k =>
    decide (j = k) || !decide ((z.2.getD j (0, 0)).1 = (z.2.getD k (0, 0)).1) ||
      decide ((job z.1 j).1 = 0) || decide ((job z.1 k).1 = 0) ||
      decide ((z.2.getD j (0, 0)).2 + (job z.1 j).1 ≤ (z.2.getD k (0, 0)).2) ||
      decide ((z.2.getD k (0, 0)).2 + (job z.1 k).1 ≤ (z.2.getD j (0, 0)).2)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check job
  fun_prop

private theorem check_iff {i : MPMJobShopInstance} {c : Certificate} :
    check (i, c) = true ↔ WellFormed i ∧
      (∀ j < i.2.1.length, (c.getD j (0, 0)).1 ∈ (job i j).2 ∧
        (c.getD j (0, 0)).2 + (job i j).1 ≤ i.2.2) ∧
      ∀ j < i.2.1.length, ∀ k < i.2.1.length, j ≠ k → (c.getD j (0, 0)).1 = (c.getD k (0, 0)).1 →
        0 < (job i j).1 → 0 < (job i k).1 →
          (c.getD j (0, 0)).2 + (job i j).1 ≤ (c.getD k (0, 0)).2 ∨
            (c.getD k (0, 0)).2 + (job i k).1 ≤ (c.getD j (0, 0)).2 := by
  simp only [check, WellFormed, MPMWellFormed, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    List.isEmpty_eq_false_iff, and_assoc, or_assoc, Nat.pos_iff_ne_zero]
  simp only [or_iff_not_imp_left, not_not, ne_eq]

-- In a well-formed instance, every operation is the first operation of its job.
private theorem get_eq_job {i : MPMJobShopInstance} (hw : WellFormed i) (t : Operation i) :
    (i.2.1.get t.1).get t.2 = job i t.1 := by
  obtain ⟨⟨j, hj⟩, k, hk⟩ := t
  have hl := hw.2 _ (List.getElem_mem hj)
  obtain rfl : k = 0 := by simp only [List.get_eq_getElem] at hk; omega
  simp only [job, List.getD_eq_getElem _ _ hj, List.headD_eq_head?_getD, List.head?_eq_getElem?]
  exact (List.getD_eq_getElem _ _ hk).symm

private theorem operation_ext {i : MPMJobShopInstance} (hw : WellFormed i) {t u : Operation i}
    (h : t.1.val = u.1.val) : t = u := by
  obtain ⟨j, k⟩ := t
  obtain ⟨j', k'⟩ := u
  obtain rfl : j = j' := Fin.ext h
  have hl : (i.2.1.get j).length = 1 := hw.2 _ (List.get_mem _ _)
  obtain rfl : k = k' := Fin.ext (by omega)
  rfl

private theorem check_sound (i : MPMJobShopInstance) (c : Certificate) (h : check (i, c) = true) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesMakespanFeasible i := by
  obtain ⟨hw, hj, hno⟩ := check_iff.mp h
  refine ⟨hw, fun t => (c.getD t.1 (0, 0)).1, fun t => (c.getD t.1 (0, 0)).2, ⟨fun t => ?_,
    fun t u htu => ?_, fun j k k' hk => ?_⟩, fun t => ?_⟩
  · rw [eligible, get_eq_job hw]
    exact (hj _ t.1.2).1
  · rw [opLength, opLength, get_eq_job hw, get_eq_job hw]
    exact hno _ t.1.2 _ u.1.2 fun h => htu (operation_ext hw h)
  · have hl : (i.2.1.get j).length = 1 := hw.2 _ (List.get_mem _ _)
    omega
  · rw [opLength, get_eq_job hw]
    exact (hj _ t.1.2).2

-- A well-formed feasible instance with an encoding of length `n` has a certificate that passes the
-- check and has an encoding of length at most `n (2 n + 1)`.
private theorem exists_certificate (i : MPMJobShopInstance)
    (h : WellFormed i ∧ MultipurposeParallelTwoMachinesMakespanFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤
      (Polynomial.X * (2 * Polynomial.X + 1)).eval (bitEncode i).length := by
  obtain ⟨hw, a, σ, ⟨ha, hno, -⟩, hK⟩ := h
  let op (j : Fin i.2.1.length) : Operation i :=
    ⟨j, 0, by rw [hw.2 _ (List.get_mem _ j)]; exact one_pos⟩
  have hget {j : ℕ} (hj : j < i.2.1.length) :
      (List.ofFn fun j => (a (op j), σ (op j))).getD j (0, 0) =
        (a (op ⟨j, hj⟩), σ (op ⟨j, hj⟩)) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
  have hjob (j : Fin i.2.1.length) : (i.2.1.get j).get (op j).2 = job i j := get_eq_job hw (op j)
  refine ⟨List.ofFn fun j => (a (op j), σ (op j)), check_iff.mpr ⟨hw, fun j hj => ?_,
    fun j hj k hk hjk => ?_⟩, ?_⟩
  · rw [hget hj, ← hjob ⟨j, hj⟩]
    exact ⟨ha _, hK _⟩
  · rw [hget hj, hget hk, ← hjob ⟨j, hj⟩, ← hjob ⟨k, hk⟩]
    exact hno _ _ fun h => hjk (congrArg (fun t => t.1.val) h)
  · have hn := PolyRaw.length_le_encode_list i.2.1
    have hi := PolyRaw.length_encode_prod i
    have hi' := PolyRaw.length_encode_prod i.2
    refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun r hr => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      have hm := PolyRaw.length_encode_nat_mono
        (hw.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ (op j).2) _ (ha (op j))).2
      have hs := PolyRaw.length_encode_nat_mono ((Nat.le_add_right _ _).trans (hK (op j)))
      rw [PolyRaw.length_encode_prod]
      dsimp only
      omega
    · simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat]
      exact Nat.mul_le_mul_right _ (by omega)

end Helpers

/-- **`PMPM2||C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesMakespan_mem_NP :
    multipurposeParallelTwoMachinesMakespanDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MultipurposeParallelTwoMachinesMakespanFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod cn (polyCanonical_list cn)))) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod dn (polyDecodable_list dn)))) dn))
    (polyCanonical_list (polyCanonical_prod cn cn)) (polyDecodable_list (polyDecodable_prod dn dn))
    (fun x => ?_) polyRaw_check check_sound _ exists_certificate
  unfold multipurposeParallelTwoMachinesMakespanDec
  cases bitDecode (α := MPMJobShopInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespan
