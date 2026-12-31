/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StorageTimeSequencingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# STORAGE-TIME SEQUENCING belongs to NP

The proposed task order is the entire certificate. The verifier checks that it lists each task
exactly once, that each edge goes forward and that the weighted sum of inclusive interval lengths
is at most `K`. Forward edges rule out directed cycles. The remaining well-formedness checks are
positivity of the task lengths and `K`, valid endpoints and distinct arcs.

A well-formed feasible instance with canonical encoding of length `n` has a passing order
whose encoding uses at most `n * (2 * n + 1)` bits.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def check (i : StorageTimeSequencingInstance) (perm : List ℕ) : Bool :=
  let arcs := i.2.1.map fun e => (e.1, e.2.1)
  i.1.all (fun x => decide (0 < x)) && decide (0 < i.2.2) &&
    i.2.1.all (fun e => decide (e.1 < i.1.length ∧ e.2.1 < i.1.length)) &&
    decide (arcs.dedup = arcs) && decide (perm.length = i.1.length) &&
    decide (perm.dedup = perm) && perm.all (fun t => decide (t < i.1.length)) &&
    i.2.1.all (fun e => decide (perm.idxOf e.1 < perm.idxOf e.2.1)) &&
    decide (storageTime i perm ≤ i.2.2)

private theorem check_iff (i : StorageTimeSequencingInstance) (perm : List ℕ) :
    check i perm = true ↔ WellFormed i ∧ perm.Perm (List.range i.1.length) ∧
      (∀ e ∈ i.2.1, perm.idxOf e.1 < perm.idxOf e.2.1) ∧ storageTime i perm ≤ i.2.2 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.dedup_eq_self,
    and_assoc]
  constructor
  · rintro ⟨hpos, hK, hbounds, harcs, hlen, hnd, htasks, hprec, hcost⟩
    have hsub := List.subperm_of_subset hnd fun t h => List.mem_range.mpr (htasks t h)
    refine ⟨⟨hpos, hbounds, harcs, ?_, hK⟩, hsub.perm_of_length_le (by simp [hlen]), hprec, hcost⟩
    have step : ∀ u v, (Graph i).Adj u v → perm.idxOf u.val < perm.idxOf v.val := by
      rintro u v ⟨e, he, hu, hv⟩
      rw [← hu, ← hv]
      exact hprec e he
    have path : ∀ u v, Relation.TransGen (Graph i).Adj u v →
        perm.idxOf u.val < perm.idxOf v.val := by
      intro u v h
      induction h with
      | single h => exact step _ _ h
      | tail _ h ih => exact ih.trans (step _ _ h)
    exact fun v h => lt_irrefl _ (path v v h)
  · rintro ⟨⟨hpos, hbounds, harcs, -, hK⟩, hperm, hprec, hcost⟩
    exact ⟨hpos, hK, hbounds, harcs, by simpa using hperm.length_eq,
      hperm.nodup_iff.mpr List.nodup_range, fun _ ht => List.mem_range.mp (hperm.mem_iff.mp ht),
      hprec, hcost⟩

attribute [local fun_prop] BinaryNatGcd.le2 PolyRaw.listSum

private theorem checkPoly : PolyRaw (fun z : StorageTimeSequencingInstance × List ℕ =>
    check z.1 z.2) := by
  -- Include the position returned by `idxOf` for an absent task, even on invalid inputs.
  have interval (p : List ℕ) (u v : ℕ) :
      Finset.Icc (min (p.idxOf u) (p.idxOf v)) (max (p.idxOf u) (p.idxOf v)) =
        ((List.range (p.length + 1)).filter fun k =>
          decide (min (p.idxOf u) (p.idxOf v) ≤ k ∧ k ≤ max (p.idxOf u) (p.idxOf v))).toFinset := by
    ext k
    simp only [Finset.mem_Icc, List.mem_toFinset, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    have hu : p.idxOf u ≤ p.length := List.idxOf_le_length
    have hv : p.idxOf v ≤ p.length := List.idxOf_le_length
    omega
  simp only [check, storageTime, interval, List.sum_toFinset _ (List.nodup_range.filter _)]
  simp only [List.range_succ, min_def, max_def]
  fun_prop

/-- **STORAGE-TIME SEQUENCING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem storageTimeSequencing_mem_NP :
    storageTimeSequencingDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have ht := polyDecodable_prod hn (polyDecodable_prod hn hn)
  have hi : PolyDecodable StorageTimeSequencingInstance :=
    polyDecodable_prod hl (polyDecodable_prod (polyDecodable_list ht) hn)
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have ct := polyCanonical_prod cn (polyCanonical_prod cn cn)
  have ci : PolyCanonical StorageTimeSequencingInstance :=
    polyCanonical_prod cl (polyCanonical_prod (polyCanonical_list ct) cn)
  refine mem_NP_of_polyRaw ci hi cl hl
    (P := fun i => WellFormed i ∧ StorageTimeSequencingFeasible i)
    (fun x => ?_) checkPoly (fun i perm h => ?_)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) (fun i h => ?_)
  · cases hx : bitDecode (α := StorageTimeSequencingInstance) x <;>
      simp [storageTimeSequencingDec, hx]
  · obtain ⟨hw, hs⟩ := (check_iff i perm).mp h
    exact ⟨hw, perm, hs⟩
  · obtain ⟨hw, perm, hperm, hp, hc⟩ := h
    refine ⟨perm, (check_iff i perm).mpr ⟨hw, hperm, hp, hc⟩, ?_⟩
    have hlen : i.1.length ≤ (bitEncode i).length :=
      decoded_fst_list_length_le (bitDecode_bitEncode i)
    simpa using bounded_nat_list_encode_length_le perm (bitEncode i).length
      (by simpa [hperm.length_eq] using hlen)
      (fun t ht => (List.mem_range.mp (hperm.mem_iff.mp ht)).trans_le hlen)

end MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing
