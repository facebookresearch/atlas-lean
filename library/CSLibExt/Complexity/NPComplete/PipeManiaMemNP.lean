/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeManiaDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

/-!
# PIPE MANIA belongs to NP

The certificate lists the tiles in order, with both visits to a cross. The verifier scans
positions of this list, not a range of size given by the binary target. The multiplicity
bound in `Route` gives a polynomial bound on the certificate even for a large target.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Cell := ℕ × ℕ

open Cslib.Complexity.PolyTimeKit in
private theorem certificate_bound {i : PipeManiaInstance} {w : List Cell} (hw : Route i w) :
    let n := (bitEncode i).length
    (bitEncode w).length ≤ 2 * n ^ 2 * (6 * n + 3) := by
  intro n
  have hb : (bitEncode i.1).length ≤ n := by
    unfold n
    rw [length_bitEncode_prod]
    omega
  have hr : rows i ≤ n := (length_le_length_bitEncode i.1).trans hb
  have hc : cols i ≤ n := by
    unfold cols
    cases h : i.1 with
    | nil => simp
    | cons a l =>
      rw [h, length_bitEncode_cons] at hb
      exact (length_le_length_bitEncode a).trans (by omega)
  have ht (v : Cell) (hv : v ∈ w) : v.1 < n ∧ v.2 < n := by
    obtain ⟨h, k, _⟩ := (hw.2.1 v hv).1
    exact ⟨h.trans_le hr, k.trans_le hc⟩
  have hsize (v : Cell) (hv : v ∈ w) : (bitEncode v).length ≤ 3 * n + 1 := by
    obtain ⟨h, k⟩ := ht v hv
    have h₁ := size_le_self v.1
    have h₂ := size_le_self v.2
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  let s := Finset.range n ×ˢ Finset.range n
  have hm : ∀ v ∈ (w : Multiset Cell), v ∈ s := fun v hv => by
    simpa [s] using ht v hv
  have hl : w.length ≤ 2 * n ^ 2 := by
    calc
      w.length = ∑ v ∈ s, w.count v := by
        simpa only [Multiset.coe_count, Multiset.coe_card] using
          (Multiset.sum_count_eq_card hm).symm
      _ ≤ ∑ _v ∈ s, 2 := Finset.sum_le_sum fun v _ => by
        by_cases h : v ∈ w
        · exact hw.2.2.2.2.2.1 v h
        · simp [List.count_eq_zero_of_not_mem h]
      _ = 2 * n ^ 2 := by simp [s, sq, mul_comm]
  exact (length_bitEncode_list_le hsize).trans (Nat.mul_le_mul hl (by omega))

/-! ## Polynomial-time tests on a decoded instance and route -/

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- A list lookup with a fixed default is raw polynomial-time if the list and index are,
even when the index is larger than the list length. -/
public theorem polyRaw_getD {l : α → List β} {k : α → ℕ} (hl : PolyRaw l) (hk : PolyRaw k)
    (d : β) :
    PolyRaw fun a => (l a).getD (k a) d := by
  exact PolyRaw.getD_comp hl hk d

private abbrev Input := PipeManiaInstance × List Cell

-- The indices of earlier visits come from a prefix of the route. In particular, the
-- second visit to a cross can be the last traversal, with no outgoing direction to check.
open Classical in
private noncomputable def check (p : Input) : Bool :=
  let i := p.1
  let w := p.2
  let t := tile i w
  (decide (0 < rows i) && decide (0 < cols i) &&
    i.1.all (fun r => decide (r.length = cols i)) && decide (IsFree i (source i)) &&
    decide (outlet i < 4)) &&
  (decide (w.length = target i) &&
    w.all (fun v => decide (IsFree i v ∧ v ≠ source i)) &&
    decide (0 < w.length → Toward (source i) (outlet i) (t 1)) &&
    (List.range w.length).all (fun k =>
      (List.range 4).any fun d => decide (Toward (t k) d (t (k + 1)))) &&
    (List.range (w.drop 1).length).all (fun k => decide (t k ≠ t (k + 2))) &&
    w.all (fun v => decide (w.count v ≤ 2)) &&
    (List.range (source i :: w).length).all fun k => (List.range (w.take k).length).all fun j =>
      decide (1 ≤ j → t j = t k →
        Straight (t (j - 1)) (t j) (t (j + 1)) ∧
        ((t (j - 1)).1 = (t j).1 ↔ (t (k - 1)).1 ≠ (t k).1) ∧
        (k < w.length → Straight (t (k - 1)) (t k) (t (k + 1)))))

private theorem check_iff (p : Input) : check p = true ↔ WellFormed p.1 ∧ Route p.1 p.2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, List.length_drop, List.length_cons, List.length_take]
  apply and_congr
  · simp only [WellFormed, and_assoc]
  simp only [Route, Adjacent, and_assoc]
  refine and_congr_right fun hn => ?_
  rw [← hn]
  simp +contextual only [Nat.lt_succ_iff, Nat.min_eq_left]

private theorem polyRaw_check : PolyRaw check := by
  classical
  unfold check IsFree Toward Straight tile source outlet target rows cols
  simp only [List.count_eq_length_filter, ne_eq, ← Nat.not_lt, imp_iff_not_or, Bool.decide_and,
    Bool.decide_or, Bool.decide_iff_dist, decide_not, beq_eq_decide]
  fun_prop

/-- **PIPE MANIA belongs to NP.** The certificate is the list of traversed tiles, counting
both visits to any cross traversed twice. -/
public theorem pipeMania_mem_NP : pipeManiaDec ∈ NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PipeManiaFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_bool))
      (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list (polyCanonical_prod cn cn))
    (polyDecodable_list (polyDecodable_prod dn dn)) (fun x => ?_) polyRaw_check (fun i w h => ?_)
    (Polynomial.C 2 * Polynomial.X ^ 2 * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)) ?_
  · unfold pipeManiaDec
    cases bitDecode (α := PipeManiaInstance) x <;> simp
  · obtain ⟨hi, hw⟩ := (check_iff (i, w)).mp h
    exact ⟨hi, w, hw⟩
  · rintro i ⟨hi, w, hw⟩
    exact ⟨w, (check_iff (i, w)).mpr ⟨hi, hw⟩, by simpa using certificate_bound hw⟩

end MetaMathlibExt.Complexity.NPComplete.PipeMania
