/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumQuadraticAssignmentDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MAXIMUM QUADRATIC ASSIGNMENT belongs to NP

`maximumQuadraticAssignment_mem_NP` uses the permutation as a certificate. The verifier
checks symmetry and sums the off-diagonal products over indices bounded by the length of
that list, not by the possibly much larger dimension claimed in a malformed instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumQuadraticAssignment

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

-- A list of length n containing every index must be a permutation of the range.
private def permOK (n : ℕ) (p : List ℕ) : Bool :=
  decide (p.length = n) && (List.range p.length).all fun j => decide (j ∈ p)

private theorem perm_iff (n : ℕ) (p : List ℕ) : permOK n p ↔ p.Perm (List.range n) := by
  simp only [permOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨rfl, h⟩
    have hsub : List.range p.length ⊆ p := fun j => h j
    exact ((List.subperm_of_subset List.nodup_range hsub).perm_of_length_le (by simp)).symm
  · intro hp
    have hl : p.length = n := by simpa using hp.length_eq
    exact ⟨hl, fun j hj => hp.mem_iff.mpr (hl ▸ hj)⟩

private def check (i : MaximumQuadraticAssignmentInstance) (p : List ℕ) : Bool :=
  let indices := List.range p.length
  let square (m : List (List ℕ)) :=
    decide (m.length = i.1) && m.all fun r => decide (r.length = i.1)
  let symmetric (m : List (List ℕ)) :=
    indices.all fun a => indices.all fun b => decide (entry m a b = entry m b a)
  let score := (indices.map fun a => (indices.map fun b =>
    if b = a then 0 else entry i.2.1 (p.getD a 0) (p.getD b 0) * entry i.2.2.1 a b).sum).sum
  permOK i.1 p && (square i.2.1 && square i.2.2.1 && symmetric i.2.1 && symmetric i.2.2.1 &&
    decide (0 < i.2.2.2) && decide (i.2.2.2 ≤ score))

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun z : MaximumQuadraticAssignmentInstance × List ℕ =>
    check z.1 z.2) := by
  simp only [check, permOK, entry]
  fun_prop

private def meets (i : MaximumQuadraticAssignmentInstance) (p : List ℕ) : Prop :=
  i.2.2.2 ≤ ∑ a ∈ Finset.range i.1, ∑ b ∈ (Finset.range i.1).filter (· ≠ a),
    entry i.2.1 (p.getD a 0) (p.getD b 0) * entry i.2.2.1 a b

private theorem check_iff (i : MaximumQuadraticAssignmentInstance) (p : List ℕ) :
    check i p ↔ p.Perm (List.range i.1) ∧ WellFormed i ∧ meets i p := by
  simp only [check, Bool.and_eq_true, perm_iff]
  refine and_congr_right fun hp => ?_
  have hl : p.length = i.1 := by simpa using hp.length_eq
  simp only [hl, List.all_eq_true, List.mem_range, decide_eq_true_eq, WellFormed,
    QuadraticAssignment.WellFormed, IsSymmetric, meets, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Finset.sum_filter, ne_eq, ite_not, and_assoc]

end Helpers

/-- **MAXIMUM QUADRATIC ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumQuadraticAssignment_mem_NP :
    maximumQuadraticAssignmentDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  have hmc := polyCanonical_list hc
  have hmd := polyDecodable_list hd
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MaximumQuadraticAssignmentFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod hmc (polyCanonical_prod hmc polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hmd (polyDecodable_prod hmd polyDecodable_nat)))
    hc hd ?_ polyCheck ?_ (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := MaximumQuadraticAssignmentInstance) x <;>
      simp [maximumQuadraticAssignmentDec, hx]
  · intro i p h
    obtain ⟨hp, hi, hs⟩ := (check_iff i p).mp h
    exact ⟨hi, p, hp, hs⟩
  · rintro i ⟨hi, p, hp, hs⟩
    refine ⟨p, (check_iff i p).mpr ⟨hp, hi, hs⟩, ?_⟩
    have hn : i.1 ≤ (bitEncode i).length :=
      hi.1.1.symm.le.trans (decoded_middle_list_length_le (bitDecode_bitEncode i))
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    apply bounded_nat_list_encode_length_le
    · rwa [hp.length_eq, List.length_range]
    · exact fun _ ha => (List.mem_range.mp (hp.mem_iff.mp ha)).trans_le hn

end MetaMathlibExt.Complexity.NPComplete.MaximumQuadraticAssignment
