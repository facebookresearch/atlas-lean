/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BBalancedCut
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# B-BALANCED CUT belongs to NP

`MetaMathlibExt.Complexity.NPComplete.BBalancedCut.bBalancedCut_mem_NP` proves
membership in NP using a membership bit for each vertex.

A certificate is a list `bs` of bits, read as the set `cutOf n bs` of the vertices `v < n` whose bit
`bs.getD v false` is `true`. The verifier `Check` tests that the instance is well formed and that
this set satisfies the balance and cost bounds. It is a polynomial-time test on decoded values, so
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` applies. For completeness, a cut `C` of
vertices below `n` equals `cutOf n bs` for the list `bs` of its `n` membership bits
(`cutOf_map_range`). In a well-formed instance on `n` vertices, the encoding of this list has at
most three times the length of the canonical encoding of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BBalancedCut

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- The set of the vertices `v < n` whose bit `bs.getD v false` is `true`. -/
private def cutOf (n : ℕ) (bs : List Bool) : Finset ℕ :=
  (Finset.range n).filter fun v => bs.getD v false = true

/-- The test of a certificate `bs` against an instance `i`: the instance is well formed, and the set
`cutOf i.1 bs` satisfies the balance and cost bounds. -/
private def Check (i : BBalancedCutInstance) (bs : List Bool) : Prop :=
  WellFormed i ∧
    i.2.2.2.1.1 * weight i (Finset.range i.1) ≤ i.2.2.2.1.2 *
      min (weight i (cutOf i.1 bs)) (weight i (Finset.range i.1 \ cutOf i.1 bs)) ∧
    cutCost i (cutOf i.1 bs) ≤ i.2.2.2.2

open Classical in
/-- The test `Check` is a raw polynomial-time map on pairs of an instance and a certificate. -/
private theorem polyRaw_check :
    PolyRaw fun z : BBalancedCutInstance × List Bool => decide (Check z.1 z.2) := by
  have h : PolyRaw fun z : BBalancedCutInstance × List Bool =>
      decide (z.1.2.1.length = z.1.1) && decide (z.1.2.2.1.dedup = z.1.2.2.1) &&
      z.1.2.2.1.all (fun e => decide (e.1 < z.1.1) && decide (e.2.1 < z.1.1) &&
        !decide (e.1 = e.2.1)) &&
      z.1.2.2.1.all (fun e => z.1.2.2.1.all fun f =>
        !(decide (e.1 = f.1) && decide (e.2.1 = f.2.1) ||
          decide (e.1 = f.2.1) && decide (e.2.1 = f.1)) || decide (e = f)) &&
      decide (0 < z.1.2.2.2.1.1) && decide (2 * z.1.2.2.2.1.1 ≤ z.1.2.2.2.1.2) &&
      decide (0 < z.1.2.2.2.2) &&
      decide (z.1.2.2.2.1.1 * ((List.range z.1.2.1.length).map fun v => z.1.2.1.getD v 0).sum ≤
        z.1.2.2.2.1.2 * ((List.range z.1.2.1.length).map fun v =>
          if z.2.getD v false then z.1.2.1.getD v 0 else 0).sum) &&
      decide (z.1.2.2.2.1.1 * ((List.range z.1.2.1.length).map fun v => z.1.2.1.getD v 0).sum ≤
        z.1.2.2.2.1.2 * ((List.range z.1.2.1.length).map fun v =>
          if z.2.getD v false then 0 else z.1.2.1.getD v 0).sum) &&
      decide (((z.1.2.2.1.filter fun e => !decide ((decide (e.1 < z.1.1) && z.2.getD e.1 false) =
        (decide (e.2.1 < z.1.1) && z.2.getD e.2.1 false))).map fun e => e.2.2).sum ≤
          z.1.2.2.2.2) := by
    fun_prop
  refine h.congr fun ⟨⟨n, ws, es, ⟨p, q⟩, k⟩, bs⟩ => ?_
  rw [Bool.eq_iff_iff]
  by_cases hn : ws.length = n
  · subst hn
    have hmem (v : ℕ) : decide (v ∈ cutOf ws.length bs) =
        (decide (v < ws.length) && bs.getD v false) := by
      rw [Bool.eq_iff_iff]
      simp [cutOf]
    have hsum (f : ℕ → ℕ) : ((List.range ws.length).map f).sum =
        ∑ v ∈ Finset.range ws.length, f v := rfl
    have hcompl : Finset.range ws.length \ cutOf ws.length bs =
        (Finset.range ws.length).filter fun v => ¬ bs.getD v false = true :=
      (Finset.filter_not _ _).symm
    simp only [Check, WellFormed, weight, cutCost, hmem, hcompl, hsum, ← Nat.mul_min_mul_left,
      le_min_iff, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self,
      Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, or_iff_not_imp_left,
      Bool.not_eq_false, decide_not, ne_eq, and_assoc]
    simp only [cutOf, Finset.sum_filter, ite_not]
  · simp [Check, WellFormed, hn]

/-- If every element of `C` is below `n`, then `C` is the set `cutOf n bs` of the list `bs` of its
membership bits at the vertices below `n`. -/
private theorem cutOf_map_range {n : ℕ} {C : Finset ℕ} (hC : ∀ v ∈ C, v < n) :
    cutOf n ((List.range n).map fun v => decide (v ∈ C)) = C := by
  ext v
  by_cases hv : v < n
  · simp [cutOf, hv]
  · simpa [cutOf, hv] using fun h => hv (hC v h)

/-- **B-BALANCED CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem bBalancedCut_mem_NP :
    bBalancedCutDec ∈ Cslib.Complexity.NP
    := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
      (polyCanonical_prod (polyCanonical_prod cn cn) cn))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
      (polyDecodable_prod (polyDecodable_prod dn dn) dn))))
    (polyCanonical_list polyCanonical_bool) (polyDecodable_list polyDecodable_bool)
    (P := fun i => WellFormed i ∧ BBalancedCutFeasible i) (fun x => ?_) polyRaw_check
    (fun i bs h => ?_) (3 * Polynomial.X) fun i ⟨hw, C, hC, hb, hc⟩ => ?_
  · unfold bBalancedCutDec
    cases bitDecode (α := BBalancedCutInstance) x <;> simp
  · obtain ⟨hw, hb, hc⟩ := of_decide_eq_true h
    exact ⟨hw, _, fun v hv => Finset.mem_range.1 (Finset.mem_filter.1 hv).1, hb, hc⟩
  · refine ⟨(List.range i.1).map fun v => decide (v ∈ C), decide_eq_true ?_, ?_⟩
    · rw [Check, cutOf_map_range hC]
      exact ⟨hw, hb, hc⟩
    · have h₁ := PolyRaw.length_le_encode_list i.2.1
      have h₂ := PolyRaw.length_encode_fst_le i.2
      have h₃ := PolyRaw.length_encode_snd_le i
      have hn := hw.1
      simp only [length_bitEncode_bits, List.length_map, List.length_range, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      omega

end MetaMathlibExt.Complexity.NPComplete.BBalancedCut
