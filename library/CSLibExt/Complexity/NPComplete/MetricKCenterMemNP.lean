/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricKCenterDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.GetD

/-!
# METRIC K-CENTER belongs to NP

A certificate lists one center for each vertex. The verifier checks the metric conditions on
pairs and triples of vertices directly, counts the distinct centers in the assignment and checks
each assigned distance. If a well-formed, feasible instance has a canonical encoding of length
`n`, the assignment witnessing feasibility gives an accepted certificate of at most
`n * (2 * n + 1)` bits.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MetricKCenter

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open KCenter (KCenterInstance KCenterFeasible)

/-- Check well-formedness and whether `a` assigns every vertex a center within the radius,
using at most `k` distinct centers. -/
private def check (i : KCenterInstance) (a : List ℕ) : Bool :=
  let vertices := List.range i.1.length
  i.1.all (fun r => decide (r.length = i.1.length)) &&
    (vertices.all fun u => vertices.all fun v => decide (distance i u v = 0 ↔ u = v)) &&
    (vertices.all fun u => vertices.all fun v => decide (distance i u v = distance i v u)) &&
    (vertices.all fun u => vertices.all fun v => vertices.all fun w =>
      decide (distance i u w ≤ distance i u v + distance i v w)) &&
    decide (0 < i.2.1) && decide (i.2.1 ≤ i.1.length) && decide (0 < i.2.2) &&
    decide (a.length = i.1.length) && decide (a.dedup.length ≤ i.2.1) &&
    a.all (fun f => decide (f < (i.1.getD 0 []).length)) &&
    vertices.all fun c => decide (distance i c (a.getD c 0) ≤ i.2.2)

private theorem check_iff (i : KCenterInstance) (a : List ℕ) :
    check i a = true ↔ WellFormed i ∧ a.length = i.1.length ∧ a.dedup.length ≤ i.2.1 ∧
      (∀ f ∈ a, f < (i.1.getD 0 []).length) ∧
      ∀ c < i.1.length, distance i c (a.getD c 0) ≤ i.2.2 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    WellFormed, and_assoc]
  -- Squareness implies the equal row lengths required by the nonmetric problem.
  exact ⟨fun h => ⟨fun r hr s hs => (h.1 r hr).trans (h.1 s hs).symm, h⟩, And.right⟩

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun p : KCenterInstance × List ℕ => check p.1 p.2) := by
  simp only [check, distance, ← decide_eq_decide]
  fun_prop

/-- **METRIC K-CENTER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem metricKCenter_mem_NP :
    metricKCenterDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i : KCenterInstance => WellFormed i ∧ KCenterFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_nat))
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyCheck ?_ (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := KCenterInstance) x <;> simp [metricKCenterDec, hx]
  · intro i a h
    obtain ⟨hw, hlen, hk, hf, hr⟩ := (check_iff i a).mp h
    refine ⟨hw, a.dedup, List.nodup_dedup a, hk, fun f h => hf f (List.mem_dedup.mp h),
      a, hlen, fun c hc => ⟨List.mem_dedup.mpr ?_, hr c hc⟩⟩
    have hca : c < a.length := by rwa [hlen]
    rw [List.getD_eq_getElem _ _ hca]
    exact List.getElem_mem hca
  · rintro i ⟨hw, fs, -, hk, hf, a, hlen, ha⟩
    have hsub : a ⊆ fs := by
      intro f h
      obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp h
      rw [← List.getD_eq_getElem _ 0 hc]
      exact (ha c (hlen ▸ hc)).1
    have hbound : ∀ f ∈ a, f < (i.1.getD 0 []).length := fun f h => hf f (hsub h)
    have hused : a.dedup ⊆ fs := fun _ h => hsub (List.mem_dedup.mp h)
    have hsize := (List.subperm_of_subset (List.nodup_dedup a) hused).length_le
    refine ⟨a, (check_iff i a).mpr ⟨hw, hlen, hsize.trans hk, hbound,
      fun c hc => (ha c hc).2⟩, ?_⟩
    obtain ⟨-, hsq, -, -, -, hk0, hkN, -⟩ := hw
    have h0 := hk0.trans_le hkN
    have hrow : (i.1.getD 0 []).length = i.1.length :=
      hsq _ (List.getD_eq_getElem i.1 [] h0 ▸ List.getElem_mem h0)
    have hN : i.1.length ≤ (bitEncode i).length :=
      decoded_fst_list_length_le (bitDecode_bitEncode i)
    simpa using bounded_nat_list_encode_length_le a (bitEncode i).length (hlen.le.trans hN)
      fun f h => (hbound f h).trans_le (hrow.le.trans hN)

end MetaMathlibExt.Complexity.NPComplete.MetricKCenter
