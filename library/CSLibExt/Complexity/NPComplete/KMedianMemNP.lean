/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KMedianDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# k-MEDIAN (GENERALIZED, NONMETRIC) belongs to NP

`kMedian_mem_NP` uses the list of the locations assigned to the clients as the certificate. The
verifier checks that all rows of the cost matrix have the same length, that the certificate lists
one existing location for each client, that it lists no more different locations than the instance
allows to open, and that the total cost of the assignment is within the budget.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KMedian

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The check on an instance and an assignment. The open locations are the assigned ones, each
-- counted once.
private def check (z : KMedianInstance × List ℕ) : Bool :=
  (z.1.1.all fun r => z.1.1.all fun r' => decide (r.length = r'.length)) &&
  decide (z.2.length = z.1.1.length) && decide (z.2.dedup.length ≤ z.1.2.1) &&
  (z.2.all fun f => decide (f < (z.1.1.getD 0 []).length)) &&
  decide (((List.range z.1.1.length).map fun c =>
    (z.1.1.getD c []).getD (z.2.getD c 0) 0).sum ≤ z.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

private theorem check_iff (i : KMedianInstance) (a : List ℕ) :
    check (i, a) = true ↔ WellFormed i ∧ a.length = i.1.length ∧ a.dedup.length ≤ i.2.1 ∧
      (∀ f ∈ a, f < (i.1.getD 0 []).length) ∧
      ∑ c ∈ Finset.range i.1.length, (i.1.getD c []).getD (a.getD c 0) 0 ≤ i.2.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]
  rfl

private theorem sound (i : KMedianInstance) (a : List ℕ) (h : check (i, a) = true) :
    WellFormed i ∧ KMedianFeasible i := by
  obtain ⟨hw, hl, hK, ha, hB⟩ := (check_iff i a).mp h
  refine ⟨hw, a.dedup, a.nodup_dedup, hK, by simpa using ha, a, hl, fun c hc => ?_, hB⟩
  rw [List.getD_eq_getElem _ _ (hl ▸ hc)]
  exact List.mem_dedup.mpr (List.getElem_mem _)

-- A yes-instance has an accepted certificate of quadratic encoded length: the assignment of a
-- feasible solution.
private theorem complete (i : KMedianInstance) (h : WellFormed i ∧ KMedianFeasible i) :
    ∃ a, check (i, a) = true ∧ (bitEncode a).length ≤
      (Polynomial.X * (2 * Polynomial.X + 1) : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨hw, F, -, hK, hF, a, hl, ha, hB⟩ := h
  have hs : a ⊆ F := by
    intro f hf
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hf
    simpa only [List.getD_eq_getElem _ _ hc] using ha c (hl ▸ hc)
  have hd : a.dedup.length ≤ F.length :=
    (a.nodup_dedup.subperm fun f hf => hs (List.mem_dedup.mp hf)).length_le
  refine ⟨a, (check_iff _ _).mpr ⟨hw, hl, hd.trans hK, fun f hf => hF f (hs hf), hB⟩, ?_⟩
  have hi := PolyRaw.length_encode_fst_le i
  have hm : (i.1.getD 0 []).length ≤ (bitEncode i.1).length := by
    simpa [PolyRaw.encode_nil] using
      (PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_getD_le i.1 0 [])
  simpa using bounded_nat_list_encode_length_le a _
    (hl.trans_le ((PolyRaw.length_le_encode_list _).trans hi))
    fun f hf => (hF f (hs hf)).trans_le (hm.trans hi)

/-- **k-MEDIAN (GENERALIZED, NONMETRIC) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem kMedian_mem_NP :
    kMedianDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ KMedianFeasible i)
    (polyCanonical_prod (polyCanonical_list cl) (polyCanonical_prod cn cn))
    (polyDecodable_prod (polyDecodable_list dl) (polyDecodable_prod dn dn)) cl dl
    (fun x => ?_) polyRaw_check sound _ complete
  unfold kMedianDec
  cases bitDecode (α := KMedianInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.KMedian
