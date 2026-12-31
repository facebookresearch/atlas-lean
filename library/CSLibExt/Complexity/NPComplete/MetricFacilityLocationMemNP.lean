/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricFacilityLocationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# NP membership for metric facility location

`metricFacilityLocation_mem_NP` uses the assignment of locations to facilities as the
certificate. The verifier checks that the instance is well formed, that the assignment lists one
candidate location for each location, and that the building costs of the candidates it uses and
the demand-weighted service costs together are within the bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricFacilityLocation

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The candidates that serve some location: the only facilities that need to be built.
private def usedSites (s : List (ℕ × ℕ)) (a : List ℕ) : List (ℕ × ℕ) :=
  s.filter fun p => decide (p.1 ∈ a)

-- The check on an instance and an assignment. Its loops run over the row indices of the matrix
-- instead of the numbers below the location count, which is written in binary.
private def check (z : MetricFacilityLocationInstance × List ℕ) : Bool :=
  let V := List.range z.1.2.1.length
  decide (z.1.2.1.length = z.1.1) && (z.1.2.1.all fun row => decide (row.length = z.1.1)) &&
  (V.all fun u => V.all fun v => decide (decide (cost z.1 u v = 0) = decide (u = v))) &&
  (V.all fun u => V.all fun v => decide (cost z.1 u v = cost z.1 v u)) &&
  (V.all fun u => V.all fun v => V.all fun w =>
    decide (cost z.1 u w ≤ cost z.1 u v + cost z.1 v w)) &&
  decide ((z.1.2.2.1.map Prod.fst).dedup = z.1.2.2.1.map Prod.fst) &&
  (z.1.2.2.1.all fun p => decide (p.1 < z.1.1)) && decide (z.1.2.2.2.1.length = z.1.1) &&
  decide (0 < z.1.2.2.2.2) && decide (z.2.length = z.1.1) &&
  (z.2.all fun u => decide (u ∈ z.1.2.2.1.map Prod.fst)) &&
  decide (((usedSites z.1.2.2.1 z.2).map Prod.snd).sum +
    (V.map fun v => z.1.2.2.2.1.getD v 0 * cost z.1 (z.2.getD v 0) v).sum ≤ z.1.2.2.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check cost usedSites
  fun_prop

private theorem check_iff (i : MetricFacilityLocationInstance) (a : List ℕ) :
    check (i, a) = true ↔ WellFormed i ∧ a.length = i.1 ∧ (∀ u ∈ a, u ∈ i.2.2.1.map Prod.fst) ∧
      ((usedSites i.2.2.1 a).map Prod.snd).sum +
        ((List.range i.1).map fun v => i.2.2.2.1.getD v 0 * cost i (a.getD v 0) v).sum ≤
          i.2.2.2.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    decide_eq_decide, List.dedup_eq_self, List.mem_range, and_assoc]
  exact and_congr_right fun h => by rw [h]

private theorem sound (i : MetricFacilityLocationInstance) (a : List ℕ)
    (h : check (i, a) = true) : WellFormed i ∧ MetricFacilityLocationFeasible i := by
  obtain ⟨hw, hl, ha, hk⟩ := (check_iff i a).mp h
  refine ⟨hw, usedSites i.2.2.1 a, List.filter_sublist, a, hl, fun v hv => ?_, hk⟩
  have hm : a.getD v 0 ∈ a := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  obtain ⟨p, hp, he⟩ := List.mem_map.mp (ha _ hm)
  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true (he.symm ▸ hm)⟩, he⟩

-- If the candidates `s` have distinct locations and every location in `a` belongs to a candidate
-- in the sublist `t` of `s`, then the used candidates cost at most as much as `t`.
private theorem used_le {s t : List (ℕ × ℕ)} {a : List ℕ} (hd : (s.map Prod.fst).Nodup)
    (ht : t.Sublist s) (ha : a ⊆ t.map Prod.fst) :
    ((usedSites s a).map Prod.snd).sum ≤ (t.map Prod.snd).sum := by
  have hs : usedSites s a ⊆ t := by
    intro p hp
    obtain ⟨hps, hu⟩ := List.mem_filter.mp hp
    obtain ⟨q, hq, he⟩ := List.mem_map.mp (ha (of_decide_eq_true hu))
    exact List.inj_on_of_nodup_map hd (ht.subset hq) hps he ▸ hq
  have hn : (usedSites s a).Nodup := (List.Nodup.of_map _ hd).filter _
  obtain ⟨l, hl, hsub⟩ := hn.subperm hs
  rw [← (hl.map Prod.snd).sum_eq]
  exact (hsub.map Prod.snd).sum_le_sum fun _ _ => Nat.zero_le _

-- A yes-instance has an accepted certificate of quadratic encoded length: the assignment of a
-- feasible solution.
private theorem complete (i : MetricFacilityLocationInstance)
    (h : WellFormed i ∧ MetricFacilityLocationFeasible i) :
    ∃ a, check (i, a) = true ∧ (bitEncode a).length ≤
      (Polynomial.X * (2 * Polynomial.X + 1) : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨hw, t, ht, a, hl, ha, hk⟩ := h
  have hs : a ⊆ t.map Prod.fst := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hu
    simpa only [List.getD_eq_getElem _ _ hv] using ha v (by omega)
  have hm (u : ℕ) (hu : u ∈ a) : u ∈ i.2.2.1.map Prod.fst := (ht.map Prod.fst).subset (hs hu)
  have ⟨hr, _, _, _, _, hd, hb, _⟩ := hw
  refine ⟨a, (check_iff _ _).mpr ⟨hw, hl, hm,
    (Nat.add_le_add_right (used_le hd ht hs) _).trans hk⟩, ?_⟩
  have hn : i.1 ≤ (bitEncode i).length := by
    rw [← hr]
    exact (PolyRaw.length_le_encode_list _).trans ((PolyRaw.length_encode_fst_le _).trans
      (PolyRaw.length_encode_snd_le i))
  simpa using bounded_nat_list_encode_length_le a _ (hl.trans_le hn) fun u hu => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hm u hu)
    exact (hb p hp).trans_le hn

/-- **METRIC FACILITY LOCATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem metricFacilityLocation_mem_NP :
    metricFacilityLocationDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MetricFacilityLocationFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cl) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn cn)) (polyCanonical_prod cl cn))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dl) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn dn)) (polyDecodable_prod dl dn)))) cl dl
    (fun x => ?_) polyRaw_check sound _ complete
  unfold metricFacilityLocationDec
  cases bitDecode (α := MetricFacilityLocationInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.MetricFacilityLocation
