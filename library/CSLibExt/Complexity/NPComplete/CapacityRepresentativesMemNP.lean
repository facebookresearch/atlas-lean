/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacityRepresentativesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# CAPACITY REPRESENTATIVES belongs to NP

The verifier checks that the decoded instance is well formed and that the proposed list `t`
chooses one representative from each set in order. The sets are then pairwise disjoint, so the
representatives are distinct. Summing the capacities over ordered pairs of unequal representatives
therefore gives the sum over distinct positions required by the problem. The verifier compares
this sum with the instance's lower bound.

For a well-formed feasible instance, the list witnessing feasibility passes the check and its
canonical encoding is no longer than the canonical encoding of the list of sets.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CapacityRepresentatives

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- The table of capacities between the representatives `t`: the row of `a` holds, at `b`, the
entry `0` when `b = a` and `c(a, b)` otherwise. -/
private def vals (i : CapacityRepresentativesInstance) (t : List ℕ) : List (List ℕ) :=
  t.map fun a => t.map fun b => if b = a then 0 else capacity i a b

/-- Check that `i` is well formed, `t` has exactly one entry per set in order, each entry belongs
to its set, and the sum of the entries of `vals i t` reaches the bound in `i`. -/
private def check (i : CapacityRepresentativesInstance) (t : List ℕ) : Bool :=
  (i.2.1.all fun r => decide (r.length = i.2.1.length)) &&
    (i.1.all fun s => s.all fun x => decide (x < i.2.1.length)) &&
    decide (i.1.flatten.dedup = i.1.flatten) && decide (0 < i.2.2) &&
    decide (t.length = i.1.length) && (t.zip i.1).all (fun p => decide (p.1 ∈ p.2)) &&
    decide (i.2.2 ≤ (vals i t).flatten.sum)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private theorem polyCheck :
    PolyRaw (fun z : CapacityRepresentativesInstance × List ℕ => check z.1 z.2) := by
  unfold check vals capacity
  fun_prop

/-- In a well-formed instance, the representatives of different sets are different. -/
private theorem nodup_of_forall₂ {t : List ℕ} {S : List (List ℕ)} (hS : S.flatten.Nodup)
    (ht : List.Forall₂ (fun a s => a ∈ s) t S) : t.Nodup := by
  have hd := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hS).2
  have hl := ht.length_eq
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro k l hk hl' hkl heq
  have h₁ := ht.get hk (hl ▸ hk)
  have h₂ := ht.get hl' (hl ▸ hl')
  simp only [List.get_eq_getElem] at h₁ h₂
  rw [heq] at h₁
  exact hd k l _ _ hkl h₁ h₂

/-- **The total of the table.** For distinct representatives `t`, the entries of the table of
capacities between them sum to `∑_{k ≠ l} c(tₖ, tₗ)`. -/
private theorem sum_vals (i : CapacityRepresentativesInstance) {t : List ℕ} (ht : t.Nodup) :
    (vals i t).flatten.sum = ∑ k ∈ Finset.range t.length,
      ∑ l ∈ (Finset.range t.length).filter (· ≠ k), capacity i (t.getD k 0) (t.getD l 0) := by
  rw [List.sum_flatten, vals, List.map_map, ← Fin.sum_univ_fun_getElem, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Function.comp_apply, ← Fin.sum_univ_fun_getElem, Finset.sum_filter, Finset.sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [List.getD_eq_getElem _ _ k.2, List.getD_eq_getElem _ _ l.2]
  simp only [ht.getElem_inj_iff]
  by_cases hlk : (l : ℕ) = k <;> simp [hlk]

private theorem check_iff (i : CapacityRepresentativesInstance) (t : List ℕ) :
    check i t = true ↔ WellFormed i ∧ List.Forall₂ (fun a s => a ∈ s) t i.1 ∧
      i.2.2 ≤ ∑ k ∈ Finset.range i.1.length, ∑ l ∈ (Finset.range i.1.length).filter (· ≠ k),
        capacity i (t.getD k 0) (t.getD l 0) := by
  have hcheck : check i t = true ↔ WellFormed i ∧ List.Forall₂ (fun a s => a ∈ s) t i.1 ∧
      i.2.2 ≤ (vals i t).flatten.sum := by
    simp only [check, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.dedup_eq_self, List.forall₂_iff_zip, Prod.forall, and_assoc]
  rw [hcheck]
  refine and_congr_right fun hw => and_congr_right fun ht => ?_
  rw [sum_vals i (nodup_of_forall₂ hw.2.2.1 ht), ht.length_eq]

/-- If `t` takes one element from each set in `S` in order, its canonical encoding is no longer
than that of `S`. -/
private theorem length_cert_le {t : List ℕ} {S : List (List ℕ)}
    (ht : List.Forall₂ (fun a s => a ∈ s) t S) :
    (bitEncode t).length ≤ (bitEncode S).length := by
  induction ht with
  | nil => exact le_rfl
  | cons ha _ ih =>
    have := PolyRaw.length_encode_mem_le ha
    simp only [PolyRaw.encode_cons, List.length_append, length_delimit]
    omega

/-- **CAPACITY REPRESENTATIVES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem capacityRepresentatives_mem_NP :
    capacityRepresentativesDec ∈ Cslib.Complexity.NP := by
  have hcList := polyCanonical_list polyCanonical_nat
  have hdList := polyDecodable_list polyDecodable_nat
  have hcRows := polyCanonical_list hcList
  have hdRows := polyDecodable_list hdList
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CapacityRepresentativesFeasible i)
    (polyCanonical_prod hcRows (polyCanonical_prod hcRows polyCanonical_nat))
    (polyDecodable_prod hdRows (polyDecodable_prod hdRows polyDecodable_nat))
    hcList hdList ?_ polyCheck ?_ Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := CapacityRepresentativesInstance) x <;>
      simp [capacityRepresentativesDec, hx]
  · intro i t h
    obtain ⟨hw, ht, hK⟩ := (check_iff i t).mp h
    exact ⟨hw, t, ht, hK⟩
  · rintro i ⟨hw, t, ht, hK⟩
    refine ⟨t, (check_iff i t).mpr ⟨hw, ht, hK⟩, ?_⟩
    rw [Polynomial.eval_X]
    exact (length_cert_le ht).trans (PolyRaw.length_encode_fst_le i)

end MetaMathlibExt.Complexity.NPComplete.CapacityRepresentatives
