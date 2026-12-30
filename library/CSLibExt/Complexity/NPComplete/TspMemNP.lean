/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TspDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TRAVELING SALESPERSON (SYMMETRIC) belongs to NP

The verifier takes a tour as its witness and computes its length, including the return edge,
from the matrix. It checks symmetry, the diagonal and coverage using the actual row count rather
than the binary city count `n`, which can be much larger on malformed instances.

For a well-formed instance `(n, w, B)` with a tour visiting each city exactly once and of length
at most `B`, completeness uses that tour. Its canonical encoding has at most `m * (2 * m + 1)`
bits, where `m` is the length of the canonical instance encoding: the matrix has `n` rows, so
`n ≤ m`, and each city number is below `n`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tsp

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private def check (i : TspInstance) (tour : List ℕ) : Bool :=
  let cities := List.range i.2.1.length
  decide (0 < i.1) && decide (i.2.1.length = i.1) &&
    i.2.1.all (fun row => decide (row.length = i.1)) &&
    cities.all (fun a => cities.all fun b =>
      decide ((i.2.1.getD a []).getD b 0 = (i.2.1.getD b []).getD a 0)) &&
    cities.all (fun a => decide ((i.2.1.getD a []).getD a 0 = 0)) &&
    decide (tour.dedup = tour) && decide (tour.length = i.1) &&
    cities.all (fun v => decide (v ∈ tour)) && decide (TourLength i.2.1 tour ≤ i.2.2)

private theorem check_iff (i : TspInstance) (tour : List ℕ) :
    check i tour = true ↔ WellFormed i ∧ tour.Nodup ∧ tour.length = i.1 ∧
      (∀ v < i.1, v ∈ tour) ∧ TourLength i.2.1 tour ≤ i.2.2 := by
  by_cases h : i.2.1.length = i.1 <;> simp [check, WellFormed, h, List.dedup_eq_self, and_assoc]

attribute [local fun_prop] BinaryNatGcd.le2 BinaryNatGcd.mod2 PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun z : TspInstance × List ℕ => check z.1 z.2) := by
  simp only [check, TourLength]
  fun_prop

/-- **TRAVELING SALESPERSON (SYMMETRIC) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem tsp_mem_NP :
    tspDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TspFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list hc) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hd) polyDecodable_nat))
    hc hd ?_ polyCheck ?_ (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases h : bitDecode (α := TspInstance) x <;> simp [tspDec, h]
  · intro i tour h
    obtain ⟨hw, ht⟩ := (check_iff i tour).mp h
    exact ⟨hw, tour, ht⟩
  · rintro ⟨n, w, B⟩ ⟨hw, tour, hnd, hlen, hall, hcost⟩
    refine ⟨tour, (check_iff _ _).mpr ⟨hw, hnd, hlen, hall, hcost⟩, ?_⟩
    have hn : n ≤ (bitEncode (n, w, B)).length :=
      hw.2.1.ge.trans (decoded_middle_list_length_le (bitDecode_bitEncode (n, w, B)))
    have hcities : Finset.range n = tour.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · exact fun v hv => List.mem_toFinset.mpr (hall v (Finset.mem_range.mp hv))
      · rw [List.toFinset_card_of_nodup hnd, Finset.card_range, hlen]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_one]
    refine bounded_nat_list_encode_length_le _ _ (hlen.le.trans hn) fun v hv => ?_
    apply lt_of_lt_of_le _ hn
    rw [← Finset.mem_range, hcities]
    exact List.mem_toFinset.mpr hv

end MetaMathlibExt.Complexity.NPComplete.Tsp
