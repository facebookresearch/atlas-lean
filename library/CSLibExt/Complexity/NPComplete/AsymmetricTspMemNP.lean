/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AsymmetricTspDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TRAVELING SALESPERSON (ASYMMETRIC) belongs to NP

The certificate is the tour itself. For an instance `(n, w, B)`, the verifier checks that `n` is
positive, `w` has `n` rows of length `n` and zero diagonal, the tour has length `n` and contains
every city below `n`, and its total weight including the return edge is at most `B`. Coverage and
length together rule out repetitions. The verifier loops over the length of the supplied tour,
not the binary number `n`, so even a malformed instance cannot force an exponentially long loop.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def check (i : AsymmetricTspInstance) (tour : List ℕ) : Bool :=
  decide (0 < i.1) && decide (i.2.1.length = i.1) &&
    i.2.1.all (fun row => decide (row.length = i.1)) && decide (tour.length = i.1) &&
    (List.range tour.length).all (fun v =>
      decide ((i.2.1.getD v []).getD v 0 = 0) && decide (v ∈ tour)) &&
    decide (TourLength i.2.1 tour ≤ i.2.2)

private theorem check_iff (i : AsymmetricTspInstance) (tour : List ℕ) :
    check i tour = true ↔ WellFormed i ∧ tour.length = i.1 ∧ (∀ v < i.1, v ∈ tour) ∧
      TourLength i.2.1 tour ≤ i.2.2 := by
  by_cases h : tour.length = i.1 <;> simp [check, WellFormed, h, forall_and, and_assoc]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum BinaryNatGcd.mod2

private theorem polyCheck : PolyRaw (fun z : AsymmetricTspInstance × List ℕ => check z.1 z.2) := by
  unfold check TourLength
  fun_prop

/-- **TRAVELING SALESPERSON (ASYMMETRIC) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem asymmetricTsp_mem_NP :
    asymmetricTspDec ∈ Cslib.Complexity.NP := by
  have perm {n : ℕ} {tour : List ℕ} (hlen : tour.length = n) (hall : ∀ v < n, v ∈ tour) :
      (List.range n).Perm tour := by
    have hsub : List.range n ⊆ tour := fun v hv => hall v (List.mem_range.mp hv)
    exact (List.subperm_of_subset List.nodup_range hsub).perm_of_length_le (by simp [hlen])
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ AsymmetricTspFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyCheck ?_ (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := AsymmetricTspInstance) x <;> simp [asymmetricTspDec, hx]
  · intro i tour h
    obtain ⟨hw, hlen, hall, hB⟩ := (check_iff i tour).mp h
    exact ⟨hw, tour, (perm hlen hall).nodup_iff.mp List.nodup_range, hlen, hall, hB⟩
  · rintro i ⟨hw, tour, -, hlen, hall, hB⟩
    refine ⟨tour, (check_iff i tour).mpr ⟨hw, hlen, hall, hB⟩, ?_⟩
    have hn : i.1 ≤ (bitEncode i).length := by
      rw [← hw.2.1]
      exact (PolyRaw.length_le_encode_list i.2.1).trans
        ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    refine (PolyRaw.length_encode_list_le tour (bitEncode i).length ?_).trans
      (Nat.mul_le_mul_right _ (hlen.le.trans hn))
    intro v hv
    have hv' := List.mem_range.mp ((perm hlen hall).mem_iff.mpr hv)
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hv'.le.trans hn)

end MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp
