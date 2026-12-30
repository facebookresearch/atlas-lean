/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.TraceTime
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Membership of sorting by prefix reversals in NP

Decode a failed input as a list containing zero, which cannot be sorted
to the required identity. A failed certificate decoding is read as the empty
sequence. For a feasible permutation of length `n`, at most `2n` lengths
in `1..n` suffice. Use `MinimumEquivalentDigraph.length_encode_list_le`
to bound their total encoding and a polynomial bound on the input decoder
to express this in terms of the original bitstring length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

local notation "Raw" => Cslib.Complexity.PolynomialEncoding.PolyRaw

private def input (x : List Bool) : PancakeFlippingInstance :=
  (BitstringEncoding.bitDecode x).elim ([0], 0) id

private def cert (x : List Bool) : List ℕ :=
  (BitstringEncoding.bitDecode x).elim [] id

private theorem input_time : Raw input := by
  apply Cslib.Complexity.PolynomialEncoding.PolyRaw.of_bits
  exact Cslib.Complexity.PolynomialEncoding.PolyRaw.decodeElim
    (Cslib.Complexity.PolynomialEncoding.polyCanonical_prod
      (Cslib.Complexity.PolynomialEncoding.polyCanonical_list
        Cslib.Complexity.PolynomialEncoding.polyCanonical_nat)
      Cslib.Complexity.PolynomialEncoding.polyCanonical_nat)
    (Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_prod
      (Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_list
        Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_nat)
      Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_nat) .id ([0], 0)

private theorem cert_time : Raw cert := by
  apply Cslib.Complexity.PolynomialEncoding.PolyRaw.of_bits
  exact Cslib.Complexity.PolynomialEncoding.PolyRaw.decodeElim
    (Cslib.Complexity.PolynomialEncoding.polyCanonical_list
      Cslib.Complexity.PolynomialEncoding.polyCanonical_nat)
    (Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_list
      Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_nat) .id []

private theorem input_iff (x : List Bool) :
    pancakeFlippingDec x ↔ WellFormed (input x) ∧ PancakeFlippingFeasible (input x) := by
  classical
  unfold pancakeFlippingDec input
  cases BitstringEncoding.bitDecode (α := PancakeFlippingInstance) x with
  | some i => simp
  | none =>
    have hn : ¬WellFormed ([0], 0) := by simp [WellFormed, List.range'_succ]
    simp [hn]

private theorem input_length : ∃ q : Polynomial ℕ, ∀ x : List Bool,
    (input x).1.length ≤ q.eval x.length := by
  obtain ⟨q, hq⟩ := (input_time.isPolyTime.comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode).length_bound
  refine ⟨q, fun x => ?_⟩
  apply (Cslib.Complexity.PolynomialEncoding.PolyRaw.length_le_encode_list _).trans
  apply le_trans _ (hq x)
  rw [Function.comp_apply, Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_prod,
    List.length_append, BitstringEncoding.length_delimit]
  omega

/-- Sorting a permutation by at most the encoded number of prefix reversals
belongs to NP. -/
theorem membership : pancakeFlippingDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  obtain ⟨q, hq⟩ := input_length
  have hr : Raw (fun t : List Bool × List Bool => (input t.1, cert t.2)) :=
    .pair (.comp .fst input_time) (.comp .snd cert_time)
  refine ⟨2 * q * (2 * q + 1), _, (hr.comp verify_time).isPolyTime, ?_⟩
  intro x
  rw [input_iff]
  constructor
  · rintro ⟨hp, hf⟩
    obtain ⟨rs, hs, hv⟩ := verify_short hp hf
    refine ⟨BitstringEncoding.bitEncode rs, ?_, ?_⟩
    · have hm := hq x
      have hb : ∀ r ∈ rs, (BitstringEncoding.bitEncode r).length ≤ q.eval x.length := by
        intro r h
        rw [BinaryNatEncoding.length_bitEncode]
        exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans
          ((((verify_iff _ _).mp hv).2.1 r h).2.trans hm)
      apply (MinimumEquivalentDigraph.length_encode_list_le rs _ hb).trans
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      exact Nat.mul_le_mul (by omega) (by omega)
    · simpa [cert] using hv
  · rintro ⟨w, _, hw⟩
    exact verify_sound hw

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
