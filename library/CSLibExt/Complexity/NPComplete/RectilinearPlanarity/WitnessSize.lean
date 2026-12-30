/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.PlacedEdges
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP

/-!
# Size of ranked witnesses

There are four small naturals per listed pair. For a bit string
that decodes to an instance, bound the list length by the output
size of the polynomial-time canonicalizer.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding BitstringEncoding

/-- For coordinates strictly below `m` at every listed endpoint,
framing the proposed sites takes at most `18 * m + 9` bits per pair
by `MinimumEquivalentDigraph.length_encode_list_le` and
`BinaryNatEncoding.bitEncode_pair_nat_length`. -/
theorem witness_length {p : ℕ → ℕ × ℕ} {es : List (ℕ × ℕ)} {m : ℕ}
    (h : ∀ ⦃a b⦄, Listed es a b → (p a).1 < m ∧ (p a).2 < m ∧
      (p b).1 < m ∧ (p b).2 < m) :
    (bitEncode (witness p es)).length ≤ es.length * (18 * m + 9) := by
  have bound {v} (hv : (p v).1 < m) (hw : (p v).2 < m) :
      (bitEncode (p v)).length ≤ 3 * m + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le.mpr (hv.trans Nat.lt_two_pow_self)
    have := Nat.size_le.mpr (hw.trans Nat.lt_two_pow_self)
    omega
  rw [show 18 * m + 9 = 2 * (9 * m + 4) + 1 by omega,
    ← show (witness p es).length = es.length by simp [witness]]
  apply MinimumEquivalentDigraph.length_encode_list_le
  intro v hv
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h (a := a) (b := b) hab
  have ha := bound h₁ h₂
  have hb := bound h₃ h₄
  change (bitEncode (p a, p b)).length ≤ _
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  omega

/-- Some polynomial in the original bit length bounds a passing
witness whenever the input decodes to a well-formed feasible instance. -/
theorem short_witness :
    ∃ q : Polynomial ℕ, ∀ (x : List Bool) (i : RectilinearPlanarityInstance),
      bitDecode x = some i → WellFormed i → RectilinearPlanarityFeasible i →
      ∃ w, (bitEncode w).length ≤ q.eval x.length ∧ Check i.2 w := by
  obtain ⟨f,hf,he⟩ := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  obtain ⟨q,hq⟩ := hf.length_bound
  refine ⟨q * (Polynomial.C 18 * (Polynomial.C 4 * q) + Polynomial.C 9), ?_⟩
  intro x i hd hw h
  have hi := hq x
  rw [he x i hd, PolyRaw.encode_prod, List.length_append] at hi
  have hl := (PolyRaw.length_le_encode_list i.2).trans
    ((Nat.le_add_left _ _).trans hi)
  obtain ⟨_,hp⟩ := h.chart hw
  obtain ⟨p,hp,hb⟩ := hp.rank
  refine ⟨witness p i.2, ?_, hp.check⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
  exact (witness_length hb).trans (Nat.mul_le_mul hl (by omega))

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
