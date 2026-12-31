/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticKnapsackDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# QUADRATIC KNAPSACK belongs to NP

A certificate for an instance with weights `w₀, …, wₙ₋₁`, capacity `c`, profit matrix `Q` and
bound `K` is a list of natural numbers. The check `check` asks that the instance is well formed,
that the entries of the list are distinct and less than `n`, so that they are items, that the
weights of these items sum to at most `c`, and that the entries of `Q` in their rows and columns
sum to at least `K`.

* `check_sound`: an instance with a certificate that passes the check is well formed and has a
  feasible set of items.
* `check_complete`: a well-formed instance with a feasible set of items has a certificate that
  passes the check and whose encoding has at most `m (2 m + 1)` bits, where `m` is the length of
  the encoding of the instance.
* `quadraticKnapsack_mem_NP`: QUADRATIC KNAPSACK belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticKnapsack

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The check of a list `s` against an instance `(w, c, Q, K)`: the instance is well formed, and
`s` lists distinct items, given by their positions in `w`, of total weight at most `c` and total
profit at least `K`. -/
private def check (z : QuadraticKnapsackInstance × List ℕ) : Bool :=
  z.1.1.all (fun a => decide (0 < a)) && decide (0 < z.1.2.1) &&
    decide (z.1.2.2.1.length = z.1.1.length) &&
    z.1.2.2.1.all (fun r => decide (r.length = z.1.1.length)) &&
    decide (z.2.dedup = z.2) && z.2.all (fun k => decide (k < z.1.1.length)) &&
    decide ((z.2.map fun k => z.1.1.getD k 0).sum ≤ z.1.2.1) &&
    decide (z.1.2.2.2 ≤
      (z.2.map fun k => (z.2.map fun l => (z.1.2.2.1.getD k []).getD l 0).sum).sum)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

private theorem check_iff (i : QuadraticKnapsackInstance) (s : List ℕ) :
    check (i, s) = true ↔ WellFormed i ∧ s.Nodup ∧ (∀ k ∈ s, k < i.1.length) ∧
      (s.map fun k => i.1.getD k 0).sum ≤ i.2.1 ∧
      i.2.2.2 ≤ (s.map fun k => (s.map fun l => (i.2.2.1.getD k []).getD l 0).sum).sum := by
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.dedup_eq_self, and_assoc]

/-- **Soundness.** An instance with a certificate that passes the check is well formed and has a
feasible set of items, the set of the listed items. -/
private theorem check_sound (i : QuadraticKnapsackInstance) (s : List ℕ)
    (h : check (i, s) = true) : WellFormed i ∧ QuadraticKnapsackFeasible i := by
  obtain ⟨hw, hs, hn, hc, hK⟩ := (check_iff i s).1 h
  exact ⟨hw, s.toFinset, by simpa using hn, by simpa only [List.sum_toFinset _ hs] using hc,
    by simpa only [List.sum_toFinset _ hs] using hK⟩

/-- **Completeness.** A well-formed instance with a feasible set of items has a certificate that
passes the check and whose encoding has at most `m (2 m + 1)` bits, where `m` is the length of the
encoding of the instance. -/
private theorem check_complete (i : QuadraticKnapsackInstance)
    (h : WellFormed i ∧ QuadraticKnapsackFeasible i) : ∃ s, check (i, s) = true ∧
      (bitEncode s).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨hw, S, hn, hc, hK⟩ := h
  refine ⟨S.toList, (check_iff i _).2 ⟨hw, S.nodup_toList, by simpa using hn,
    by simpa only [Finset.sum_map_toList] using hc,
    by simpa only [Finset.sum_map_toList] using hK⟩, ?_⟩
  have hm : i.1.length ≤ (bitEncode i).length :=
    (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  have hS : S.toList.length ≤ i.1.length := by
    simpa using Finset.card_le_card fun k hk => Finset.mem_range.2 (hn k hk)
  exact (bounded_nat_list_encode_length_le _ _ hS (by simpa using hn)).trans
    (Nat.mul_le_mul hm (by omega))

/-- **QUADRATIC KNAPSACK belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem quadraticKnapsack_mem_NP :
    quadraticKnapsackDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (α := QuadraticKnapsackInstance) (β := List ℕ) ?_ ?_
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ QuadraticKnapsackFeasible i) (fun x => ?_) polyRaw_check
    check_sound (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · exact polyCanonical_prod (polyCanonical_list polyCanonical_nat) (polyCanonical_prod
      polyCanonical_nat (polyCanonical_prod (polyCanonical_list (polyCanonical_list
        polyCanonical_nat)) polyCanonical_nat))
  · exact polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod (polyDecodable_list (polyDecodable_list
        polyDecodable_nat)) polyDecodable_nat))
  · cases h : bitDecode (α := QuadraticKnapsackInstance) x <;> simp [quadraticKnapsackDec, h]
  · simpa using check_complete i h

end MetaMathlibExt.Complexity.NPComplete.QuadraticKnapsack
