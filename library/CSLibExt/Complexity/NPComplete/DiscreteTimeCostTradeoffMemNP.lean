/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DiscreteTimeCostTradeoffDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# DISCRETE TIME-COST TRADEOFF belongs to NP

`discreteTimeCostTradeoff_mem_NP`: the decision problem `discreteTimeCostTradeoffDec` of
`CSLibExt.Complexity.NPComplete.DiscreteTimeCostTradeoffDefs` belongs to `Cslib.Complexity.NP`.

A certificate is a list of pairs `(j, S)`: entry `v` gives the index `j` of the alternative chosen
for activity `v` and a start time `S` of `v`, and a missing entry reads as `(0, 0)`. The verifier
`check` runs on the decoded instance and certificate, and membership follows from
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DiscreteTimeCostTradeoff

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The alternative that the certificate `T` chooses for activity `v`, and `0` past its end. -/
private def choice (T : List (ℕ × ℕ)) (v : ℕ) : ℕ := (T.getD v (0, 0)).1

/-- The start time that the certificate `T` gives to activity `v`, and `0` past its end. -/
private def start (T : List (ℕ × ℕ)) (v : ℕ) : ℕ := (T.getD v (0, 0)).2

/-- The check of a certificate against an instance: the instance is well formed, every activity
has the alternative chosen for it and finishes by the due date, for every arc `(u, v)` activity `u`
finishes by the start time of `v`, and the chosen costs add up to at most the budget. -/
private def check (z : DiscreteTimeCostTradeoffInstance × List (ℕ × ℕ)) : Bool :=
  (z.1.2.1.all fun a => decide (a.1 < a.2) && decide (a.2 < z.1.1)) &&
    decide (z.1.2.2.1.length = z.1.1) &&
    (z.1.2.2.1.all fun l => !l.isEmpty &&
      decide (l.Pairwise fun x y => (decide (x.1 < y.1) && decide (y.2 < x.2)) = true)) &&
    ((List.range z.1.2.2.1.length).all fun v =>
      decide (choice z.2 v < (alternatives z.1 v).length) &&
        decide (start z.2 v + time z.1 (choice z.2) v ≤ z.1.2.2.2.1)) &&
    (z.1.2.1.all fun a => decide (start z.2 a.1 + time z.1 (choice z.2) a.1 ≤ start z.2 a.2)) &&
    decide (((List.range z.1.2.2.1.length).map fun v => cost z.1 (choice z.2) v).sum ≤ z.1.2.2.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.listPairwise

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [choice, start, time, cost, alternatives]
  fun_prop

private theorem check_iff (i : DiscreteTimeCostTradeoffInstance) (T : List (ℕ × ℕ)) :
    check (i, T) = true ↔ WellFormed i ∧ (∀ v < i.1, choice T v < (alternatives i v).length ∧
        start T v + time i (choice T) v ≤ i.2.2.2.1) ∧
      (∀ a ∈ i.2.1, start T a.1 + time i (choice T) a.1 ≤ start T a.2) ∧
        ∑ v ∈ Finset.range i.1, cost i (choice T) v ≤ i.2.2.2.2 := by
  have hs (n : ℕ) : ((List.range n).map fun v => cost i (choice T) v).sum =
      ∑ v ∈ Finset.range n, cost i (choice T) v := rfl
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, List.mem_range, hs, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hn => ?_
  rw [hn]

/-- **Completeness.** A well-formed feasible instance has an accepted certificate whose encoding is
at most `X (6 X + 3)` bits long, where `X` is the length of the encoding of the instance. -/
private theorem complete {i : DiscreteTimeCostTradeoffInstance}
    (h : WellFormed i ∧ DiscreteTimeCostTradeoffFeasible i) : ∃ T, check (i, T) = true ∧
      (bitEncode T).length ≤ (bitEncode i).length * (6 * (bitEncode i).length + 3) := by
  obtain ⟨hw, σ, hσ, ⟨S, hS, hd⟩, hb⟩ := h
  let T := (List.range i.1).map fun v => (σ v, S v)
  have hT {v : ℕ} (hv : v < i.1) : T.getD v (0, 0) = (σ v, S v) := by simp [T, hv]
  have hc {v : ℕ} (hv : v < i.1) : choice T v = σ v := by rw [choice, hT hv]
  have hs {v : ℕ} (hv : v < i.1) : start T v = S v := by rw [start, hT hv]
  have ht {v : ℕ} (hv : v < i.1) : time i (choice T) v = time i σ v := by rw [time, hc hv, time]
  refine ⟨T, (check_iff i T).mpr ⟨hw, fun v hv => ?_, fun a ha => ?_, ?_⟩, ?_⟩
  · rw [hc hv, hs hv, ht hv]
    exact ⟨hσ v hv, hd v hv⟩
  · have h₂ := (hw.1 a ha).2
    have h₁ := (hw.1 a ha).1.trans h₂
    rw [hs h₁, hs h₂, ht h₁]
    exact hS a ha
  · refine (Finset.sum_congr rfl fun v hv => ?_).trans_le hb
    rw [cost, hc (Finset.mem_range.mp hv), cost]
  have h₁ := PolyRaw.length_encode_snd_le i
  have h₂ := PolyRaw.length_encode_snd_le i.2
  have h₃ := PolyRaw.length_encode_snd_le i.2.2
  have h₄ := PolyRaw.length_encode_fst_le i.2.2
  have h₅ := PolyRaw.length_encode_fst_le i.2.2.2
  have hl : T.length ≤ (bitEncode i).length := by
    have := PolyRaw.length_le_encode_list i.2.2.1
    have := hw.2.1
    simp only [T, List.length_map, List.length_range]
    omega
  refine (PolyRaw.length_encode_list_le T (3 * (bitEncode i).length + 1) fun r hr => ?_).trans
    ((Nat.mul_le_mul_right _ hl).trans_eq (by ring))
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
  rw [List.mem_range] at hv
  -- The chosen index is below the number of alternatives, and the start time is at most `d`.
  have hj : (bitEncode (σ v)).length ≤ (alternatives i v).length := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr ((hσ v hv).trans Nat.lt_two_pow_self)
  have hm := PolyRaw.length_le_encode_list (alternatives i v)
  have ha : alternatives i v ∈ i.2.2.1 := by
    rw [alternatives, List.getD_eq_getElem _ _ (by rw [hw.2.1]; exact hv)]
    exact List.getElem_mem _
  have he := PolyRaw.length_encode_mem_le ha
  have hS' := PolyRaw.length_encode_nat_mono ((Nat.le_add_right _ _).trans (hd v hv))
  rw [PolyRaw.length_encode_prod]
  dsimp only
  omega

/-- **DISCRETE TIME-COST TRADEOFF belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem discreteTimeCostTradeoff_mem_NP :
    discreteTimeCostTradeoffDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hc)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list hc)) hc)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hd)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hd)) hd)))
    (polyCanonical_list hc) (polyDecodable_list hd)
    (P := fun i => WellFormed i ∧ DiscreteTimeCostTradeoffFeasible i) (fun x => ?_) polyCheck
    (fun i T h => ?_) (Polynomial.X * (6 * Polynomial.X + 3)) fun i h => ?_
  · unfold discreteTimeCostTradeoffDec
    cases bitDecode (α := DiscreteTimeCostTradeoffInstance) x <;> simp
  · obtain ⟨hw, hv, ha, hb⟩ := (check_iff i T).mp h
    exact ⟨hw, choice T, fun v h => (hv v h).1, ⟨start T, ha, fun v h => (hv v h).2⟩, hb⟩
  · simpa using complete h

end MetaMathlibExt.Complexity.NPComplete.DiscreteTimeCostTradeoff
