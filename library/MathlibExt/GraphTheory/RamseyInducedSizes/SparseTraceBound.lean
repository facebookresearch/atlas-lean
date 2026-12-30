/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.NeighborhoodTrace
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Combinatorics.BinomialPartialSum

/-!
# Bounding the number and size of sparse neighbourhood classes

When the size cutoff uses the common homogeneous-set bound, the same partial binomial sum
controls both the number of neighbourhoods and the size of every class.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem trace_product_le {l L s : ℕ} {k : ℝ} (hl : l ≤ L) (hs : 0 < s)
    (hk : (L : ℝ) + s ≤ k * s) :
    ((∑ j ∈ range s, l.choose j) * ((L + s).choose L - 1) : ℕ) ≤ (Real.exp 1 * k) ^ (2 * s) := by
  let T := ∑ j ∈ range (s + 1), ((L + s).choose j : ℝ)
  have hsum : (∑ j ∈ range s, (l.choose j : ℝ)) ≤ T := by
    calc
      _ ≤ ∑ j ∈ range s, ((L + s).choose j : ℝ) := sum_le_sum fun j _ =>
        Nat.cast_le.mpr (Nat.choose_le_choose j (by omega))
      _ ≤ T := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
  have hterm : (((L + s).choose L - 1 : ℕ) : ℝ) ≤ T := by
    apply (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans
    rw [Nat.choose_symm_add (a := L) (b := s)]
    exact single_le_sum (fun j _ => Nat.cast_nonneg ((L + s).choose j)) (self_mem_range_succ s)
  have hT : T ≤ (Real.exp 1 * k) ^ s := by
    apply (Real.sum_choose_le_exp_mul_div_pow hs (show s ≤ L + s by omega)).trans
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by exact_mod_cast hs : (0 : ℝ) < s), Nat.cast_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hk (Real.exp_pos 1).le
  rw [Nat.cast_mul, Nat.cast_sum, two_mul, pow_add]
  exact mul_le_mul (hsum.trans hT) (hterm.trans hT) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans (hterm.trans hT))

open Classical in
/-- Suppose `I` is a maximum independent set of size at most `L`, `Z` is disjoint from `I`,
no clique in `Z` has size `L` or more, and each vertex of `Z` has fewer than `s` neighbours in
`I`, where `s = ⌈20 L / k⌉` for positive `L` and `k ≥ 100`. Then `|Z| ≤ (e k)^(2s)`. -/
public theorem sparse_trace_card_bound {V : Type*} (G : SimpleGraph V) (I Z : Finset V)
    {L : ℕ} {k : ℝ} (hL : 0 < L) (hk : 100 ≤ k) (hI : G.IsIndepSet (I : Set V))
    (hmax : ∀ J : Finset V, G.IsIndepSet (J : Set V) → J.card ≤ I.card)
    (hIL : I.card ≤ L) (hd : Disjoint I Z)
    (hcl : ∀ S ⊆ Z, G.IsClique (S : Set V) → S.card < L)
    (hdeg : ∀ z ∈ Z, (I.filter (G.Adj z)).card < ⌈20 * (L : ℝ) / k⌉₊) :
    (Z.card : ℝ) ≤ (Real.exp 1 * k) ^ (2 * ⌈20 * (L : ℝ) / k⌉₊) := by
  let s := ⌈20 * (L : ℝ) / k⌉₊
  have hk0 : 0 < k := by linarith
  have hs : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have hcut : 20 * (L : ℝ) ≤ (s : ℝ) * k := (div_le_iff₀ hk0).mp (Nat.le_ceil _)
  have hr : (L : ℝ) + s ≤ k * s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (Nat.cast_nonneg (α := ℝ) s)]
  exact (Nat.cast_le.mpr (card_le_sum_choose_mul_of_sparse_traces G I Z hI hmax hd hdeg hcl)).trans
    (trace_product_le hIL hs hr)

end MathlibExt.GraphTheory.RamseyInducedSizes
