/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.DiverseMatching
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.GraphTheory.RamseyInducedSizes.MatchingScale
import Mathlib.Algebra.BigOperators.Pi

/-!
# A three-quarters-power matching with common degrees

Three degree sums give at most `(65 n + 1)^3` possible colors on 65-subsets. In a rich reservoir,
the resulting disjoint petals have a common positive size, the same three degree sums, and
pairwise different neighbourhood multiplicities at a linear number of vertices.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Filter Finset

/-- For all sufficiently large `n`, given a set `A` of at least `a n` vertices for fixed `a > 0`
in a rich set `U` with denominators `d ≥ q^65`, `q ≥ 1`, and `b^5 ≤ n` exceptions, there is a
matching in `A` of at least `n^(3/4)` sets of a single size `1 ≤ k ≤ 65`. Each set has the same
number of ordered adjacencies into each of three prescribed sets. Any two distinct sets disagree
in neighbourhood multiplicity on at least `U.card / q^66` vertices of `U` (natural division). -/
public theorem three_degree_matching (a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop,
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U A W₁ W₂ W₃ : Finset (Fin n))
      (d q b : ℕ), A ⊆ U → a * n ≤ A.card → RichOn G U d q b → 1 ≤ q → q ^ 65 ≤ d → b ^ 5 ≤ n →
      ∃ M : Finset (Finset (Fin n)), ∃ k : ℕ, ∃ c₁ c₂ c₃ : ℕ, 0 < k ∧ k ≤ 65 ∧
        (n : ℝ) ^ (3/4 : ℝ) ≤ M.card ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint ∧
        (∀ x ∈ M, x ⊆ A ∧ x.card = k ∧ entries G.Adj x W₁ = c₁ ∧ entries G.Adj x W₂ = c₂ ∧
          entries G.Adj x W₃ = c₃) ∧ (M : Set (Finset (Fin n))).Pairwise
            (fun x y => U.card / q ^ 66 ≤ (disagreements G U x y).card) := by
  filter_upwards [eventually_matching_budget a ha] with n hn
  intro G _ U A W₁ W₂ W₃ d q b hAU hA hr hq hd hb
  let w (v : Fin n) := ((W₁.filter (G.Adj v)).card, (W₂.filter (G.Adj v)).card,
    (W₃.filter (G.Adj v)).card)
  have hw (x : Finset (Fin n)) : (∑ v ∈ x, w v) =
      (entries G.Adj x W₁, entries G.Adj x W₂, entries G.Adj x W₃) := by
    simp only [w, entries_eq_sum]
    rw [← prod_mk_sum, ← prod_mk_sum]
  let P := range (65 * n + 1)
  let colors := P ×ˢ P ×ˢ P
  have hcolor (x : Finset (Fin n)) (hx : x ∈ A.powersetCard 65) : ∑ v ∈ x, w v ∈ colors := by
    have hW (W : Finset (Fin n)) : entries G.Adj x W ∈ P := by
      have hc := (mem_powersetCard.mp hx).2
      have hnW : W.card ≤ n := by simpa using card_le_univ W
      have hmax := (Rel.card_interedges_le_mul G.Adj x W).trans (Nat.mul_le_mul_left _ hnW)
      rw [hc] at hmax
      exact mem_range.mpr (Nat.lt_succ_of_le hmax)
    rw [hw]
    exact mem_product.mpr ⟨hW W₁, mem_product.mpr ⟨hW W₂, hW W₃⟩⟩
  let p := ⌈2 * (n : ℝ) ^ (19/20 : ℝ)⌉₊
  obtain ⟨hp, hbudget⟩ := hn
  obtain ⟨hnum, hsurvive⟩ := hbudget _ _ hA hb
  have hpal : colors.card = (65 * n + 1) ^ 3 := by simp [colors, P]; ring
  have ht : q ^ 65 * (q * (U.card / q ^ 66)) ≤ U.card := by
    rw [← Nat.mul_assoc, ← pow_succ]
    exact Nat.mul_div_le ..
  obtain ⟨M, k, z, hk, hkK, hc, hM, hall, hsep⟩ := diverse_weighted_matching G U A w colors
    hAU hr (by decide : 1 ≤ 65) hq (show 2 ≤ p from hp) hd ht hcolor
    (by
      rw [hpal, ← Nat.mul_assoc]
      apply lt_of_le_of_lt _ hnum
      have hUn : U.card ≤ n := by simpa using card_le_univ U
      exact Nat.add_le_add_right (Nat.mul_le_mul_left b (Nat.pow_le_pow_left hUn 64)) _)
  refine ⟨M, k, z.1, z.2.1, z.2.2, hk, hkK, ?_, hM, ?_, hsep⟩
  · apply le_of_mul_le_mul_right (a := (b : ℝ) + 1) _ (by positivity)
    exact hsurvive.trans (by exact_mod_cast hc)
  · intro x hx
    obtain ⟨hxA, hxc, hxz⟩ := hall x hx
    rw [hw] at hxz
    exact ⟨hxA, hxc, congrArg Prod.fst hxz, congrArg (fun z => z.2.1) hxz,
      congrArg (fun z => z.2.2) hxz⟩

end MathlibExt.GraphTheory.RamseyInducedSizes
