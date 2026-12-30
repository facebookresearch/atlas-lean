/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.SixBlocks
public import MathlibExt.NumberTheory.CrootUnitFractions.SixSupports

/-!
# Concentration of small blocks

The prime support of each regular small block has large reciprocal mass (test the window
consisting of zero). Its upper bound, on the other hand, precludes two heavy, nearly
disjoint supports. Hence every relevant window contains a single common multiple.
-/

open Filter Finset Real Topology

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- For sufficiently large `B`, each admissible small block has prime support of mass at least
`0.365 * log log B`. Every integer window of diameter at most `B^105` missed by at most
`B^111` of its members contains a common multiple. -/
public theorem eventually_small_block_concentration : ∀ᶠ B : ℕ in atTop, ∀ E : Finset ℕ,
    (∀ n ∈ E, AdmissibleDenominator B n) → IsSmallBlock B E →
      (0.365 * log (log B) ≤ ∑ p ∈ familyPrimes E, (p : ℝ)⁻¹) ∧
      ∀ W : Finset ℤ, (missed E W).card ≤ B ^ 111 →
        (∀ x ∈ W, ∀ y ∈ W, (x - y).natAbs ≤ B ^ 105) → HasCommonMultiple E W := by
  have hg : Tendsto (fun B : ℕ ↦ log (log B)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_window_dichotomy, eventually_heavy_multiple_per_prime,
    eventually_window_overlap_lt (by norm_num : (0 : ℝ) < 0.0001),
    hg.eventually_gt_atTop 0, eventually_ge_atTop 4] with B hdich hheavy hpair hpos hB
  intro E hE hsmall
  obtain ⟨hr, hlo, _, hcap⟩ := hsmall
  have heta : ((B : ℝ) ^ 140)⁻¹ ≤ 1 / 4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      exact_mod_cast hB.trans (Nat.le_self_pow (by decide : 140 ≠ 0) B))
  have he : E.Nonempty := by
    by_contra! he
    simp only [he, sum_empty] at hlo
    linarith
  constructor
  · obtain ⟨n, hn⟩ := he
    obtain ⟨p, hp⟩ := card_pos.mp ((by decide : 0 < 7).trans_le (hE n hn).2.2.2.2.2)
    have hq : p ∈ familyPrimes E := mem_biUnion.mpr ⟨n, hn, (mem_inter.mp hp).2⟩
    obtain ⟨w, hw, _, hm⟩ := hheavy E {0} hE hr (by simp [missed]) (by simp) p hq
    obtain rfl := mem_singleton.mp hw
    simpa only [primeSupportAt, dvd_zero, filter_true_of_mem fun _ _ ↦ trivial] using hm
  · intro W hm hd
    rcases hdich E W he hE hr hm hd with h | ⟨a, ha, b, hb, hab, _, _, hbounds⟩
    · exact h
    exfalso
    let Q := familyPrimes E
    let X := primeSupportAt Q a
    let Y := primeSupportAt Q b
    have hi : ρ[X ∩ Y] < 0.0001 * log (log B) := hpair Q a b
      (fun p hp ↦ Nat.prime_of_mem_primesLE (familyPrimes_subset hE hp)) hab (hd a ha b hb)
    have hu : ρ[X ∪ Y] ≤ ρ[Q] := sum_le_sum_of_subset_of_nonneg
      (union_subset (filter_subset ..) (filter_subset ..)) (fun p _ _ ↦ by positivity)
    have hsum : ρ[X ∪ Y] + ρ[X ∩ Y] = ρ[X] + ρ[Y] := sum_union_inter
    have h₁ : 0.365 * log (log B) ≤ ρ[X] := (hbounds a (mem_insert_self ..)).1
    have h₂ : 0.365 * log (log B) ≤ ρ[Y] :=
      (hbounds b (mem_insert_of_mem (mem_singleton_self _))).1
    change ρ[Q] < _ at hcap
    change 0 < log (log (B : ℝ)) at hpos
    linarith

end MathlibExt.NumberTheory.CrootUnitFractions
