/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.AlternatingValence.AreaBudget
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

/-!
# A winning target at every radius

When `Rᵢ < r ≤ Rᵢ₊₁`, count at the target of the `i`th center. On matching rings this
counts at least as much as the grid except possibly at `i + 2`. On the other rings it
counts the grid itself. The current ring's gain exceeds the possible loss two rings later.
-/

noncomputable section
namespace AlternatingValence

open Finset Metric
open scoped Real

variable {i j : ℕ} {r : ℝ}

private def multiplicity (i : ℕ) (r : ℝ) (z : ℂ) : ℕ :=
  (MeromorphicOn.divisor (fun z => witness z - target i) (ball 0 r) z).toNat

private def sample (i j : ℕ) (r : ℝ) : Finset ℂ := by
  classical
  exact if j % 2 = i % 2 then {center j}
    else (grid (degree j) (threshold j r)).image (site j (degree j))

private lemma sample_near {z : ℂ} (hz : z ∈ sample i j r) : near j z := by
  classical
  unfold sample at hz
  split at hz
  · rw [mem_singleton] at hz
    norm_num [hz, near, coord]
  obtain ⟨k, _, rfl⟩ := mem_image.mp hz
  exact near_site _ _ _

private lemma sample_sum (i : ℕ) (r : ℝ) :
    (∑ j ∈ range (i + 4), ∑ z ∈ sample i j r, (multiplicity i r z : ℝ)) ≤
      ((∑ᶠ z, multiplicity i r z : ℕ) : ℝ) := by
  classical
  let s := range (i + 4)
  let t := fun j => sample i j r
  have hp : (s : Set ℕ).PairwiseDisjoint t := by
    intro j _ k _ hjk
    exact disjoint_left.mpr fun _ hz hw => hjk (near_unique (sample_near hz) (sample_near hw))
  have hm : MeromorphicOn (fun z => witness z - target i) (closedBall 0 r) :=
    fun z _ => (witness_meromorphic z trivial).sub (MeromorphicAt.const _ _)
  have hfin := hm.divisor_ball_support_finite
  let u := s.biUnion t ∪ hfin.toFinset
  have hu : Function.support (multiplicity i r) ⊆ (u : Set ℂ) := by
    intro z hz
    apply mem_union.mpr
    right
    apply hfin.mem_toFinset.mpr
    change MeromorphicOn.divisor (fun z => witness z - target i) (ball 0 r) z ≠ 0
    intro he
    exact hz (by simp [multiplicity, he])
  rw [finsum_eq_sum_of_support_subset _ hu, Nat.cast_sum, ← sum_biUnion hp]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => by positivity)

private lemma hits_le (j : ℕ) (r : ℝ) : hits j r ≤ degree j := by
  have h := card_le_card (filter_subset
    (fun k => 1 + (2 / 3 : ℝ) ^ 2 + 2 * (2 / 3) * Real.cos (angle (degree j) k) < threshold j r)
    (range (degree j)))
  rw [card_range] at h
  exact Nat.cast_le.mpr h

private lemma current_hits (hr : 0 < r) (hu : r ≤ radius (i + 1)) :
    hits i r ≤ degree i - (4 / 15 : ℝ) * degree i := by
  refine grid_outer (degree_pos _) (dvd_mul_right _ _) ?_
  have hp := radius_pos i
  unfold threshold
  rw [radius_succ] at hu
  apply pow_le_pow_left₀ (by positivity)
  rwa [div_le_iff₀ hp, mul_comm (3 / 2 : ℝ)]

private lemma future_hits (hr : 0 < r) (hu : r ≤ radius (i + 1)) :
    hits (i + 2) r ≤ (degree (i + 2) : ℝ) / 4 := by
  refine grid_inner (degree_pos _) (dvd_mul_right _ _) ?_
  have hp := radius_pos (i + 2)
  unfold threshold
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ hp, radius_succ (i + 1)]
  linarith

private lemma site_sum (h : j % 2 ≠ i % 2) (hr : 0 < r) :
    (∑ z ∈ sample i j r, (multiplicity i r z : ℝ)) = hits j r := by
  classical
  have hm : MeromorphicOn (fun z => witness z - target i) (ball 0 r) :=
    fun z _ => (witness_meromorphic z trivial).sub (MeromorphicAt.const _ _)
  have hk (k : ℕ) (hk : k ∈ grid (degree j) (threshold j r)) : k < degree j :=
    mem_range.mp (mem_filter.mp hk).1
  have hi : Set.InjOn (site j (degree j)) (grid (degree j) (threshold j r) : Set ℕ) :=
    (site_inj _ _).mono fun k h => hk k h
  simp only [sample, h, ↓reduceIte, sum_image hi]
  calc
    _ = ∑ _k ∈ grid (degree j) (threshold j r), (1 : ℝ) := by
      refine sum_congr rfl fun k hmem => ?_
      have hz := (grid_iff hr (hk k hmem)).mp hmem
      rw [multiplicity, MeromorphicOn.divisor_apply hm (by simpa using hz), order_site h]
      norm_num
    _ = hits j r := by simp [hits]

private lemma center_sum (h : j % 2 = i % 2) (hr : radius i < r) (hj : j ≤ i) :
    (∑ z ∈ sample i j r, (multiplicity i r z : ℝ)) = degree j := by
  have hm : MeromorphicOn (fun z => witness z - target i) (ball 0 r) :=
    fun z _ => (witness_meromorphic z trivial).sub (MeromorphicAt.const _ _)
  have hz : center j ∈ ball (0 : ℂ) r := by simpa using (radius_mono hj).trans_lt hr
  simp only [sample, h, ↓reduceIte, sum_singleton, multiplicity, MeromorphicOn.divisor_apply hm hz,
    order_center h]
  simp

private lemma ring_gain (hl : radius i < r) (hu : r ≤ radius (i + 1)) (hj : j < i + 4) :
    hits j r + (if j = i then (4 / 15 : ℝ) * degree i else 0) -
      (if j = i + 2 then (degree (i + 2) : ℝ) / 4 else 0) ≤
        ∑ z ∈ sample i j r, (multiplicity i r z : ℝ) := by
  have hr := (radius_pos i).trans hl
  by_cases he : j = i
  · subst j
    rw [center_sum rfl hl le_rfl]
    simp only [↓reduceIte, show i ≠ i + 2 by omega, sub_zero]
    linarith [current_hits hr hu]
  by_cases he' : j = i + 2
  · subst j
    simp only [he, ↓reduceIte, add_zero]
    exact (sub_nonpos.mpr (future_hits hr hu)).trans (sum_nonneg fun _ _ => by positivity)
  simp only [he, he', ↓reduceIte, add_zero, sub_zero]
  by_cases h : j % 2 = i % 2
  · rw [center_sum h hl (by omega)]
    exact hits_le j r
  exact (site_sum h hr).ge

/-- For `Rᵢ < r ≤ Rᵢ₊₁`, the positive divisor count at target `i` dominates the sum
of boundary counts plus `4mᵢ/15` minus `mᵢ₊₂/4`. -/
public lemma count_bound (hl : radius i < r) (hu : r ≤ radius (i + 1)) :
    total i r + (4 / 15 : ℝ) * degree i - (degree (i + 2) : ℝ) / 4 ≤
      ((∑ᶠ z : ℂ, (MeromorphicOn.divisor (fun z => witness z - target i)
        (ball 0 r) z).toNat : ℕ) : ℝ) := by
  have h := (sum_le_sum (s := range (i + 4)) fun j hj =>
    ring_gain hl hu (mem_range.mp hj)).trans (sample_sum i r)
  rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq'] at h
  simp only [mem_range, show i < i + 4 by omega, show i + 2 < i + 4 by omega,
    ↓reduceIte] at h
  exact h

/-- Write `B = total i r` and `mⱼ = degree j`. For any real `r`, if
`n ≥ B + 4mᵢ/15 - mᵢ₊₂/4` and `0 < a ≤ (1 + 1/20000) · (B + 110mᵢ/10⁵) + mᵢ/1000`,
then `n / a ≥ 1 + 10⁻⁶`. -/
public lemma uniform_defect (i : ℕ) (r n a : ℝ) (ha : 0 < a)
    (hn : total i r + (4 / 15 : ℝ) * degree i - (degree (i + 2) : ℝ) / 4 ≤ n)
    (hb : a ≤ (1 + 1 / 20000) * (total i r + (110 * degree i : ℝ) / 10 ^ 5) + degree i / 1000) :
    1 + 1 / 10 ^ 6 ≤ n / a := by
  have hs : total i r ≤ 110 * degree i :=
    (sum_le_sum fun j _ => hits_le j r).trans (degree_sum i)
  rw [le_div_iff₀ ha]
  linarith [(degree_step i).2, (degree_step (i + 1)).2, Nat.cast_nonneg (α := ℝ) (degree i)]

end AlternatingValence
