/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Probability.Distributions.TwoValued
public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDSpanning.MarkedPairs

/-!
# Variance scale and covariance sum

For one row with `N > 0`, `w > 0`, and `N*w ≥ 3`, the sum of ordered off-diagonal covariances
is at most the sum of marginal variances times `relativeError n (N*w)`. Along rows satisfying
`Regime n N w`, this relative bound tends to zero and the sum of marginal variances tends
to infinity.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

namespace Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD.Spanning

variable {n : ℕ}

private theorem hit_lp (s : LineagePair n) (N w : ℝ) : MemLp (hit .spanning N w s) 2 (law n) :=
  .of_bound (measurable_hit ..).aestronglyMeasurable 1
    (ae_of_all _ fun u => by unfold hit; split <;> simp)

private theorem cov_eq (s t : LineagePair n) (N w : ℝ) :
    covariance (hit .spanning N w s) (hit .spanning N w t) (law n) =
      (law n).real {u | hit .spanning N w s u = 1 ∧ hit .spanning N w t u = 1}
        - meanHit s N w * meanHit t N w := by
  rw [covariance_eq_sub (hit_lp ..) (hit_lp ..)]
  congr 1
  rw [integral_of_ae_eq_zero_or_one ((measurable_hit ..).mul (measurable_hit ..)).aemeasurable
    (ae_of_all _ fun u => by simp only [Pi.mul_apply, hit]; split <;> split <;> simp)]
  congr 1; ext u
  simp only [Set.mem_ofPred_eq, Pi.mul_apply, hit]
  split <;> split <;> norm_num

private theorem other_end {s : LineagePair n} {a : Fin n} (ha : a ∈ s.val) :
    ∃ b, a ≠ b ∧ s.val = {a, b} := by
  obtain ⟨b, c, hbc, he⟩ := card_eq_two.mp s.property
  rw [he, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨c, hbc, he⟩
  · exact ⟨b, hbc.symm, he.trans (Finset.pair_comm ..)⟩

private theorem cov_shared_le (s t : LineagePair n) (hne : s ≠ t) (ho : ¬Disjoint s.val t.val)
    {N w : ℝ} (hN : 0 < N) (hw : 0 < w) :
    covariance (hit .spanning N w s) (hit .spanning N w t) (law n) ≤ 24 / (N * w) ^ 2 := by
  obtain ⟨a, has, hat⟩ := not_disjoint_iff.mp ho
  obtain ⟨b, hab, heb⟩ := other_end has
  obtain ⟨c, hac, hec⟩ := other_end hat
  have hbc : b ≠ c := fun h => hne (Subtype.ext (by simp [heb, hec, h]))
  have hs : s = ⟨{a, b}, card_pair hab⟩ := Subtype.ext heb
  have ht : t = ⟨{a, c}, card_pair hac⟩ := Subtype.ext hec
  have hmean (j : LineagePair n) : 0 ≤ meanHit j N w := by
    rw [meanHit, integral_hit_eq_prob]; exact measureReal_nonneg
  rw [cov_eq]
  apply (sub_le_self _ (mul_nonneg (hmean _) (hmean _))).trans
  simpa only [hs, ht] using shared_joint_bound hab hac hbc hN hw

private theorem overlap_card (s : LineagePair n) (F : Finset (LineagePair n)) :
    (F.filter (fun t => ¬Disjoint s.val t.val)).card ≤ 2 * n := by
  classical
  let T (a : Fin n) := univ.image fun b : Fin n => ({a, b} : Finset (Fin n))
  calc _ ≤ (s.val.biUnion T).card := by
         apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ he => Subtype.ext he)
         intro t ht
         obtain ⟨a, has, hat⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2
         obtain ⟨b, _, he⟩ := other_end hat
         exact mem_biUnion.mpr ⟨a, has, mem_image.mpr ⟨b, mem_univ _, he.symm⟩⟩
       _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _a ∈ s.val, n := sum_le_sum fun a _ =>
         (card_image_le : (T a).card ≤ _).trans_eq (by simp)
       _ = _ := by simp [s.property]

/-- Sum of ordered off-diagonal covariances under the joint row law. -/
@[expose] public def offDiagonalCovariance {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) := ∑ s, ∑ t ∈ univ.erase s, covariance (X s) (X t) μ

private theorem offCov_bound (n : ℕ) {N w : ℝ} (hN : 0 < N) (hw : 0 < w) :
    offDiagonalCovariance (law n) (hit .spanning N w) ≤ (n.choose 2 : ℝ) *
      (2 * (n : ℝ) * (24 / (N * w) ^ 2) + (n.choose 2 : ℝ) * (288 / (N * w) ^ 3)) := by
  classical
  let A := 24 / (N * w) ^ 2
  let B := 288 / (N * w) ^ 3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have row (s : LineagePair n) : (∑ t ∈ univ.erase s,
    covariance (hit .spanning N w s) (hit .spanning N w t) (law n)) ≤
      (2 * n : ℝ) * A + (n.choose 2 : ℝ) * B := by
    let F := univ.erase s
    have he : F.card ≤ n.choose 2 := (card_le_univ _).trans_eq (card_lineagePair _)
    calc _ ≤ ∑ t ∈ F, ((if ¬Disjoint s.val t.val then A else 0) + B) := by
           apply sum_le_sum
           intro t ht
           by_cases ho : Disjoint s.val t.val
           · simp only [ho, not_true_eq_false, ite_false, zero_add]
             rw [cov_eq]
             linarith [disjoint_joint_bound s t ho hN hw]
           · simp only [ho, not_false_eq_true, ite_true]
             exact (cov_shared_le s t (mem_erase.mp ht).1.symm ho hN hw).trans
               (le_add_of_nonneg_right hB)
         _ ≤ _ := by
           rw [sum_add_distrib, sum_ite]
           simp only [sum_const, smul_zero, add_zero, nsmul_eq_mul]
           gcongr
           exact_mod_cast overlap_card s F
  calc _ ≤ ∑ _s : LineagePair n, ((2 * n : ℝ) * A + (n.choose 2 : ℝ) * B) :=
    sum_le_sum fun s _ => row s
       _ = _ := by rw [sum_const, card_univ, card_lineagePair, nsmul_eq_mul]

open ProbabilityTheory.FiniteFamily

/-- Upper bound on the normalized off-diagonal contribution in a sparse row. -/
@[expose] public def relativeError (n : ℕ) (L : ℝ) := 288 * ((n : ℝ) / L) + 1728 * ((n : ℝ) / L) ^ 2

/-- The sum of marginal variances grows with the expected number of hits; the total
off-diagonal covariance is bounded by this sum times `relativeError n (N*w)`. -/
public theorem spanning_variance_bounds (n : ℕ) {N w : ℝ} (hN : 0 < N)
    (hw : 0 < w) (hL : 3 ≤ N * w) :
    let X := hit (n := n) .spanning N w
    let V := sumVariance (law n) X
    let p := spanMean (N * w)
    let M := (n.choose 2 : ℝ)
    0 ≤ p ∧ p ≤ 1 ∧ V = M * p * (1 - p) ∧ M * (1 / (6 * (N * w))) ≤ V ∧
      offDiagonalCovariance (law n) X ≤ V * relativeError n (N * w) := by
  let L := N * w
  let p := spanMean L
  let M := (n.choose 2 : ℝ)
  have hpos : 0 < L := mul_pos hN hw
  have hp : 1 / (3 * L) ≤ p := by
    dsimp [p, spanMean]; apply le_add_of_le_of_nonneg _ (by positivity)
    exact one_div_le_one_div_of_le (by positivity) (by change 3 ≤ L at hL; linarith)
  have hhalf : p ≤ 1 / 2 := by
    have b : 2 * L / (1 + 2 * L) ^ 2 ≤ 1 / (1 + 2 * L) := by rw [sq]; field_simp; linarith
    dsimp [p, spanMean]; have hsum : 2 / (1 + 2 * L) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; change 3 ≤ L at hL; linarith
    exact (add_le_add (le_refl (1 / (1 + 2 * L))) b).trans
      ((show 1 / (1 + 2 * L) + 1 / (1 + 2 * L) = 2 / (1 + 2 * L) by ring).le.trans hsum)
  have hp0 : 0 ≤ p := (by positivity : 0 ≤ 1 / (3 * L)).trans hp
  have hv := omega_hits (n := n) .spanning N w p (fun s => integral_hit_spanning s hN hw)
  have hvlow : M * (1 / (6 * L)) ≤ sumVariance (law n) (hit .spanning N w) := by
    rw [hv, mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by dsimp [M]; positivity)
    convert mul_le_mul hp (show 1 / 2 ≤ 1 - p by linarith) (by norm_num) hp0 using 1; ring
  have hM : M ≤ (n : ℝ) ^ 2 := by
    dsimp [M]; rw [Nat.cast_choose_two]; nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  refine ⟨hp0, hhalf.trans (by norm_num), hv, hvlow, (offCov_bound n hN hw).trans ?_⟩
  calc M * (2 * (n : ℝ) * (24 / L ^ 2) + M * (288 / L ^ 3))
    ≤ M * (2 * (n : ℝ) * (24 / L ^ 2) + (n : ℝ) ^ 2 * (288 / L ^ 3)) := by
         gcongr
       _ = (M * (1 / (6 * L))) * relativeError n L := by unfold relativeError; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hvlow (by dsimp [relativeError]; positivity)

/-- The sum of marginal variances diverges in the detectable-IBD scaling regime. -/
public theorem sumVariance_tendsto {n : ℕ → ℕ} {N w : ℕ → ℝ} (h : Regime n N w) :
    Tendsto (fun k => sumVariance (law (n k)) (hit .spanning (N k) (w k))) atTop atTop := by
  have hr : Tendsto (fun k => N k * w k / (n k : ℝ) ^ 2) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h.many_pairs, ?_⟩
    filter_upwards [h.sample_increases.eventually_ge_atTop 2] with k hk
    change 0 < N k * w k / (n k : ℝ) ^ 2
    have hn : (0 : ℝ) < n k := Nat.cast_pos.mpr (by omega)
    exact div_pos (mul_pos (h.population_pos k) (h.threshold_pos k)) (pow_pos hn _)
  have hl : Tendsto (fun k => (1 / 24 : ℝ) * (N k * w k / (n k : ℝ) ^ 2)⁻¹) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) hr.inv_tendsto_nhdsGT_zero
  apply tendsto_atTop_mono' _ _ hl
  filter_upwards [h.sample_increases.eventually_ge_atTop 2,
    h.scaled_increases.eventually_ge_atTop 3] with k hn hx
  have hn' : 2 ≤ (n k : ℝ) := by exact_mod_cast hn
  have hcard : (n k : ℝ) ^ 2 / 4 ≤ ((n k).choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg (Nat.cast_nonneg (n k) (α := ℝ)) (sub_nonneg.mpr hn')]
  have hnum := (spanning_variance_bounds (n k) (h.population_pos k) (h.threshold_pos k) hx).2.2.2.1
  refine le_trans ?_ hnum
  change 1 / 24 * (N k * w k / (n k : ℝ) ^ 2)⁻¹ ≤ _
  rw [inv_div]
  convert mul_le_mul_of_nonneg_right hcard (show 0 ≤ 1 / (6 * (N k * w k)) by
    have hN := h.population_pos k; have hw := h.threshold_pos k; positivity) using 1; ring

end Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD.Spanning
