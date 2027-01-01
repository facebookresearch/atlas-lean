/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.ThinApproximation

/-!
# Exhaustivity of the constructed submeasure

For every pairwise disjoint sequence of clopen events `E`, the masses `mass (E i)` tend to zero.
For each positive integer `k` and each `δ > 0`, the level-one costs are eventually at most
`(1 / 2) ^ k + δ`.

## References

* [M. Talagrand, *Maharam's problem* (§6, final proof of exhaustivity)][talagrand2006maharam]
-/

@[expose] public section

open Finset Filter TopologicalSpace
open scoped NNReal ENNReal Topology

namespace MathlibExt.MeasureTheory.Talagrand

private theorem residual_le {ι : Type*} (S : Finset ι) (A : Event) (V : ι → Event) :
    A \ (S.sup (fun i ↦ (V i)ᶜ))ᶜ ≤ S.sup fun i ↦ A \ V i := by
  intro a ha
  obtain ⟨hA, hV⟩ := (show a ∈ A ∧ ¬ a ∉ (↑(S.sup fun i ↦ (V i)ᶜ) : Set Point) from ha)
  have hmem := not_not.mp hV
  simp only [Clopens.coe_finset_sup, Set.mem_iUnion] at hmem
  obtain ⟨i, hi, hai⟩ := hmem
  exact (le_sup (f := fun i ↦ A \ V i) hi) (show a ∈ A \ V i from ⟨hA, hai⟩)

private theorem full_block_cost {k t : ℕ} (ht : 0 < t) (hbudget : t = thinBudget k)
    (m : ℕ → ℕ) (hm : StrictMono m) (hm0 : 0 < m 0) (C : ℕ → Event)
    (hholes : ∀ j (z : Point), ∃ D : Event, AtRank (m (j + 1)) D ∧
      (∀ y ∈ D, Agree (m j) y z) ∧ Disjoint D (C j) ∧ 4 ≤ cost (k + 1) (pinPreimage (m j) z D)) :
    cost k ((range t).sup (fun i ↦ (C i)ᶜ))ᶜ ≤ (1 / 2 : ℝ≥0) ^ k := by
  classical
  let I := (range t).image m
  have hc : I.card = t := by simp [I, card_image_of_injective _ hm.injective]
  have hn : I.Nonempty := card_pos.mp (hc ▸ ht)
  have hz : 0 ∉ I := by
    rintro h
    obtain ⟨j, _, hj⟩ := mem_image.mp h
    exact (hm0.trans_le (hm.monotone (Nat.zero_le j))).ne' hj
  let W := ((range t).sup fun i ↦ (C i)ᶜ)ᶜ
  have hWC {i : ℕ} (hi : i < t) : W ≤ C i := by
    have h := compl_le_compl (le_sup (f := fun i ↦ (C i)ᶜ) (mem_range.mpr hi))
    simpa only [compl_compl] using h
  let x : Mark Event := ⟨W, I, (1 / 2 : ℝ≥0) ^ k⟩
  have hf : ∀ᶠ p in levels.toFilter, (2 : ℝ≥0∞) ≤ coverCost (stage (k + 1) p) ⊤ :=
    Eventually.of_forall fun p ↦ (show (2 : ℝ≥0∞) ≤ threshold (k + 1) by
      exact_mod_cast (le_trans (by norm_num : (2 : ℝ≥0) ≤ 16) (le_threshold _))).trans
        (threshold_le_stage _ p)
  have hy : x ∈ limitLayer k := by
    refine mem_limitLayer_of_holes (x := x) (k := k) hf hn hz (hc.trans hbudget).le ?_ ?_
    · change _ = price k _ I.card
      rw [hc, ← hbudget, price_full k t ht]
    · intro a ha b hb hab z
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      obtain ⟨l, _, rfl⟩ := mem_image.mp hb
      obtain ⟨D, hD, hat, hdis, hcost⟩ := hholes j z
      have hjl : j + 1 ≤ l := hm.lt_iff_lt.mp hab
      refine ⟨D, hD.mono (hm.monotone hjl), hat, hdis.mono_right (hWC (mem_range.mp hj)), ?_⟩
      rw [← coe_cost]
      exact_mod_cast hcost
  apply ENNReal.coe_le_coe.mp
  rw [coe_cost]
  exact coverCost_le_weight (m := x) (C := limitFamily k)
    (Or.inr (Set.mem_iUnion₂.mpr ⟨k, le_rfl, hy⟩))

private theorem block_bound {k t : ℕ} (hk : 0 < k) (E C : ℕ → Event) (δ : ℝ≥0)
    (hW : cost k ((range t).sup (fun i ↦ (C i)ᶜ))ᶜ ≤ (1 / 2 : ℝ≥0) ^ k)
    (htail : ∀ i, ∀ᶠ j in atTop, cost (k + 1) (E j \ C i) ≤ δ / (t + 1)) :
    ∀ᶠ j in atTop, cost 1 (E j) ≤ (1 / 2 : ℝ≥0) ^ k + δ := by
  let W := ((range t).sup fun i ↦ (C i)ᶜ)ᶜ
  have hall := (eventually_all_finset (range t)).mpr fun i _ ↦ htail i
  refine hall.mono fun j hj ↦ ?_
  have hs : cost (k + 1) (E j \ W) ≤ δ := calc
    _ ≤ _ := cost_mono _ (residual_le (range t) (E j) C)
    _ ≤ _ := cost_sup_finset _ _ _
    _ ≤ ∑ _i ∈ range t, δ / (t + 1) := sum_le_sum hj
    _ ≤ δ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      rw [mul_add, mul_one, mul_comm δ]
      exact le_self_add
  exact ((cost_mono 1 (le_sup_sdiff (a := W) (b := E j))).trans (cost_sup_le _ _ _)).trans
    (add_le_add ((cost_level_mono hk W).trans hW) ((cost_level_mono (by omega) _).trans hs))

/-- Bound the mass of a disjoint sequence eventually at every positive dyadic scale,
up to any positive additional error. -/
theorem eventually_dyadic {k : ℕ} (hk : 0 < k) (E : ℕ → Event)
    (hd : Pairwise fun i j ↦ Disjoint (E i) (E j)) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, cost 1 (E i) ≤ (1 / 2 : ℝ≥0) ^ k + δ := by
  let t := thinBudget k
  have ht : 0 < t := by dsimp [t, thinBudget]; positivity
  let d : ℝ≥0 := δ / (t + 1)
  have hd' : 0 < d := by dsimp [d]; positivity
  choose N C hN hhole htail using fun m ↦ thin_approximation (k + 1) m E hd hd'
  let m : ℕ → ℕ := Nat.rec 1 (fun _ j ↦ N j)
  have hm : StrictMono m := strictMono_nat_of_lt_succ fun j ↦ hN (m j)
  have hW := full_block_cost ht rfl m hm (by decide : 0 < 1) (fun j ↦ C (m j))
    (fun j ↦ hhole (m j))
  exact block_bound hk E (fun j ↦ C (m j)) δ hW (fun j ↦ htail (m j))

/-- The level-one real submeasure tends to zero on every pairwise disjoint sequence. -/
theorem mass_exhaustive (E : ℕ → Event) (hd : Pairwise fun i j ↦ Disjoint (E i) (E j)) :
    Tendsto (fun i ↦ mass (E i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  have hδ : 0 < δ := half_pos hε
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k, hk, hp⟩ :=
    ((eventually_gt_atTop 0).and (hlim.eventually_lt_const (half_pos hε))).exists
  refine (eventually_dyadic hk E hd hδ).mono fun i hi ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ mass (E i) from ENNReal.toReal_nonneg)]
  have h' := NNReal.coe_le_coe.mpr hi
  change (cost 1 (E i) : ℝ) < ε
  push_cast at h'
  change (cost 1 (E i) : ℝ) ≤ (1 / 2 : ℝ)^k + ε / 2 at h'
  linarith

end MathlibExt.MeasureTheory.Talagrand
