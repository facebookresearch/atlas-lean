/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.HalfCollision
public import MathlibExt.GraphTheory.RamseyInducedSizes.QuadraticFlags
import MathlibExt.GraphTheory.RamseyInducedSizes.HalfSamples
import Mathlib.Tactic.Linarith

/-!
# Joint events in the half-reservoir exposure

Four small failure sets are removed from the half of the outcomes giving a sufficiently large
endpoint rise. All frequency estimates refer to the same half sample; the step weights, balance
weights and offsets can depend on the already fixed outer reservoir.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem half_after_four {Ω : Type*} (S : Finset Ω) (span a b c d : Ω → Prop)
    [DecidablePred span] [DecidablePred a] [DecidablePred b] [DecidablePred c] [DecidablePred d]
    (hspan : S.card ≤ 2 * (S.filter span).card)
    (ha : 32 * (S.filter a).card ≤ S.card) (hb : 32 * (S.filter b).card ≤ S.card)
    (hc : 32 * (S.filter c).card ≤ S.card) (hd : 32 * (S.filter d).card ≤ S.card) :
    S.card ≤ 3 * (S.filter fun x => span x ∧ ¬a x ∧ ¬b x ∧ ¬c x ∧ ¬d x).card := by
  classical
  let A := S.filter span
  let B := ((S.filter a ∪ S.filter b) ∪ S.filter c) ∪ S.filter d
  have h0 := card_union_le (S.filter a) (S.filter b)
  have h1 := card_union_le (S.filter a ∪ S.filter b) (S.filter c)
  have h2 := card_union_le ((S.filter a ∪ S.filter b) ∪ S.filter c) (S.filter d)
  have hsize : B.card ≤ (S.filter a).card + (S.filter b).card + (S.filter c).card +
      (S.filter d).card := by dsimp only [B]; omega
  have hrem := le_card_sdiff B A
  have he : S.filter (fun x => span x ∧ ¬a x ∧ ¬b x ∧ ¬c x ∧ ¬d x) = A \ B := by
    ext v
    simp [A,B]
    tauto
  rw [he]
  change S.card ≤ 2 * A.card at hspan
  omega

open Classical in
/-- In a half sample of `R` with `R.card = 2m`, at least one third of the outcomes satisfy
five simultaneous controls: the prescribed affine span is at least `g₀`, few indices fail a
balance check, few indices have large shifted-label collision count, few candidates have large
individual error, and the oversized positive steps have total at most `g |J| √m`. The hypotheses
bound the population means, weights, support for collisions, and the four failure budgets. -/
public theorem half_joint_controls {V ι κ : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Finset V) (I : Finset ι) (J : Finset κ) (X : Finset (Finset V))
    {m k : ℕ} (hm : 0 < m) (hR : R.card = 2 * m) (hk : 0 < k) (hsize : ∀ x ∈ X, x.card ≤ k)
    {h t₁ t₂ b₁ b₂ δ H K b Q g : ℝ} (hh : 0 < h) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hδ : 0 < δ) (hH : 0 < H) (hQ : 0 < Q) (hg : 0 < g)
    (spanW : V → ℝ) (a₀ g₀ : ℝ) (hspan : g₀ ≤ a₀ + (∑ v ∈ R, spanW v) / 2)
    (balance : ι → V → ℝ) (a₁ : ι → ℝ) (hb₁ : ∀ i ∈ I, ∀ v ∈ R, |balance i v| ≤ b₁)
    (hbal : ∀ i ∈ I, m * b₁ ^ 2 + (a₁ i + (∑ v ∈ R, balance i v) / 2) ^ 2 ≤ h / 32 * t₁ ^ 2)
    (offset : ι → Finset V → ℤ) (hcol : ∀ i ∈ I, ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      δ * m + 2 * (|offset i x - offset i y| : ℤ) ≤ (min m (disagreements G R x y).card : ℕ))
    (hbudget : 32 ≤ h * H) (err : Finset V → V → ℝ) (a₂ : Finset V → ℝ)
    (hb₂ : ∀ x ∈ X, ∀ v ∈ R, |err x v| ≤ b₂)
    (herr : ∀ x ∈ X, m * b₂ ^ 2 + (a₂ x + (∑ v ∈ R, err x v) / 2) ^ 2 ≤ (1 / 2) / 32 * t₂ ^ 2)
    (step : κ → V → ℝ) (a₃ : κ → ℝ) (hb₃ : ∀ j ∈ J, ∀ v ∈ R, |step j v| ≤ b)
    (hμ : ∀ j ∈ J, |a₃ j + (∑ v ∈ R, step j v) / 2| ≤ K * Real.sqrt m)
    (hstep : 32 * (b ^ 2 + K ^ 2) ≤ Q * g) :
    let val (w : V → ℝ) (a : ℝ) (D : Finset V) := a + ∑ v ∈ D, w v
    let fails (D : Finset V) i := H * (10 / Real.sqrt (δ * m / (8 * k)) * (X.card : ℝ) ^ 2) <
      ((offCollisions X (fun x => offset i x - (entries G.Adj x D : ℤ))).card : ℝ)
    let cost (D : Finset V) := ∑ j ∈ J, if Q * Real.sqrt m < val (step j) (a₃ j) D then
      val (step j) (a₃ j) D else 0
    (R.powersetCard m).card ≤ 3 * ((R.powersetCard m).filter fun D =>
      g₀ ≤ val spanW a₀ D ∧
      ((I.filter fun i => t₁ < |val (balance i) (a₁ i) D|).card : ℝ) ≤ h * I.card ∧
      ((I.filter (fails D)).card : ℝ) ≤ h * I.card ∧
      ((X.filter fun x => t₂ < |val (err x) (a₂ x) D|).card : ℝ) ≤ (1 / 2) * X.card ∧
      cost D ≤ g * J.card * Real.sqrt m).card := by
  classical
  intro val fails cost
  let S := R.powersetCard m
  have hmn : m < R.card := by omega
  have hfrac : (m : ℝ) / R.card = 1 / 2 := by rw [hR]; push_cast; field_simp
  have hp := half_span_count R spanW a₀ g₀ hR hspan
  let a (D : Finset V) :=
    h * I.card < ((I.filter fun i => t₁ < |val (balance i) (a₁ i) D|).card : ℝ)
  let b' (D : Finset V) := h * I.card < ((I.filter (fails D)).card : ℝ)
  let c (D : Finset V) :=
    (1 / 2 : ℝ) * X.card < ((X.filter fun x => t₂ < |val (err x) (a₂ x) D|).card : ℝ)
  let d (D : Finset V) := g * J.card * Real.sqrt m < cost D
  have ha : 32 * (S.filter a).card ≤ S.card := by
    have ha' := few_bad_sample_sums R I balance a₁ hm hmn hh ht₁ hb₁ (fun i hi => by
      simpa only [hfrac, one_div_mul_eq_div] using hbal i hi)
    change 32 * ((S.filter a).card : ℝ) ≤ S.card at ha'
    exact_mod_cast ha'
  have hb : 32 * (S.filter b').card ≤ S.card := by
    have hb' := half_many_collision_indices G R X I hm hR hk hsize hδ hH offset hcol (h := h)
    change (S.filter b').card * h * H ≤ (S.card : ℝ) at hb'
    have hmul := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg (α := ℝ) (S.filter b').card)
    exact_mod_cast (by nlinarith only [hb', hmul] : 32 * ((S.filter b').card : ℝ) ≤ S.card)
  have hc : 32 * (S.filter c).card ≤ S.card := by
    have hc' := few_bad_sample_sums R X err a₂ hm hmn (show (0 : ℝ) < 1 / 2 by norm_num) ht₂ hb₂
      (fun x hx => by simpa only [hfrac, one_div_mul_eq_div] using herr x hx)
    change 32 * ((S.filter c).card : ℝ) ≤ S.card at hc'
    exact_mod_cast hc'
  have hd : 32 * (S.filter d).card ≤ S.card := by
    have hd' := few_large_step_samples R J step a₃ hm hmn hQ hg hb₃
      (fun j hj => by simpa only [hfrac, one_div_mul_eq_div] using hμ j hj) hstep
    change 32 * ((S.filter d).card : ℝ) ≤ S.card at hd'
    exact_mod_cast hd'
  apply (half_after_four S _ a b' c d hp ha hb hc hd).trans
  apply Nat.mul_le_mul_left _ (card_le_card ?_)
  intro D hD
  obtain ⟨hDS, hsp, h₁, h₂, h₃, h₄⟩ := mem_filter.mp hD
  exact mem_filter.mpr ⟨hDS, hsp, le_of_not_gt h₁, le_of_not_gt h₂, le_of_not_gt h₃,
    le_of_not_gt h₄⟩

end MathlibExt.GraphTheory.RamseyInducedSizes
