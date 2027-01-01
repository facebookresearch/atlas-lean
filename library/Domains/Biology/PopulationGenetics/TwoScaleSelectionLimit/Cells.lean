/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Maximal

/-!
# Oscillations on a bounded horizon

Any two nonnegative times less than one mesh apart lie in an interval of two mesh lengths
starting at a grid point. Summing the maximal estimates over these overlapping cells gives
a bound tending to zero as first the group count and then the mesh denominator increase.
-/

open MeasureTheory Filter Set Topology
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- Event that some two times in `[0,L]` less than `δ` apart have values more than `ε` apart. -/
@[expose] public def oscillation {Ω S : Type*} [PseudoMetricSpace S] (X : ℝ → Ω → S)
    (L : ℕ) (δ ε : ℝ) : Set Ω :=
  {ω | ∃ s ∈ Icc (0 : ℝ) L, ∃ t ∈ Icc (0 : ℝ) L, dist s t < δ ∧ ε < dist (X s ω) (X t ω)}

private lemma two_cells {L N : ℕ} (hN : 0 < (N : ℝ)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) L)
    (ht : t ∈ Icc (0 : ℝ) L) (hst : dist s t < (N : ℝ)⁻¹) :
    ∃ i ∈ Finset.range ((L + 1) * N), s ∈ Icc ((i : ℝ) / N) (i / N + 2 / (N : ℝ)) ∧
      t ∈ Icc ((i : ℝ) / N) (i / N + 2 / (N : ℝ)) := by
  let x := min s t
  have hx : 0 ≤ x := le_min hs.1 ht.1
  have hmul := mul_nonneg hx hN.le
  let i := ⌊x * N⌋₊
  refine ⟨i, Finset.mem_range.mpr ((Nat.floor_lt hmul).mpr ?_), ?_, ?_⟩
  · push_cast
    exact mul_lt_mul_of_pos_right ((min_le_left _ _).trans hs.2 |>.trans_lt
      (lt_add_one _)) hN
  all_goals
    have hi : (i : ℝ) / N ≤ x := (div_le_iff₀ hN).mpr (Nat.floor_le hmul)
    have hj : x < (i + 1 : ℝ) / N := (lt_div_iff₀ hN).mpr (Nat.lt_floor_add_one _)
    rw [add_div, one_div] at hj
    rw [Real.dist_eq, abs_lt] at hst
    rw [show (2 : ℝ) / N = 2 * (N : ℝ)⁻¹ from div_eq_mul_inv _ _]
    unfold x at hi hj
    rcases le_total s t with h | h
    · rw [min_eq_left h] at hi hj
      constructor <;> linarith
    · rw [min_eq_right h] at hi hj
      constructor <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m n : ℕ+} {w σ ρ C ε : ℝ} (e : Evolution m n w σ ρ P) (Y : Configuration m n → ℝ)

private lemma cell_bound (hC : 0 ≤ C)
    (h : ∀ x y, accelerated w σ ρ (fun z => (Y z - Y y) ^ 2) x ≤ C ∧
      accelerated w σ ρ (fun z => (Y z - Y y) ^ 4) x ≤ C * ((Y x - Y y) ^ 2 + ((m : ℝ)⁻¹) ^ 2))
    (L N : ℕ) (hε : 0 < ε) (hN : 0 < (N : ℝ)) (hsmall : 8 * C * (2 / (N : ℝ)) ≤ (ε / 2) ^ 2) :
    P.real (oscillation (fun t ω => Y (e.X t ω)) L (N : ℝ)⁻¹ ε) ≤
      (L + 1 : ℝ) * 64 * C * (C * (2 / (N : ℝ)) + ((m : ℝ)⁻¹) ^ 2) / (ε / 2) ^ 4 := by
  let S := Finset.range ((L + 1) * N)
  let B := fun i : ℕ => {ω | ∃ u ∈ Icc ((i : ℝ) / N) (i / N + 2 / (N : ℝ)),
    ε / 2 < |Y (e.X u ω) - Y (e.X ((i : ℝ) / N) ω)|}
  have hsub : oscillation (fun t ω => Y (e.X t ω)) L (N : ℝ)⁻¹ ε ⊆ ⋃ i ∈ S, B i := by
    rintro ω ⟨s, hs, t, ht, hst, hω⟩
    obtain ⟨i, hi, hi₁, hi₂⟩ := two_cells hN hs ht hst
    refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
    by_cases h₁ : ε / 2 < |Y (e.X s ω) - Y (e.X ((i : ℝ) / N) ω)|
    · exact ⟨s, hi₁, h₁⟩
    refine ⟨t, hi₂, ?_⟩
    have ha := abs_sub_le (Y (e.X s ω)) (Y (e.X ((i : ℝ) / N) ω)) (Y (e.X t ω))
    rw [abs_sub_comm (Y (e.X ((i : ℝ) / N) ω)) (Y (e.X t ω))] at ha
    simp only [Real.dist_eq] at hω
    linarith
  have hB (i : ℕ) : P.real (B i) ≤
      32 * C * (C * (2 / (N : ℝ)) + ((m : ℝ)⁻¹) ^ 2) * (2 / (N : ℝ)) / (ε / 2) ^ 4 := by
    have hs : 0 ≤ (i : ℝ) / N := by positivity
    have ht : (i : ℝ) / N ≤ i / N + 2 / (N : ℝ) := le_add_of_nonneg_right (by positivity)
    simpa only [add_sub_cancel_left] using e.maximal Y hC h hs (half_pos hε)
      (by simpa only [add_sub_cancel_left] using hsmall) ht
  refine ((measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_biUnion_finset_le S B)).trans
    ((Finset.sum_le_sum (fun i _ => hB i)).trans_eq ?_)
  simp only [S, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp
  ring

private lemma choose_mesh (L : ℕ) (hε : 0 < ε) (C η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, 0 < (N : ℝ) ∧ 8 * C * (2 / (N : ℝ)) ≤ (ε / 2) ^ 2 ∧
      (L + 1 : ℝ) * 64 * C * (C * (2 / (N : ℝ))) / (ε / 2) ^ 4 < η := by
  have hlim : Tendsto (fun N : ℕ => 2 / (N : ℝ)) atTop (𝓝 0) := by
    have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul 2
  have h₁ := hlim.const_mul (8 * C)
  have h₂ := ((hlim.const_mul C).const_mul ((L + 1 : ℝ) * 64 * C)).div_const ((ε / 2) ^ 4)
  simp only [mul_zero, zero_div] at h₁ h₂
  obtain ⟨N, hN, hs, hl⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((h₁.eventually_lt_const (by positivity : 0 < (ε / 2) ^ 2)).and
      (h₂.eventually_lt_const hη))).exists
  exact ⟨N, by exact_mod_cast hN, hs.le, hl⟩

/-- Given nonnegative `w, σ, ρ` and positive group and individual counts `p, q` tending to
infinity with `q/p → θ`, for any `ε, η > 0` and `C²` test on `[0,1]` there is a scale `δ > 0`
at which the probability of an oscillation exceeding `ε` in the empirical pairing on `[0,L]`
is eventually at most `η`. -/
public theorem scalar_modulus {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {p q : ℕ → ℕ+} {θ : ℝ} (E : (k : ℕ) → Evolution (p k) (q k) w σ ρ (P k))
    (hw : 0 ≤ w) (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ)
    (hp : Tendsto (fun k => (p k : ℕ)) atTop atTop)
    (hq : Tendsto (fun k => (q k : ℕ)) atTop atTop)
    (hr : Tendsto (fun k => (q k : ℝ) / (p k : ℝ)) atTop (𝓝 θ))
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (L : ℕ) (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ k in atTop,
      (P k).real (oscillation (fun t ω => obs f ((E k).X t ω)) L δ ε) ≤ η := by
  obtain ⟨C, hC, hb⟩ := centered_powers hw hσ hρ hp hq hr hf
  obtain ⟨N, hN, hs, hl⟩ := choose_mesh L hε C η hη
  have hlim : Tendsto (fun k => (p k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp)
  have hlim' := (((hlim.pow 2).const_add (C * (2 / (N : ℝ)))).const_mul
    ((L + 1 : ℝ) * 64 * C)).div_const ((ε / 2) ^ 4)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hlim'
  refine ⟨(N : ℝ)⁻¹, by positivity, ?_⟩
  filter_upwards [hb, hlim'.eventually_lt_const hl] with k hk hk'
  exact (cell_bound (E k) (obs f) hC.le hk L N hε hN hs).trans hk'.le

end Domains.Biology.PopulationGenetics.TwoScaleSelection
