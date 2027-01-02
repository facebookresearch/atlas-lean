/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.LimitFunctions
public import MathlibExt.Analysis.Complex.ValueDistribution.StarMapProfile

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The limiting star map of a function with extremal deficiency sum

The limit functions of a meromorphic function whose finite values have deficiency sum two form,
after a modification on a null set, a subharmonic star map of height at most `C * exp (ρ * s)`. For
such a function `2 * ρ` is an integer `n ≥ 2`, and `n / 2` times every deficiency is an integer.
-/

public section

open MeasureTheory Metric Real Set Filter Topology MeromorphicOn

namespace ValueDistribution

namespace IsExtremalSequence

variable {F : ℂ → ℂ} {ρ : ℝ} {r : ℕ → ℝ}

section limits

variable (h : IsExtremalSequence F ρ r) {𝓤 : Ultrafilter ℕ} (h𝓤 : (𝓤 : Filter ℕ) ≤ atTop)
  {v : ℂ → ℝ} (hv : TendstoLocL1 (𝓤 : Filter ℕ) (heightSeq F r) v)
  {u : ℂ → ℂ → ℝ} (hu : ∀ b, TendstoLocL1 (𝓤 : Filter ℕ) (coordSeq F r b) (u b))

include h h𝓤

include hv in
-- The kernel means of the limit height satisfy the sub-mean-value inequality.
theorem kernelMean_height_le {κ : ℂ → ℝ} (hκ : Continuous κ) (hκs : HasCompactSupport κ)
    (hκ0 : ∀ t, 0 ≤ κ t) (x : ℂ) {t : ℝ} (ht : 0 < t) :
    kernelMean κ v x ≤ circleAverage (kernelMean κ v) x t :=
  kernelMean_le_circleAverage_of_tendsto_normLog 𝓤
    (g := fun k ↦ expPull (deriv F) (r k)) (T := fun k ↦ characteristic F ⊤ (r k))
    (fun k ↦ meromorphic_expPull h.meromorphic.deriv (r k))
    (fun k ↦ order_expPull_ne_top h.deriv_order_ne_top (h.radius_pos k)) h.characteristic_pos
    (fun R ↦ (h.tendsto_sum_max_divisor h.meromorphic.deriv
      (max_divisor_deriv_le h.meromorphic h.order_ne_top) R).mono_left h𝓤)
    hv.integrable_limit hv.tendsto hκ hκs hκ0 x ht

include hv in
-- The limit height is at most its means against radial kernels.
theorem ae_height_le_kernelMean {κ : ℂ → ℝ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hκ : Continuous κ) (hκs : HasCompactSupport κ) (hκ0 : ∀ t, 0 ≤ κ t)
    (hκε : ∀ t, ε < ‖t‖ → κ t = 0) (hκr : ∀ s t, ‖s‖ = ‖t‖ → κ s = κ t) (hκ1 : ∫ t, κ t = 1) :
    ∀ᵐ c, v c ≤ kernelMean κ v c :=
  ae_le_kernelMean_of_tendsto_normLog 𝓤
    (g := fun k ↦ expPull (deriv F) (r k)) (T := fun k ↦ characteristic F ⊤ (r k))
    (fun k ↦ meromorphic_expPull h.meromorphic.deriv (r k))
    (fun k ↦ order_expPull_ne_top h.deriv_order_ne_top (h.radius_pos k)) h.characteristic_pos
    (fun R ↦ (h.tendsto_sum_max_divisor h.meromorphic.deriv
      (max_divisor_deriv_le h.meromorphic h.order_ne_top) R).mono_left h𝓤)
    hv.integrable_limit hv.tendsto hε hε1 hκ hκs hκ0 hκε hκr hκ1

include hv hu in
-- The kernel means of `v - 2 * u b` satisfy the sub-mean-value inequality.
theorem kernelMean_height_sub_coord_le (b : ℂ) {κ : ℂ → ℝ} (hκ : Continuous κ)
    (hκs : HasCompactSupport κ) (hκ0 : ∀ t, 0 ≤ κ t) (x : ℂ) {t : ℝ} (ht : 0 < t) :
    kernelMean κ (fun z ↦ v z - 2 * u b z) x ≤
      circleAverage (kernelMean κ fun z ↦ v z - 2 * u b z) x t := by
  obtain ⟨hg, hgo, hgd⟩ := divisor_deriv_div_sq h.meromorphic h.order_ne_top b
  have hw := hv.sub_const_mul (hu b) 2
  refine kernelMean_le_circleAverage_of_tendsto_normLog 𝓤
    (g := fun k ↦ expPull (fun z ↦ deriv F z * ((F z - b)⁻¹ * (F z - b)⁻¹)) (r k))
    (T := fun k ↦ characteristic F ⊤ (r k))
    (fun k ↦ meromorphic_expPull hg (r k))
    (fun k ↦ order_expPull_ne_top hgo (h.radius_pos k)) h.characteristic_pos
    (fun R ↦ (h.tendsto_sum_max_divisor hg (fun z ↦ (hgd z).2) R).mono_left h𝓤)
    hw.integrable_limit (fun R ↦ (hw.tendsto R).congr fun k ↦ ?_) hκ hκs hκ0 x ht
  have h1 := ae_ne_zero_of_meromorphic (meromorphic_expPull h.meromorphic.deriv (r k))
    (order_expPull_ne_top h.deriv_order_ne_top (h.radius_pos k))
  have h2 := ae_ne_zero_of_meromorphic (meromorphic_expPull (h.meromorphic_sub b) (r k))
    (order_expPull_ne_top (h.order_ne_top b) (h.radius_pos k))
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2] with P hP1 hP2
  have h3 : normLog (expPull (fun z ↦ deriv F z * ((F z - b)⁻¹ * (F z - b)⁻¹)) (r k))
      (characteristic F ⊤ (r k)) P = heightSeq F r k P - 2 * coordSeq F r b k P := by
    simp only [expPull] at hP1 hP2
    have h4 := norm_ne_zero_iff.2 hP1
    have h5 := norm_ne_zero_iff.2 hP2
    simp only [normLog, heightSeq, coordSeq, expPull, norm_mul, norm_inv]
    rw [Real.log_mul h4 (mul_ne_zero (inv_ne_zero h5) (inv_ne_zero h5)),
      Real.log_mul (inv_ne_zero h5) (inv_ne_zero h5), Real.log_inv]
    ring
  rw [h3]

omit h h𝓤 in
include hv in
theorem ae_height_periodic (n : ℤ) : ∀ᵐ P, v (P + n * (2 * π * Complex.I)) = v P := by
  refine (hv.comp_add_right (n * (2 * π * Complex.I))).ae_eq ?_
  have h1 : (fun k z ↦ heightSeq F r k (z + n * (2 * π * Complex.I))) = heightSeq F r := by
    ext k z
    simp only [heightSeq, normLog, expPull_add_two_pi_mul_I]
  rwa [h1]

omit h h𝓤 in
include hu in
theorem ae_coord_periodic (b : ℂ) (n : ℤ) :
    ∀ᵐ P, u b (P + n * (2 * π * Complex.I)) = u b P := by
  refine ((hu b).comp_add_right (n * (2 * π * Complex.I))).ae_eq ?_
  have h1 : (fun k z ↦ coordSeq F r b k (z + n * (2 * π * Complex.I))) = coordSeq F r b := by
    ext k z
    simp only [coordSeq, normLog, expPull_add_two_pi_mul_I]
  rw [h1]
  exact hu b

end limits

end IsExtremalSequence

-- A property that holds almost everywhere on the boxes `[-m, m] × [0, 2π]` and is invariant under
-- translation by `2πi` holds almost everywhere.
theorem ae_of_ae_box_of_periodic {p : ℂ → Prop}
    (hbox : ∀ m : ℕ, ∀ᵐ P ∂volume.restrict (box (-m) m), p P)
    (hper : ∀ᵐ P : ℂ, ∀ n : ℤ, p (P + n * (2 * π * Complex.I)) → p P) : ∀ᵐ P : ℂ, p P := by
  have h1 : ∀ᵐ P : ℂ, ∀ m : ℕ, P ∈ box (-m) m → p P :=
    ae_all_iff.2 fun m ↦ (ae_restrict_iff' (measurableSet_box _ _)).1 (hbox m)
  have h2 : ∀ᵐ P : ℂ, ∀ n : ℤ, ∀ m : ℕ, P + n * (2 * π * Complex.I) ∈ box (-m) m →
      p (P + n * (2 * π * Complex.I)) := by
    rw [ae_all_iff]
    intro n
    exact (measurePreserving_add_right volume
      ((n : ℂ) * (2 * π * Complex.I))).quasiMeasurePreserving.ae h1
  filter_upwards [h2, hper] with P hP hP'
  obtain ⟨m, hm⟩ := exists_nat_ge |P.re|
  refine hP' (-stripIndex P) (hP (-stripIndex P) m ?_)
  rw [mem_box]
  have h3 : (P + ((-stripIndex P : ℤ) : ℂ) * (2 * π * Complex.I)).re = P.re := by simp
  have h4 : (P + ((-stripIndex P : ℤ) : ℂ) * (2 * π * Complex.I)).im =
      P.im - stripIndex P * (2 * π) := by
    simp
    ring
  rw [h3, h4]
  exact ⟨abs_le.1 hm, Ico_subset_Icc_self (im_sub_stripIndex_mem P)⟩

-- If non-negative integrable functions `f j` have integrals at most `C / (j + 1)`, their infimum
-- vanishes almost everywhere.
theorem ae_iInf_ofReal_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    (hf : ∀ j, Integrable (f j) μ) (h0 : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x) {C : ℝ}
    (hC : ∀ j : ℕ, ∫ x, f j x ∂μ ≤ C / (j + 1)) : ∀ᵐ x ∂μ, ⨅ j, ENNReal.ofReal (f j x) = 0 := by
  have h1 : ∫⁻ x, ⨅ j, ENNReal.ofReal (f j x) ∂μ = 0 := by
    refine le_antisymm ?_ zero_le
    have h2 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (C / (j + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal (Tendsto.div_atTop tendsto_const_nhds ?_)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine ge_of_tendsto' h2 fun j ↦ ?_
    calc ∫⁻ x, ⨅ j, ENNReal.ofReal (f j x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (f j x) ∂μ :=
          lintegral_mono fun x ↦ iInf_le _ j
      _ = ENNReal.ofReal (∫ x, f j x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal (hf j) (h0 j)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hC j)
  have h2 : AEMeasurable (fun x ↦ ⨅ j, ENNReal.ofReal (f j x)) μ :=
    AEMeasurable.iInf fun j ↦ (hf j).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  exact (lintegral_eq_zero_iff' h2).1 h1

namespace IsExtremalSequence

variable {F : ℂ → ℂ} {ρ : ℝ} {r : ℕ → ℝ}

theorem limit_charInt_nonneg (h : IsExtremalSequence F ρ r) {𝓤 : Ultrafilter ℕ}
    (h𝓤 : (𝓤 : Filter ℕ) ≤ atTop) {a b L : ℝ} (hab : a ≤ b)
    (hL : Tendsto (charInt F r a b) (𝓤 : Filter ℕ) (𝓝 L)) : 0 ≤ L := by
  refine ge_of_tendsto hL (h𝓤 ?_)
  filter_upwards [h.eventually_one_le_radius (-a)] with k hr
  have hT := h.characteristic_pos k
  have h1 : 0 ≤ ∫ s in a..b, characteristic F ⊤ (r k * exp s) :=
    intervalIntegral.integral_nonneg hab fun s hs ↦
      characteristic_nonneg (hr.2 s (by simpa using hs.1))
  rw [charInt]
  positivity

section star

variable (h : IsExtremalSequence F ρ r) {𝓤 : Ultrafilter ℕ} (h𝓤 : (𝓤 : Filter ℕ) ≤ atTop)
  {v : ℂ → ℝ} (hv : TendstoLocL1 (𝓤 : Filter ℕ) (heightSeq F r) v)
  {u : ℂ → ℂ → ℝ} (hu : ∀ b, TendstoLocL1 (𝓤 : Filter ℕ) (coordSeq F r b) (u b))
  {B : Set ℂ} {d : ℂ → ℝ}
  (hd : ∀ b ∈ B, ∀ ε > 0, ∀ᶠ R in atTop,
    (d b - ε) * characteristic F ⊤ R ≤ proximity F (b : WithTop ℂ) R)
  (hsum : ∀ ε > 0, ∃ A : Finset ℂ, (A : Set ℂ) ⊆ B ∧ 2 - ε ≤ ∑ b ∈ A, d b)

include h h𝓤 hv hu hd

-- The defect of a finite sum of coordinates from the height, on boxes.
theorem setIntegral_box_height_sub_sum_le {a b L : ℝ} (hab : a ≤ b)
    (hL : Tendsto (charInt F r a b) (𝓤 : Filter ℕ) (𝓝 L)) {A : Finset ℂ} (hA : (A : Set ℂ) ⊆ B) :
    IntegrableOn (fun P ↦ v P - ∑ c ∈ A, u c P) (box a b) ∧
      ∫ P in box a b, (v P - ∑ c ∈ A, u c P) ≤ (2 - ∑ c ∈ A, d c) * L := by
  have hsub := IsGrowthSequence.box_subset_closedBall_max a b
  have i1 : IntegrableOn v (box a b) :=
    (integrableOn_closedBall hv.integrable_limit 0 _).mono_set hsub
  have i2 (c : ℂ) : IntegrableOn (u c) (box a b) :=
    (integrableOn_closedBall (hu c).integrable_limit 0 _).mono_set hsub
  have i3 : IntegrableOn (fun P ↦ ∑ c ∈ A, u c P) (box a b) := integrable_finsetSum _ fun c _ ↦ i2 c
  refine ⟨i1.sub i3, ?_⟩
  rw [integral_sub i1 i3, integral_finsetSum _ fun c _ ↦ i2 c, sub_mul, Finset.sum_mul]
  refine sub_le_sub (h.setIntegral_box_height_le h𝓤 hv hab hL) (Finset.sum_le_sum fun c hc ↦ ?_)
  exact h.le_setIntegral_box_coord h𝓤 hu hab hL (hd c (hA hc))

include hsum in
-- At almost every point of the plane the limit functions define a point of the star.
theorem ae_isStarPoint (hB : B.Countable) :
    ∀ᵐ P, IsStarPoint (fun b : B ↦ u b P) (v P) := by
  have hBc : Countable B := hB.to_subtype
  refine ae_of_ae_box_of_periodic (fun m ↦ ?_) ?_
  · have hab : (-m : ℝ) ≤ m := by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
    obtain ⟨L, hL⟩ := h.exists_tendsto_charInt h𝓤 hab
    have hL0 := h.limit_charInt_nonneg h𝓤 hab hL
    choose A hAB hA using fun j : ℕ ↦ hsum (1 / ((j : ℝ) + 1)) (by positivity)
    have hint (j : ℕ) := h.setIntegral_box_height_sub_sum_le h𝓤 hv hu hd hab hL (hAB j)
    have hinf := ae_iInf_ofReal_eq_zero (fun j ↦ (hint j).1)
      (fun j ↦ ae_restrict_of_ae ((h.ae_sum_coord_le_height h𝓤 hv hu (A j)).mono fun P hP ↦
        sub_nonneg.2 hP)) (C := L) fun j ↦ by
          refine (hint j).2.trans ?_
          have h1 : 2 - ∑ c ∈ A j, d c ≤ 1 / ((j : ℝ) + 1) := by linarith [hA j]
          calc _ ≤ 1 / ((j : ℝ) + 1) * L := mul_le_mul_of_nonneg_right h1 hL0
            _ = _ := by ring
    have h1 : ∀ᵐ P, ∀ b c : B, b ≠ c → min (u b P) (u c P) = 0 := by
      refine ae_all_iff.2 fun b ↦ ae_all_iff.2 fun c ↦ ?_
      by_cases hbc : b = c
      · exact Eventually.of_forall fun P hP ↦ absurd hbc hP
      · exact (h.ae_min_coord_eq_zero h𝓤 hu fun h2 ↦ hbc (Subtype.ext h2)).mono fun P hP _ ↦ hP
    have h2 : ∀ᵐ P, ∀ b : B, 0 ≤ u b P := ae_all_iff.2 fun b ↦ h.ae_coord_nonneg h𝓤 hu b
    have h3 : ∀ᵐ P, ∀ b : B, u b P ≤ v P := by
      refine ae_all_iff.2 fun b ↦ (h.ae_sum_coord_le_height h𝓤 hv hu {(b : ℂ)}).mono fun P hP ↦ ?_
      simpa using hP
    filter_upwards [hinf, ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_of_ae h3,
      ae_restrict_of_ae (h.ae_height_nonneg h𝓤 hv)] with P hq hmin hu0 huv hv0
    -- the height is bounded by any bound of the finite sums
    have key (x : ℝ) (hx : ∀ j, ∑ c ∈ A j, u c P ≤ x) : v P ≤ x := by
      have h4 : ENNReal.ofReal (v P - x) ≤ ⨅ j, ENNReal.ofReal (v P - ∑ c ∈ A j, u c P) :=
        le_iInf fun j ↦ ENNReal.ofReal_le_ofReal (by linarith [hx j])
      rw [hq] at h4
      linarith [ENNReal.ofReal_eq_zero.1 (le_antisymm h4 zero_le)]
    refine ⟨hv0, ?_⟩
    by_cases hall : ∀ b : B, u b P = 0
    · refine .inl ⟨le_antisymm (key 0 fun j ↦ ?_) hv0, hall⟩
      exact (Finset.sum_eq_zero fun c hc ↦ hall ⟨c, hAB j hc⟩).le
    · right
      push Not at hall
      obtain ⟨b, hb⟩ := hall
      have hb0 : 0 < u b P := lt_of_le_of_ne (hu0 b) hb.symm
      have hother : ∀ c : B, c ≠ b → u c P = 0 := by
        intro c hc
        have h4 := hmin c b hc
        rcases min_choice (u c P) (u b P) with h5 | h5
        · rwa [h5] at h4
        · rw [h5] at h4
          exact absurd h4 hb0.ne'
      refine ⟨b, le_antisymm (huv b) (key _ fun j ↦ ?_), hother⟩
      by_cases hbA : (b : ℂ) ∈ A j
      · rw [Finset.sum_eq_single_of_mem _ hbA fun c hc hcb ↦
          hother ⟨c, hAB j hc⟩ fun h4 ↦ hcb (congrArg Subtype.val h4)]
      · rw [Finset.sum_eq_zero fun c hc ↦ hother ⟨c, hAB j hc⟩ fun h4 ↦
          hbA (by rw [← h4]; exact hc)]
        exact hb0.le
  · have h1 : ∀ᵐ P, ∀ n : ℤ, v (P + n * (2 * π * Complex.I)) = v P :=
      ae_all_iff.2 fun n ↦ ae_height_periodic hv n
    have h2 : ∀ᵐ P, ∀ (b : B) (n : ℤ), u b (P + n * (2 * π * Complex.I)) = u b P :=
      ae_all_iff.2 fun b ↦ ae_all_iff.2 fun n ↦ ae_coord_periodic hu b n
    filter_upwards [h1, h2] with P hP1 hP2 n hn
    simpa only [hP1, hP2] using hn

end star

end IsExtremalSequence

-- A property that holds almost everywhere holds on a measurable `2πi`-periodic set of full measure.
theorem exists_measurableSet_periodic {p : ℂ → Prop} (hp : ∀ᵐ P : ℂ, p P) :
    ∃ G : Set ℂ, MeasurableSet G ∧ (∀ᵐ P : ℂ, P ∈ G) ∧ (∀ P ∈ G, p P) ∧
      ∀ (P : ℂ) (n : ℤ), P + n * (2 * π * Complex.I) ∈ G ↔ P ∈ G := by
  set N := toMeasurable volume {P : ℂ | ¬ p P} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hp
  have hsub : ∀ P, P ∉ N → p P := fun P hP ↦ by
    by_contra h
    exact hP (subset_toMeasurable _ _ h)
  let c : ℂ := 2 * π * Complex.I
  refine ⟨⋂ n : ℤ, (fun P : ℂ ↦ P + n * c) ⁻¹' Nᶜ, ?_, ?_, ?_, ?_⟩
  · exact MeasurableSet.iInter fun n ↦ (measurable_add_const _) hNm.compl
  · have h1 : ∀ᵐ P : ℂ, P ∈ Nᶜ := by
      rw [ae_iff]
      simpa using hN0
    have h2 : ∀ᵐ P : ℂ, ∀ n : ℤ, P + n * c ∈ Nᶜ := ae_all_iff.2 fun n ↦
      (measurePreserving_add_right volume ((n : ℂ) * c)).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with P hP
    exact mem_iInter.2 hP
  · intro P hP
    have := mem_iInter.1 hP 0
    exact hsub P (by simpa using this)
  · intro P n
    simp only [mem_iInter, mem_preimage]
    constructor
    · intro hP m
      have := hP (m - n)
      convert this using 1
      push_cast
      simp only [c]
      ring
    · intro hP m
      have := hP (n + m)
      convert this using 1
      push_cast
      simp only [c]
      ring

namespace IsExtremalSequence

variable {F : ℂ → ℂ} {ρ : ℝ} {r : ℕ → ℝ}

/-- **Functions with an extremal sequence.** Let `F` have an extremal sequence with exponent
`ρ ≥ 0`. For `b` in a countable set `B` let `d b ∈ [0, 1]` be such that `(d b - ε) * T` is at most
the proximity function of `F` to `b` for every `ε > 0` and large radii, `T` being the characteristic
function, and let the finite sums of the `d b` come arbitrarily close to `2` or exceed it. Then
`2 * ρ` is an integer `n ≥ 2`, and `n * d b` is an even integer for every `b ∈ B`. -/
theorem exists_nat_two_mul_eq (h : IsExtremalSequence F ρ r) (hρ : 0 ≤ ρ) {B : Set ℂ}
    (hB : B.Countable) {d : ℂ → ℝ} (hd0 : ∀ b ∈ B, 0 ≤ d b) (hd1 : ∀ b ∈ B, d b ≤ 1)
    (hd : ∀ b ∈ B, ∀ ε > 0, ∀ᶠ R in atTop,
      (d b - ε) * characteristic F ⊤ R ≤ proximity F (b : WithTop ℂ) R)
    (hsum : ∀ ε > 0, ∃ A : Finset ℂ, (A : Set ℂ) ⊆ B ∧ 2 - ε ≤ ∑ b ∈ A, d b) :
    ∃ n : ℕ, 2 ≤ n ∧ 2 * ρ = n ∧ ∀ b ∈ B, ∃ k : ℕ, n * d b = 2 * k := by
  have hBc : Countable B := hB.to_subtype
  let 𝓤 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝓤 : (𝓤 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  obtain ⟨v, hvm, hv⟩ := h.exists_tendsto_heightSeq h𝓤
  choose u hum hu using fun b ↦ h.exists_tendsto_coordSeq h𝓤 b
  obtain ⟨κ, hκ, hκs, hκ0, hκε, hκr, hκ1⟩ := exists_radial_kernel one_pos
  obtain ⟨M, -, hM0, -, hM, -⟩ := exists_bound_of_hasCompactSupport hκ hκs
  -- a periodic set of full measure on which all relations hold
  obtain ⟨G, hGm, hGae, hGp, hGper⟩ := exists_measurableSet_periodic
    (p := fun P ↦ (∀ n : ℤ, v (P + n * (2 * π * Complex.I)) = v P) ∧
      (∀ (b : B) (n : ℤ), u b (P + n * (2 * π * Complex.I)) = u b P) ∧
      IsStarPoint (fun b : B ↦ u b P) (v P) ∧ v P ≤ kernelMean κ v P)
    (((ae_all_iff.2 fun n ↦ ae_height_periodic hv n).and
      ((ae_all_iff.2 fun b ↦ ae_all_iff.2 fun n ↦ ae_coord_periodic hu _ n).and
        ((h.ae_isStarPoint h𝓤 hv hu hd hsum hB).and
          (h.ae_height_le_kernelMean h𝓤 hv one_pos le_rfl hκ hκs hκ0 hκε hκr hκ1)))))
  let v₁ : ℂ → ℝ := G.indicator v
  let u₁ : B → ℂ → ℝ := fun b ↦ G.indicator (u b)
  have hv₁ae : ∀ᵐ P, v₁ P = v P := hGae.mono fun P hP ↦ indicator_of_mem hP v
  have hu₁ae (b : B) : ∀ᵐ P, u₁ b P = u b P := hGae.mono fun P hP ↦ indicator_of_mem hP (u b)
  have hv₁m : Measurable v₁ := hvm.indicator hGm
  have hu₁m (b : B) : Measurable (u₁ b) := (hum b).indicator hGm
  have hv₁per (P : ℂ) (n : ℤ) : v₁ (P + n * (2 * π * Complex.I)) = v₁ P := by
    by_cases hP : P ∈ G
    · simp only [v₁]
      rw [indicator_of_mem ((hGper P n).2 hP), indicator_of_mem hP, (hGp P hP).1]
    · simp only [v₁]
      rw [indicator_of_notMem (mt (hGper P n).1 hP), indicator_of_notMem hP]
  have hu₁per (b : B) (P : ℂ) (n : ℤ) : u₁ b (P + n * (2 * π * Complex.I)) = u₁ b P := by
    by_cases hP : P ∈ G
    · simp only [u₁]
      rw [indicator_of_mem ((hGper P n).2 hP), indicator_of_mem hP, (hGp P hP).2.1]
    · simp only [u₁]
      rw [indicator_of_notMem (mt (hGper P n).1 hP), indicator_of_notMem hP]
  have hstar (P : ℂ) : IsStarPoint (fun b : B ↦ u₁ b P) (v₁ P) := by
    by_cases hP : P ∈ G
    · simp only [v₁, u₁, indicator_of_mem hP]
      exact (hGp P hP).2.2.1
    · simp only [v₁, u₁, indicator_of_notMem hP]
      exact ⟨le_rfl, .inl ⟨rfl, fun _ ↦ rfl⟩⟩
  have hv₁0 (P : ℂ) : 0 ≤ v₁ P := (hstar P).1
  have hv₁loc : LocallyIntegrable v₁ :=
    hv.integrable_limit.congr (hv₁ae.mono fun P hP ↦ hP.symm)
  -- growth
  have hgrow (P : ℂ) : v₁ P ≤ M * (3 * (2 * (8 * π * exp |ρ|))) * exp (ρ * P.re) := by
    by_cases hP : P ∈ G
    · have hexp : 0 < exp (ρ * P.re) := exp_pos _
      set Q := P + ((-stripIndex P : ℤ) : ℂ) * (2 * π * Complex.I) with hQ
      have hQG : Q ∈ G := (hGper P _).2 hP
      have hQre : Q.re = P.re := by simp [hQ]
      have hQim : Q.im ∈ Ico 0 (2 * π) := by
        have h1 : Q.im = P.im - stripIndex P * (2 * π) := by
          simp [hQ]
          ring
        rw [h1]
        exact im_sub_stripIndex_mem P
      have h1 : v₁ P = v₁ Q := (hv₁per P _).symm
      have h2 : v₁ Q = v Q := indicator_of_mem hQG v
      have h3 : kernelMean κ v Q = ∫ y, κ (y - Q) * v₁ y := by
        rw [kernelMean_eq]
        refine integral_congr_ae (hv₁ae.mono fun y hy ↦ ?_)
        simp only [hy]
      have hab : P.re - 1 ≤ P.re + 1 := by linarith
      obtain ⟨L, hL⟩ := h.exists_tendsto_charInt h𝓤 hab
      have h4 : ∫ y, κ (y - Q) * v₁ y ≤ M * ∫ y in closedBall Q 1, v₁ y := by
        have h5 : ∫ y, κ (y - Q) * v₁ y = ∫ y in closedBall Q 1, κ (y - Q) * v₁ y := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
          rw [mem_closedBall, not_le, dist_eq_norm] at hy
          rw [hκε _ hy, zero_mul]
        rw [h5, ← integral_const_mul]
        refine integral_mono ((integrable_kernel_sub_mul hκ hκs hv₁loc Q).integrableOn)
          ((integrableOn_closedBall hv₁loc Q 1).const_mul M) fun y ↦ ?_
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM _)) (hv₁0 y)
      have hbox : IntegrableOn v₁ (box (P.re - 1) (P.re + 1)) :=
        (integrableOn_closedBall hv₁loc 0 _).mono_set
          (IsGrowthSequence.box_subset_closedBall_max _ _)
      have h5 : ∫ y in closedBall Q 1, v₁ y ≤ 3 * ∫ y in box (P.re - 1) (P.re + 1), v₁ y := by
        have h6 := setIntegral_le_of_periodic (K := closedBall Q 1) (J := Finset.Icc (-1) 1)
          (a := P.re - 1) (b := P.re + 1) measurableSet_closedBall (fun y hy ↦ ?_) hv₁0 hv₁per hbox
        · simpa using h6
        · rw [mem_closedBall, dist_eq_norm] at hy
          have h7 := abs_le.1 ((Complex.abs_re_le_norm (y - Q)).trans hy)
          have h8 := abs_le.1 ((Complex.abs_im_le_norm (y - Q)).trans hy)
          rw [Complex.sub_re, hQre] at h7
          rw [Complex.sub_im] at h8
          have h2π : (0 : ℝ) < 2 * π := by positivity
          have hπ := Real.two_le_pi
          refine ⟨⟨by linarith [h7.1], by linarith [h7.2]⟩, ?_⟩
          rw [Finset.mem_Icc, stripIndex, Int.le_floor, ← Int.lt_add_one_iff, Int.floor_lt]
          push_cast
          constructor
          · rw [le_div_iff₀ h2π]
            linarith [h8.1, hQim.1]
          · rw [div_lt_iff₀ h2π]
            linarith [h8.2, hQim.2]
      have h6 : ∫ y in box (P.re - 1) (P.re + 1), v₁ y ≤ 2 * L := by
        rw [integral_congr_ae (ae_restrict_of_ae hv₁ae)]
        exact h.setIntegral_box_height_le h𝓤 hv hab hL
      have h7 := h.limit_charInt_le h𝓤 hL
      calc v₁ P = v Q := h1.trans h2
        _ ≤ kernelMean κ v Q := (hGp Q hQG).2.2.2
        _ ≤ M * (3 * (2 * (8 * π * exp |ρ| * exp (ρ * P.re)))) := by
            rw [h3]
            refine h4.trans (mul_le_mul_of_nonneg_left (h5.trans ?_) hM0)
            linarith
        _ = _ := by ring
    · simp only [v₁, indicator_of_notMem hP]
      positivity
  -- the star map on `ℝ × ℝ`
  let e := Complex.measurableEquivRealProd.symm
  have he : MeasurePreserving e := Complex.volume_preserving_equiv_real_prod.symm
  let V : ℝ × ℝ → ℝ := fun p ↦ v₁ ⟨p.1, p.2⟩
  let U : B → ℝ × ℝ → ℝ := fun b p ↦ u₁ b ⟨p.1, p.2⟩
  have hVe : V = fun p ↦ v₁ (e p) := rfl
  have hUe (b : B) : U b = fun p ↦ u₁ b (e p) := rfl
  have hkm {φ ψ : ℂ → ℝ} (hφ : ∀ᵐ P, φ P = ψ P) (κ : ℂ → ℝ) : kernelMean κ φ = kernelMean κ ψ := by
    ext c
    rw [kernelMean_eq, kernelMean_eq]
    exact integral_congr_ae (hφ.mono fun y hy ↦ by simp only [hy])
  have hshift (s θ : ℝ) : (⟨s, θ + 2 * π⟩ : ℂ) = ⟨s, θ⟩ + ((1 : ℤ) : ℂ) * (2 * π * Complex.I) := by
    apply Complex.ext <;> simp
  have hC0 : 0 ≤ M * (3 * (2 * (8 * π * exp |ρ|))) := by positivity
  have hS : IsSubharmonicStarMap U V :=
    { measurable_height := hv₁m.comp e.measurable
      measurable_coord := fun b ↦ (hu₁m b).comp e.measurable
      isStarPoint := fun p ↦ hstar _
      bounded := by
        intro S
        refine ⟨M * (3 * (2 * (8 * π * exp |ρ|))) * exp (|ρ| * S), fun s θ hs ↦ ?_⟩
        rw [abs_of_nonneg (hv₁0 _)]
        refine (hgrow _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
        calc ρ * s ≤ |ρ * s| := le_abs_self _
          _ = |ρ| * |s| := abs_mul _ _
          _ ≤ |ρ| * S := by gcongr
      periodic_height := fun s θ ↦ by
        simp only [V]
        rw [hshift, hv₁per]
      periodic_coord := fun b s θ ↦ by
        simp only [U]
        rw [hshift, hu₁per]
      subharmonic_height := by
        refine isWeaklySubharmonic_of_kernelMean fun κ hκ hκs hκ0 x t ht ↦ ?_
        rw [hkm hv₁ae]
        exact h.kernelMean_height_le h𝓤 hv hκ hκs hκ0 x ht
      subharmonic_coord := fun b ↦ by
        refine isWeaklySubharmonic_of_kernelMean (w := fun z ↦ v₁ z - 2 * u₁ b z)
          fun κ hκ hκs hκ0 x t ht ↦ ?_
        have h1 : ∀ᵐ P, v₁ P - 2 * u₁ b P = v P - 2 * u b P := by
          filter_upwards [hv₁ae, hu₁ae b] with P hP1 hP2
          rw [hP1, hP2]
        rw [hkm h1]
        exact h.kernelMean_height_sub_coord_le h𝓤 hv hu b hκ hκs hκ0 x ht }
  -- integrals over the box `[0, 1] × [0, 2π]`
  obtain ⟨L, hL⟩ := h.exists_tendsto_charInt h𝓤 zero_le_one
  have hL0 : 0 < L := by
    have h1 := h.le_limit_charInt h𝓤 le_rfl zero_le_one hL
    have : 0 < 2 * π * (1 - 0) := by positivity
    linarith
  have hsub := IsGrowthSequence.box_subset_closedBall_max 0 1
  have iv : IntegrableOn v (box 0 1) :=
    (integrableOn_closedBall hv.integrable_limit 0 _).mono_set hsub
  have iu (c : ℂ) : IntegrableOn (u c) (box 0 1) :=
    (integrableOn_closedBall (hu c).integrable_limit 0 _).mono_set hsub
  have hvint : ∫ P in box 0 1, v P = 2 * L := by
    refine le_antisymm (h.setIntegral_box_height_le h𝓤 hv zero_le_one hL) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨A, hAB, hA⟩ := hsum (ε / L) (by positivity)
    have h1 : ∑ c ∈ A, d c * L ≤ ∫ P in box 0 1, ∑ c ∈ A, u c P := by
      rw [integral_finsetSum _ fun c _ ↦ iu c]
      exact Finset.sum_le_sum fun c hc ↦
        h.le_setIntegral_box_coord h𝓤 hu zero_le_one hL (hd c (hAB hc))
    have h2 : ∫ P in box 0 1, ∑ c ∈ A, u c P ≤ ∫ P in box 0 1, v P :=
      integral_mono_ae (integrable_finsetSum _ fun c _ ↦ iu c) iv
        (ae_restrict_of_ae (h.ae_sum_coord_le_height h𝓤 hv hu A))
    rw [← Finset.sum_mul] at h1
    have h3 : (2 - ε / L) * L ≤ (∑ c ∈ A, d c) * L := mul_le_mul_of_nonneg_right hA hL0.le
    rw [sub_mul, div_mul_cancel₀ _ hL0.ne'] at h3
    linarith
  have huint (b : B) : ∫ P in box 0 1, u b P = d b * L := by
    refine le_antisymm ?_ (h.le_setIntegral_box_coord h𝓤 hu zero_le_one hL (hd b b.2))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨A, hAB, hA⟩ := hsum (ε / L) (by positivity)
    have hAB' : ((A.erase (b : ℂ) : Finset ℂ) : Set ℂ) ⊆ B := fun c hc ↦
      hAB (Finset.mem_of_mem_erase (Finset.mem_coe.1 hc))
    obtain ⟨i1, h1⟩ := h.setIntegral_box_height_sub_sum_le h𝓤 hv hu hd zero_le_one hL hAB'
    have h2 : ∫ P in box 0 1, u b P ≤ ∫ P in box 0 1, (v P - ∑ c ∈ A.erase (b : ℂ), u c P) := by
      refine integral_mono_ae (iu b) i1 (ae_restrict_of_ae ?_)
      filter_upwards [h.ae_sum_coord_le_height h𝓤 hv hu (insert (b : ℂ) (A.erase (b : ℂ)))]
        with P hP
      rw [Finset.sum_insert (Finset.notMem_erase _ _)] at hP
      linarith
    have h3 : ∑ c ∈ A, d c ≤ d b + ∑ c ∈ A.erase (b : ℂ), d c := by
      by_cases hbA : (b : ℂ) ∈ A
      · rw [Finset.add_sum_erase _ _ hbA]
      · rw [Finset.erase_eq_of_notMem hbA]
        linarith [hd0 b b.2]
    have h4 : (2 - ∑ c ∈ A.erase (b : ℂ), d c) * L ≤ (d b + ε / L) * L :=
      mul_le_mul_of_nonneg_right (by linarith) hL0.le
    rw [add_mul, div_mul_cancel₀ _ hL0.ne'] at h4
    linarith
  have hpre : e ⁻¹' box 0 1 = Icc 0 1 ×ˢ Icc 0 (2 * π) := by
    ext p
    rw [mem_preimage, mem_box]
    rfl
  have hVint : ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * π), V p = 2 * L := by
    rw [← hvint, ← integral_congr_ae (ae_restrict_of_ae hv₁ae), ← hpre, hVe]
    exact he.setIntegral_preimage_emb e.measurableEmbedding v₁ (box 0 1)
  have hUint (b : B) : ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * π), U b p = d b * L := by
    rw [← huint b, ← integral_congr_ae (ae_restrict_of_ae (hu₁ae b)), ← hpre, hUe]
    exact he.setIntegral_preimage_emb e.measurableEmbedding (u₁ b) (box 0 1)
  have hboxm : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * π)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hne : ¬ ∀ᵐ p, V p = 0 := by
    intro h0
    have h1 : ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * π), V p = 0 :=
      (setIntegral_congr_ae hboxm (h0.mono fun p hp _ ↦ hp)).trans (by simp)
    linarith
  have hlab : ∀ b, ¬ ∀ᵐ p, U b p = V p := by
    intro b h0
    have h1 : ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * π), U b p =
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * π), V p :=
      setIntegral_congr_ae hboxm (h0.mono fun p hp _ ↦ hp)
    rw [hVint, hUint] at h1
    have h2 := mul_le_mul_of_nonneg_right (hd1 b b.2) hL0.le
    linarith
  obtain ⟨n, hn2, hnρ, hk⟩ := hS.exists_nat_two_mul_eq (ρ := ρ) hρ
    (fun p ↦ hgrow ⟨p.1, p.2⟩) hne hlab
  refine ⟨n, hn2, hnρ, fun b hb ↦ ?_⟩
  obtain ⟨k, hk⟩ := hk ⟨b, hb⟩
  refine ⟨k, ?_⟩
  have h1 := hk 0 1
  rw [hVint, hUint] at h1
  have h2 : (n * d b) * L = (2 * k) * L := by linear_combination h1
  exact mul_right_cancel₀ hL0.ne' h2

end IsExtremalSequence

end ValueDistribution
