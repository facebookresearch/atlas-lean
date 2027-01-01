/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.Envelope
public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.ItoSIS

/-!
# The log-odds and the odds of an SIS solution

Itô's formula `ito_sis` for the two transformations of an SIS solution `I` driven by `B` (`BM`,
`Params`).

* `logOdds_eq`: the log-odds `y = log (I / (K - I))` solve `dy = g(y) dt + σK dB` with the
  additive noise `σK dB` and the drift `g = logDrift`, almost surely for all times at once.
* `transZ_eq_of_energy`: the odds `ẑ = I / (K - I)` solve `dẑ = F̂(ẑ) dt + σK ẑ dB`, once the
  integrand `σK ẑ` has finite energy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B I : ℝ≥0 → Ω → ℝ} {K β b γ σ I₀ : ℝ}

/-! ### Elementary facts on the odds and the log-odds -/

theorem exp_logOdds {x : ℝ} (hx : x ∈ Set.Ioo 0 K) : Real.exp (logOdds K x) = x / (K - x) :=
  Real.exp_log (div_pos hx.1 (sub_pos.2 hx.2))

private theorem hasDerivAt_const_sub_id (K x : ℝ) : HasDerivAt (fun x ↦ K - x) (-1) x := by
  simpa using (hasDerivAt_id x).const_sub K

private theorem hasDerivAt_odds {x : ℝ} (hx : x ∈ Set.Ioo 0 K) :
    HasDerivAt (fun x ↦ x / (K - x)) (K / (K - x) ^ 2) x := by
  have hK : K - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h : HasDerivAt (fun x ↦ x / (K - x)) ((1 * (K - x) - x * (-1)) / (K - x) ^ 2) x :=
    (hasDerivAt_id' x).div (hasDerivAt_const_sub_id K x) hK
  convert h using 1
  ring

private theorem hasDerivAt_logOdds {x : ℝ} (hx : x ∈ Set.Ioo 0 K) :
    HasDerivAt (logOdds K) (K / (x * (K - x))) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hK : K - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h := (hasDerivAt_odds hx).log (div_pos hx.1 (sub_pos.2 hx.2)).ne'
  have he : K / (x * (K - x)) = K / (K - x) ^ 2 / (x / (K - x)) := by field_simp
  rw [he]
  exact h

private theorem hasDerivAt_logOdds_deriv {x : ℝ} (hx : x ∈ Set.Ioo 0 K) :
    HasDerivAt (fun x ↦ K / (x * (K - x))) (1 / (K - x) ^ 2 - 1 / x ^ 2) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hK : K - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h : HasDerivAt (fun x ↦ K / (x * (K - x)))
      ((0 * (x * (K - x)) - K * (1 * (K - x) + x * (-1))) / (x * (K - x)) ^ 2) x :=
    (hasDerivAt_const x K).div ((hasDerivAt_id' x).mul (hasDerivAt_const_sub_id K x))
      (mul_ne_zero hx0 hK)
  convert h using 1
  field_simp
  ring

private theorem hasDerivAt_odds_deriv {x : ℝ} (hx : x ∈ Set.Ioo 0 K) :
    HasDerivAt (fun x ↦ K / (K - x) ^ 2) (2 * K / (K - x) ^ 3) x := by
  have hK : K - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h2 : HasDerivAt (fun x ↦ (K - x) ^ 2) (2 * (K - x) * (-1)) x :=
    ((hasDerivAt_const_sub_id K x).pow 2).congr_deriv (by norm_num)
  have h : HasDerivAt (fun x ↦ K / (K - x) ^ 2)
      ((0 * (K - x) ^ 2 - K * (2 * (K - x) * (-1))) / ((K - x) ^ 2) ^ 2) x :=
    (hasDerivAt_const x K).div h2 (pow_ne_zero 2 hK)
  convert h using 1
  field_simp
  ring

/-- The projection onto `[c, d]` fixes `x` or sends it to the end point it lies beyond. -/
private theorem projIcc_cases {c d : ℝ} (hcd : c ≤ d) (x : ℝ) :
    (Set.projIcc c d hcd x : ℝ) = x ∨ (x < c ∧ (Set.projIcc c d hcd x : ℝ) = c) ∨
      (d < x ∧ (Set.projIcc c d hcd x : ℝ) = d) := by
  rcases lt_or_ge x c with h | h
  · exact Or.inr (Or.inl ⟨h, congrArg Subtype.val (Set.projIcc_of_le_left hcd h.le)⟩)
  rcases le_or_gt x d with h' | h'
  · exact Or.inl (congrArg Subtype.val (Set.projIcc_of_mem hcd ⟨h, h'⟩))
  · exact Or.inr (Or.inr ⟨h', congrArg Subtype.val (Set.projIcc_of_right_le hcd h'.le)⟩)

/-! ### The log-odds equation -/

/-- The log-odds of a continuous path in `(0, K)` are continuous. -/
theorem continuous_logOdds_path {ω : Ω} (hc : Continuous fun t ↦ I t ω)
    (hm : ∀ t, I t ω ∈ Set.Ioo 0 K) : Continuous fun t ↦ logOdds K (I t ω) :=
  continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_logOdds (hm t)).continuousAt.comp (f := fun t ↦ I t ω) hc.continuousAt

/-- The log-odds equation at a fixed time. -/
private theorem logOdds_eq_at (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, logOdds K (I t ω) = logOdds K I₀ +
      (∫ u in (0 : ℝ)..t, logDrift K β b γ σ (logOdds K (I u.toNNReal ω))) + σ * K * B t ω := by
  have hK := hp.K_pos
  have hσ := hp.σ_pos
  have hpre := hB.brownian.toIsPreBrownianReal
  have hσK : 0 < σ * K := mul_pos hσ hK
  have hito := ito_sis hB hp hI (f := logOdds K) (f1 := fun x ↦ K / (x * (K - x)))
    (f2 := fun x ↦ 1 / (K - x) ^ 2 - 1 / x ^ 2) (H := fun _ _ ↦ σ * K) (L := 2)
    (fun x hx ↦ hasDerivAt_logOdds hx) (fun x hx ↦ hasDerivAt_logOdds_deriv hx)
    (ContinuousOn.sub
      (ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
        fun x hx ↦ pow_ne_zero 2 (sub_pos.2 hx.2).ne')
      (ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
        fun x hx ↦ pow_ne_zero 2 hx.1.ne'))
    (isProgressive_const F (σ * K))
    (by
      filter_upwards [hI.mem_Ioo] with ω hω u
      have h1 : I u ω ≠ 0 := (hω u).1.ne'
      have h2 : K - I u ω ≠ 0 := (sub_pos.2 (hω u).2).ne'
      simp only [sisDiff]
      field_simp)
    (by norm_num)
    (by
      intro c d hcd x hc hc3 hd3 hdK hx
      have hKx : 0 < K - x := sub_pos.2 hx.2
      have hself : K / (x * (K - x)) * sisDiff K σ x = σ * K := by
        have h1 : x ≠ 0 := hx.1.ne'
        have h2 : K - x ≠ 0 := hKx.ne'
        simp only [sisDiff]
        field_simp
      rw [hself, abs_of_pos hσK]
      rcases projIcc_cases hcd x with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h, hself, abs_of_pos hσK]
        linarith
      · rw [h']
        have hKc : 0 < K - c := by linarith
        have hD : 0 ≤ sisDiff K σ x := by
          rw [sisDiff]
          exact mul_nonneg (mul_nonneg hσ.le hKx.le) hx.1.le
        rw [abs_of_nonneg (mul_nonneg (by positivity) hD)]
        have h1 : sisDiff K σ x ≤ σ * K * c := by
          rw [sisDiff]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hx.1]) hσ.le) h.le hx.1.le
            hσK.le
        calc K / (c * (K - c)) * sisDiff K σ x ≤ K / (c * (K - c)) * (σ * K * c) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = σ * K * (K / (K - c)) := by field_simp
          _ ≤ σ * K * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ hσK.le
              rw [div_le_iff₀ hKc]
              linarith
          _ ≤ 2 * (1 + σ * K) := by linarith
      · rw [h']
        have hKd : 0 < K - d := by linarith
        have hd0 : 0 < d := by linarith
        have hD : 0 ≤ sisDiff K σ x := by
          rw [sisDiff]
          exact mul_nonneg (mul_nonneg hσ.le hKx.le) hx.1.le
        rw [abs_of_nonneg (mul_nonneg (by positivity) hD)]
        have h1 : sisDiff K σ x ≤ σ * (K - d) * K := by
          rw [sisDiff]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hσ.le) hx.2.le hx.1.le
            (mul_nonneg hσ.le hKd.le)
        calc K / (d * (K - d)) * sisDiff K σ x ≤ K / (d * (K - d)) * (σ * (K - d) * K) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = σ * K * (K / d) := by field_simp
          _ ≤ σ * K * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ hσK.le
              rw [div_le_iff₀ hd0]
              linarith
          _ ≤ 2 * (1 + σ * K) := by linarith)
    t (energy_ne_top_of_bounded (C := |σ * K|) (fun _ _ ↦ le_rfl) t)
  have hconst := itoIntegral_deterministic_eq hB.brownian hB.adapted hB.indep
    (contDiff_const (c := σ * K)) t
  simp only [deriv_const, zero_mul, intervalIntegral.integral_zero, sub_zero] at hconst
  filter_upwards [hito, hconst, hpre.eval_zero_ae_eq_zero, hI.mem_Ioo] with ω h1 h2 h3 h4
  rw [h2, h3] at h1
  have hdrift : ∫ s in (0 : ℝ)..t,
      (K / (I s.toNNReal ω * (K - I s.toNNReal ω)) * sisDrift K β b γ (I s.toNNReal ω) +
        1 / 2 * (1 / (K - I s.toNNReal ω) ^ 2 - 1 / I s.toNNReal ω ^ 2) *
          sisDiff K σ (I s.toNNReal ω) ^ 2) =
      ∫ u in (0 : ℝ)..t, logDrift K β b γ σ (logOdds K (I u.toNNReal ω)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hx := h4 s.toNNReal
    have h5 : I s.toNNReal ω ≠ 0 := hx.1.ne'
    have h6 : K - I s.toNNReal ω ≠ 0 := (sub_pos.2 hx.2).ne'
    have h7 : 1 + I s.toNNReal ω / (K - I s.toNNReal ω) = K / (K - I s.toNNReal ω) := by
      field_simp
      ring
    simp only [logDrift, exp_logOdds hx, sisPhi, sisDrift, sisDiff, sisEta, h7]
    field_simp
    ring
  rw [hdrift] at h1
  linarith

/-- **The log-odds of an SIS solution** driven by `B` as in `BM`, with parameters as in `Params`,
solve `dy = g(y) dt + σK dB`, `g = logDrift`, with additive noise, almost surely for all times at
once. -/
theorem logOdds_eq (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, logOdds K (I t ω) = logOdds K I₀ +
      (∫ u in (0 : ℝ)..t, logDrift K β b γ σ (logOdds K (I u.toNNReal ω))) + σ * K * B t ω := by
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hall := (ae_ball_iff hs).2 fun t _ ↦ logOdds_eq_at hB hp hI t
  filter_upwards [hall, hI.mem_Ioo] with ω h1 h2
  have hyc : Continuous fun t ↦ logOdds K (I t ω) :=
    continuous_logOdds_path (hI.continuous ω) h2
  have hint : Continuous fun u : ℝ ↦ logDrift K β b γ σ (logOdds K (I u.toNNReal ω)) :=
    (continuous_logDrift K β b γ σ).comp (hyc.comp continuous_real_toNNReal)
  have hprim : Continuous fun t : ℝ≥0 ↦
      ∫ u in (0 : ℝ)..t, logDrift K β b γ σ (logOdds K (I u.toNNReal ω)) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hint.intervalIntegrable a b) 0).comp
      NNReal.continuous_coe
  have heq := Continuous.ext_on hsd hyc
    ((continuous_const.add hprim).add (continuous_const.mul (hB.cont ω))) h1
  exact fun t ↦ congrFun heq t

/-! ### The equation of the odds -/

/-- For an SIS solution, the integrand `σK ẑ` is progressive. -/
theorem isProgressive_odds (hI : IsSISSolution P F B K β b γ σ I₀ I) :
    IsProgressive F fun u ω ↦ σ * K * transZ K I u ω :=
  isProgressive_comp (isProgressive_of_continuous hI.adapted hI.continuous)
    (φ := fun x ↦ σ * K * (x / (K - x))) (by fun_prop)

/-- **The transformed equation** `dẑ = F̂(ẑ) dt + σK ẑ dB` of the odds of an SIS solution driven by
`B` as in `BM`, with parameters as in `Params`. It holds almost surely at each time `t` for which
the integrand `σK ẑ` has finite energy on `(0, t]`. -/
theorem transZ_eq_of_energy (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) (t : ℝ≥0)
    (hE : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖σ * K * transZ K I u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, transZ K I t ω = I₀ / (K - I₀)
      + (∫ u in (0 : ℝ)..t, sisFhat K β b γ σ (transZ K I u.toNNReal ω))
      + itoIntegral P F B (fun u ω => σ * K * transZ K I u ω) t ω := by
  have hK := hp.K_pos
  have hσ := hp.σ_pos
  have hσK : 0 < σ * K := mul_pos hσ hK
  have hito := ito_sis hB hp hI (f := fun x ↦ x / (K - x)) (f1 := fun x ↦ K / (K - x) ^ 2)
    (f2 := fun x ↦ 2 * K / (K - x) ^ 3) (H := fun u ω ↦ σ * K * transZ K I u ω) (L := 1 + σ * K)
    (fun x hx ↦ hasDerivAt_odds hx) (fun x hx ↦ hasDerivAt_odds_deriv hx)
    (ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ pow_ne_zero 3 (sub_pos.2 hx.2).ne')
    (isProgressive_odds hI)
    (by
      filter_upwards [hI.mem_Ioo] with ω hω u
      have h2 : K - I u ω ≠ 0 := (sub_pos.2 (hω u).2).ne'
      simp only [sisDiff, transZ]
      field_simp)
    (by linarith)
    (by
      intro c d hcd x hc hc3 hd3 hdK hx
      have hKx : 0 < K - x := sub_pos.2 hx.2
      have hD : 0 ≤ sisDiff K σ x := by
        rw [sisDiff]
        exact mul_nonneg (mul_nonneg hσ.le hKx.le) hx.1.le
      have hH : 0 ≤ K / (K - x) ^ 2 * sisDiff K σ x := mul_nonneg (by positivity) hD
      rw [abs_of_nonneg hH]
      rcases projIcc_cases hcd x with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h, abs_of_nonneg hH]
        nlinarith
      · rw [h']
        have hKc : 0 < K - c := by linarith
        rw [abs_of_nonneg (mul_nonneg (by positivity) hD)]
        have h1 : sisDiff K σ x ≤ σ * K * (K / 3) := by
          rw [sisDiff]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hx.1]) hσ.le)
            (h.le.trans hc3) hx.1.le hσK.le
        have h2 : K / (K - c) ^ 2 ≤ 3 / K := by
          rw [div_le_div_iff₀ (by positivity) hK]
          nlinarith [sq_nonneg (K - c - 2 * K / 3)]
        calc K / (K - c) ^ 2 * sisDiff K σ x ≤ 3 / K * (σ * K * (K / 3)) :=
              mul_le_mul h2 h1 hD (by positivity)
          _ = σ * K := by field_simp
          _ ≤ (1 + σ * K) * (1 + K / (K - x) ^ 2 * sisDiff K σ x) := by nlinarith
      · rw [h']
        have hKd : 0 < K - d := by linarith
        rw [abs_of_nonneg (mul_nonneg (by positivity) hD)]
        have h2 : K / (K - d) ^ 2 ≤ K / (K - x) ^ 2 :=
          div_le_div_of_nonneg_left hK.le (by positivity)
            (pow_le_pow_left₀ hKx.le (by linarith) 2)
        have h3 := mul_le_mul_of_nonneg_right h2 hD
        nlinarith)
    t hE
  filter_upwards [hito, hI.mem_Ioo] with ω h1 h4
  have hdrift : ∫ s in (0 : ℝ)..t,
      (K / (K - I s.toNNReal ω) ^ 2 * sisDrift K β b γ (I s.toNNReal ω) +
        1 / 2 * (2 * K / (K - I s.toNNReal ω) ^ 3) * sisDiff K σ (I s.toNNReal ω) ^ 2) =
      ∫ u in (0 : ℝ)..t, sisFhat K β b γ σ (transZ K I u.toNNReal ω) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hx := h4 s.toNNReal
    have h6 : K - I s.toNNReal ω ≠ 0 := (sub_pos.2 hx.2).ne'
    have h7 : 1 + I s.toNNReal ω / (K - I s.toNNReal ω) = K / (K - I s.toNNReal ω) := by
      field_simp
      ring
    simp only [sisFhat, transZ, sisPhi, sisDrift, sisDiff, sisEta, h7]
    field_simp
    ring
  rw [hdrift] at h1
  simp only [transZ] at h1 ⊢
  linarith

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
