/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.LogOdds
public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.SmallMoments

/-!
# Moments of the odds of an SIS solution

Let `I` be an SIS solution driven by `B` (`BM`, `Params`). On `[0, T]` its log-odds
`y = log (I / (K - I))` are at most `envU` in absolute value (`abs_logOdds_le`). This envelope has
all exponential moments and does not depend on the solution. So the odds `ẑ = e^y` have moments of
every real order, uniformly on `[0, T]` (`moments`), the integrand `σK ẑ` is Itô-approximable
(`approx`), and the transformed equation holds (`transZ_eq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B I : ℝ≥0 → Ω → ℝ} {K β b γ σ I₀ : ℝ}

omit [IsProbabilityMeasure P] in
/-- For `B` as in `BM`, each `B t` is measurable: `Adapted.measurable` for `hB.adapted`. -/
theorem BM.measurable (hB : BM P F B) (t : ℝ≥0) : Measurable (B t) :=
  hB.adapted.measurable (i := t)

/-- The envelope `|y₀| + c T + 2 σK supAbs B T` of the log-odds on `[0, T]`, `c = driftBd`. -/
noncomputable def envU (K β b γ σ I₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  |logOdds K I₀| + driftBd K β b γ σ * T + 2 * (σ * K * supAbs B T ω)

theorem envU_nonneg (hp : Params K β b γ σ I₀) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    0 ≤ envU K β b γ σ I₀ B T ω := by
  have h1 := driftBd_pos hp
  have h2 := hp.K_pos
  have h3 := hp.σ_pos
  have h4 := supAbs_nonneg B T ω
  unfold envU
  positivity

omit [IsProbabilityMeasure P] in
/-- For `B` as in `BM` and `T > 0`, all exponential moments of the envelope are finite. -/
private theorem integrable_exp_envU (hB : BM P F B) (K β b γ σ I₀ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (l : ℝ) :
    Integrable (fun ω ↦ Real.exp (l * envU K β b γ σ I₀ B T ω)) P := by
  have h := (integrable_exp_supAbs hB.brownian hB.measurable hB.cont (2 * l * (σ * K)) hT).const_mul
    (Real.exp (l * (|logOdds K I₀| + driftBd K β b γ σ * T)))
  refine h.congr (Eventually.of_forall fun ω ↦ ?_)
  simp only [envU]
  rw [← Real.exp_add]
  congr 1
  ring

omit [IsProbabilityMeasure P] in
theorem allMoments_exp_envU (hB : BM P F B) (K β b γ σ I₀ : ℝ) {T : ℝ≥0} (hT : 0 < T) (l : ℝ) :
    AllMoments (fun ω ↦ Real.exp (l * envU K β b γ σ I₀ B T ω)) P :=
  allMoments_exp (integrable_exp_envU hB K β b γ σ I₀ hT) l

/-- For the log-odds `y` of an SIS solution driven by `B` as in `BM`, with parameters as in
`Params`, almost surely `|y_t|` is at most the envelope `envU` for all `t ≤ T`. -/
theorem abs_logOdds_le (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, |logOdds K (I t ω)| ≤ envU K β b γ σ I₀ B T ω := by
  filter_upwards [logOdds_eq hB hp hI, hI.mem_Ioo] with ω h1 h2 t ht
  have hσK : 0 ≤ σ * K := (mul_pos hp.σ_pos hp.K_pos).le
  refine path_envelope hp (y := fun t ↦ logOdds K (I t ω)) (w := fun t ↦ B t ω)
    (continuous_logOdds_path (hI.continuous ω) h2) h1 (fun s hs ↦ ?_) ht
  rw [abs_mul, abs_of_nonneg hσK]
  exact mul_le_mul_of_nonneg_left (abs_le_supAbs (hB.cont ω) hs) hσK

private theorem measurable_transZ (hI : IsSISSolution P F B K β b γ σ I₀ I) (t : ℝ≥0) :
    Measurable (transZ K I t) := by
  have h : Measurable (I t) := (hI.adapted t).mono (F.le t) le_rfl
  exact h.div (h.const_sub K)

/-- **Moments of the odds.** Let `ẑ` be the odds of an SIS solution driven by `B` as in `BM`, with
parameters as in `Params`. For `T > 0` and every real `p` there is `M` such that `ẑ_t^p` is
integrable with `E ẑ_t^p ≤ M` for all `t ≤ T`. -/
theorem moments (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) {T : ℝ} (hT : 0 < T) (p : ℝ) :
    ∃ M : ℝ, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      Integrable (fun ω => (transZ K I t ω) ^ p) P ∧ ∫ ω, (transZ K I t ω) ^ p ∂P ≤ M := by
  set T' : ℝ≥0 := ⟨T, hT.le⟩ with hT'
  have hT0 : 0 < T' := hT
  have hU := integrable_exp_envU hB K β b γ σ I₀ hT0 |p|
  refine ⟨∫ ω, Real.exp (|p| * envU K β b γ σ I₀ B T' ω) ∂P, fun t ht ↦ ?_⟩
  have ht' : t ≤ T' := ht
  have hle : ∀ᵐ ω ∂P, 0 ≤ transZ K I t ω ^ p ∧
      transZ K I t ω ^ p ≤ Real.exp (|p| * envU K β b γ σ I₀ B T' ω) := by
    filter_upwards [abs_logOdds_le hB hp hI T', hI.mem_Ioo] with ω h1 h2
    have h3 : transZ K I t ω = Real.exp (logOdds K (I t ω)) := (exp_logOdds (h2 t)).symm
    rw [h3, ← Real.exp_mul]
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 ?_⟩
    calc logOdds K (I t ω) * p ≤ |logOdds K (I t ω) * p| := le_abs_self _
      _ = |p| * |logOdds K (I t ω)| := by rw [abs_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1 t ht') (abs_nonneg p)
  have hint : Integrable (fun ω => (transZ K I t ω) ^ p) P := by
    refine hU.mono' ((measurable_transZ hI t).pow_const p).aestronglyMeasurable ?_
    filter_upwards [hle] with ω hω
    rw [Real.norm_of_nonneg hω.1]
    exact hω.2
  exact ⟨hint, integral_mono_ae hint hU (hle.mono fun ω hω ↦ hω.2)⟩

/-- The integrand `σK ẑ` has finite energy. -/
private theorem energy_transZ (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) (t : ℝ≥0) :
    ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖σ * K * transZ K I u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
  have hσK : 0 < σ * K := mul_pos hp.σ_pos hp.K_pos
  have hT0 : 0 < t + 1 := by positivity
  have hU := (integrable_exp_envU hB K β b γ σ I₀ hT0 2).const_mul ((σ * K) ^ 2)
  have hle : ∀ᵐ ω ∂P, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖σ * K * transZ K I u.toNNReal ω‖ₑ ^ 2) ≤
      ENNReal.ofReal ((σ * K) ^ 2 * Real.exp (2 * envU K β b γ σ I₀ B (t + 1) ω)) *
        ENNReal.ofReal t := by
    filter_upwards [abs_logOdds_le hB hp hI (t + 1), hI.mem_Ioo] with ω h1 h2
    calc _ ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) t,
          ENNReal.ofReal ((σ * K) ^ 2 * Real.exp (2 * envU K β b γ σ I₀ B (t + 1) ω)) := by
          refine setLIntegral_mono measurable_const fun u hu ↦ ?_
          have hu' : u.toNNReal ≤ t + 1 :=
            (Real.toNNReal_le_iff_le_coe.2 hu.2).trans (le_add_of_nonneg_right zero_le_one)
          have h3 : transZ K I u.toNNReal ω = Real.exp (logOdds K (I u.toNNReal ω)) :=
            (exp_logOdds (h2 _)).symm
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow, h3,
            ← Real.exp_nat_mul]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 ?_) (by positivity))
          have h4 := (le_abs_self _).trans (h1 _ hu')
          push_cast
          linarith
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top hU.lintegral_lt_top.ne ENNReal.ofReal_ne_top

/-- For an SIS solution driven by `B` as in `BM`, with parameters as in `Params`, the diffusion
integrand `σK ẑ` of the transformed equation is Itô-approximable at every time. -/
theorem approx (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) (t : ℝ≥0) :
    IsItoApproximable P F (fun u ω => σ * K * transZ K I u ω) t :=
  isItoApproximable_of_isProgressive (isProgressive_odds hI) t (energy_transZ hB hp hI t)

/-- The odds `ẑ` of an SIS solution driven by `B` as in `BM`, with parameters as in `Params`, solve
the transformed equation `dẑ = F̂(ẑ) dt + σK ẑ dB`: at every time, almost surely. -/
theorem transZ_eq (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, transZ K I t ω = I₀ / (K - I₀)
      + (∫ u in (0 : ℝ)..t, sisFhat K β b γ σ (transZ K I u.toNNReal ω))
      + itoIntegral P F B (fun u ω => σ * K * transZ K I u ω) t ω :=
  transZ_eq_of_energy hB hp hI t (energy_transZ hB hp hI t)

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
