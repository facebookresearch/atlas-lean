/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Homogenization

import Mathlib.Tactic

/-!
# Hydrodynamic limit of a zero-range process in a random chemical environment

## Main result

* `hydrodynamicLimit`: for almost every environment, the empirical means of the zero-range process
  converge in probability to the means of the weak solution of the limit equation.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted

open MeasureTheory Internal
open scoped ENNReal

variable {d : ℕ}

-- A function on the torus with a continuous periodic lift is continuous.
private theorem continuous_of_torusLift {f : Torus d → ℝ} (hf : Continuous (torusLift f)) :
    Continuous f := by
  have h1 : IsOpenQuotientMap (Pi.map fun (_ : Fin d) (x : ℝ) => (x : AddCircle (1 : ℝ))) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact h1.isQuotientMap.continuous_iff.2 hf

set_option linter.unusedVariables false in
/-- **Hydrodynamic limit of a zero-range process in a slowly varying random chemical
environment.** Cells on the discrete torus `𝕋^d_N` perform symmetric nearest-neighbour
jumps at rate `N² g (η x) p^N_x` with `p^N_x = v (x / N) + q_x`, where `v` is the
slowly varying mean and `q` is a stationary ergodic mean-zero field of law `m`. Assume
that `v` is `C¹` on the torus and nonnegative; that `0 < a < b` and `a ≤ p^N_x ≤ b` for
every `N` and `x`, for `m`-almost every `q`; that `q` is uniformly bounded, `m`-almost
surely; and that `g ≥ 0` with `g n = 0 ↔ n = 0`, `|g (n + 1) - g n| ≤ g*` for some `g*`,
and `g n ≥ g₀ n` for `n ≥ 1` with some `g₀ > 0`. For initial laws `μ^N_0` with profile
`ρ₀ ∈ L^∞` such that, for `m`-almost every `q`, for some `φ > 0` and `C`, the relative
entropy `H(μ^N_0 | ν^{N,p}_φ) ≤ C N^d` and `E Σ_x η(x)² ≤ C N^d` for every `N`, the empirical
mean converges in probability to `∫ G ρ_t` for `m`-almost every environment, where
`ρ_t` is the weak solution of `∂_t ρ_t (u) = Δ Φ (u, ρ_t (u))` with `Φ` inverse to `R`:
for every `C²` test function `H` and `t ≥ 0`,
`∫ H ρ_t = ∫ H ρ₀ + ∫₀ᵗ ∫ ΔH Φ(·, ρ_s)`.

Source: S. Großkinsky, D. Marahrens and A. Stevens, "A hydrodynamic limit for
chemotaxis in a given heterogeneous environment", Vietnam J. Math. 45 (2017);
preprint arXiv:1508.03569, Theorem 2.1 with Assumption 1 (proof in Section 3),
https://arxiv.org/abs/1508.03569.

The linear-growth bound is stated for `n ≠ 0` (the source infimum is over `n ≥ 1`);
the `m`-a.e. reading of `p^N_x ∈ [a, b]`, the initial condition `ρ 0 = ρ₀`,
nonnegativity and `L^∞` bound of the density (source Lemma 3.4), the weak PDE
formulation with its initial datum, the one-sided time regularity of the evolution
and the characterization of `Φ` follow the source. -/
theorem hydrodynamicLimit
    (d : ℕ) (hd : 1 ≤ d)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (v : Torus d → ℝ)
    (hv_diff : ContDiff ℝ 1 (torusLift v))
    (hv_nonneg : ∀ u : Torus d, 0 ≤ v u)
    (m : Measure (Env d))
    (hm_prob : IsProbabilityMeasure m)
    (hm_stat : ∀ z : Fin d → ℤ, MeasurePreserving (fun q => envShift q z) m m)
    (hm_erg : IsErgodicField d m)
    (hm_mean : ∫ q, q 0 ∂m = 0)
    (hm_bdd : ∃ B : ℝ, ∀ᵐ q ∂m, ∀ z : Fin d → ℤ, |q z| ≤ B)
    (hp_bdd : ∀ᵐ q ∂m, ∀ N : ℕ, ∀ x : Site d N, chemEnv v q x ∈ Set.Icc a b)
    (g : ℕ → ℝ)
    (hg_nonneg : ∀ n : ℕ, 0 ≤ g n)
    (hg_zero : ∀ n : ℕ, g n = 0 ↔ n = 0)
    (hg_lip : ∃ gstar : ℝ, ∀ n : ℕ, |g (n + 1) - g n| ≤ gstar)
    (hg_lin : ∃ g0 : ℝ, 0 < g0 ∧ ∀ n : ℕ, n ≠ 0 → g0 ≤ g n / (n : ℝ))
    (ρ0 : Torus d → ℝ)
    (hρ0_mem : MemLp ρ0 ∞ (torusVolume d))
    (μ0 : (q : Env d) → (N : ℕ) → Measure (Config d N))
    (hμ0_prob : ∀ᵐ q ∂m, ∀ N : ℕ, IsProbabilityMeasure (μ0 q N))
    (hμ0_prof : ∀ᵐ q ∂m, ∀ G : C(Torus d, ℝ), ∀ δ : ℝ, 0 < δ →
      Filter.Tendsto
        (fun N => (μ0 q N) {η | δ ≤ |empiricalMean G η - macroMean G ρ0|})
        Filter.atTop (nhds 0))
    (hμ0_bdd : ∀ᵐ q ∂m, ∃ φ : ℝ, ∃ _ : 0 < φ, ∃ C : ℝ, ∀ N : ℕ,
      InformationTheory.klDiv (μ0 q N) (grandCan g (chemEnv v q) φ) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ d) ∧
      Integrable (fun η => ∑ x : Site d N, ((η x : ℝ)) ^ 2) (μ0 q N) ∧
      (∫ η, (∑ x : Site d N, ((η x : ℝ)) ^ 2) ∂(μ0 q N)) ≤ C * (N : ℝ) ^ d)
    (μ : (q : Env d) → (N : ℕ) → (t : ℝ) → Measure (Config d N))
    (hμ_prob : ∀ q : Env d, ∀ N : ℕ, ∀ t : ℝ, IsProbabilityMeasure (μ q N t))
    (hμ_zr : ∀ᵐ q ∂m, ∀ N : ℕ,
      IsZeroRangeEvolution g (chemEnv v q) (μ0 q N) (μ q N))
    (Φ : Torus d → ℝ → ℝ)
    (hR_mono : ∀ u : Torus d,
      StrictMonoOn (fun φ => macroDensity v m g u φ) (Set.Ici 0))
    (hΦ_inv : ∀ u : Torus d, ∀ r : ℝ, 0 ≤ r → macroDensity v m g u (Φ u r) = r)
    (hΦ_nonneg : ∀ u : Torus d, ∀ r : ℝ, 0 ≤ r → 0 ≤ Φ u r)
    (ρ : ℝ → Torus d → ℝ)
    (hρ_mem : ∀ t : ℝ, MemLp (ρ t) ∞ (torusVolume d))
    (hρ_nonneg : ∀ t : ℝ, ∀ u : Torus d, 0 ≤ ρ t u)
    (hρ_init : ∀ u : Torus d, ρ 0 u = ρ0 u)
    (hρ_joint : Measurable (fun p : ℝ × Torus d => ρ p.1 p.2))
    (hρ_flux : ∀ H : C(Torus d, ℝ), ContDiff ℝ 2 (torusLift H) →
      ∀ s : ℝ, 0 ≤ s →
        Integrable (fun u => torusLaplacian H u * Φ u (ρ s u)) (torusVolume d))
    (hρ_time : ∀ H : C(Torus d, ℝ), ContDiff ℝ 2 (torusLift H) →
      ∀ t : ℝ, 0 ≤ t → IntervalIntegrable
        (fun s => ∫ u, torusLaplacian H u * Φ u (ρ s u) ∂torusVolume d)
        volume 0 t)
    (hρ_weak : ∀ H : C(Torus d, ℝ), ContDiff ℝ 2 (torusLift H) →
      ∀ t : ℝ, 0 ≤ t →
        ∫ u, H u * ρ t u ∂torusVolume d =
          ∫ u, H u * ρ0 u ∂torusVolume d +
            ∫ s in (0)..(t),
              ∫ u, torusLaplacian H u * Φ u (ρ s u) ∂torusVolume d) :
    ∀ᵐ q ∂m, ∀ t : ℝ, 0 < t → ∀ G : C(Torus d, ℝ), ∀ δ : ℝ, 0 < δ →
      Filter.Tendsto
        (fun N => (μ q N t) {η | δ ≤ |empiricalMean G η - macroMean G (ρ t)|})
        Filter.atTop (nhds 0) := by
  obtain ⟨gs, hgs⟩ := hg_lip
  obtain ⟨g0, hg0, hglin⟩ := hg_lin
  have hg : IsRate g gs g0 := ⟨hg_nonneg, hg_zero, hgs, hg0, fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [(hg_zero 0).2 rfl]
    · exact (le_div_iff₀ (Nat.cast_pos.2 hn)).1 (hglin n hn.ne')⟩
  have hgs0 := hg.lip_pos
  have hv : Continuous v := continuous_of_torusLift hv_diff.continuous
  have hmem := ae_env_mem hv hm_stat hp_bdd
  have hb : 0 < b := ha.trans hab
  have hR : ∀ (u : Torus d) {c : ℝ}, 0 ≤ c →
      macroDensity v m g u c ∈ Set.Icc (c / (b * gs)) (c / (a * g0)) := fun u c hc =>
    macroDensity_mem hg ha hab.le hmem u hc
  have hRm : ∀ {ψ : Torus d → ℝ}, Measurable ψ → (∀ u, 0 ≤ ψ u) →
      Measurable fun u => macroDensity v m g u (ψ u) := fun hψ hψ0 =>
    measurable_macroDensity hg ha hab.le hv hmem hψ hψ0
  -- the macroscopic fugacity of the limit density
  set Ψ : ℝ → Torus d → ℝ := fun s u => Φ u (ρ s u)
  have hΨ0 : ∀ s u, 0 ≤ Ψ s u := fun s u => hΦ_nonneg u _ (hρ_nonneg s u)
  have hRΨ : ∀ s u, macroDensity v m g u (Ψ s u) = ρ s u := fun s u =>
    hΦ_inv u _ (hρ_nonneg s u)
  have hΨle : ∀ s u {c : ℝ}, 0 ≤ c → (Ψ s u ≤ c ↔ ρ s u ≤ macroDensity v m g u c) := by
    intro s u c hc
    rw [← hRΨ s u]
    exact ((hR_mono u).le_iff_le (hΨ0 s u) hc).symm
  have hsol : LimitSol d a b gs g0 ρ Ψ :=
    { measρ := hρ_joint
      measΨ := by
        refine measurable_of_Iic fun c => ?_
        rcases le_or_gt 0 c with hc | hc
        · have h1 : (fun z : ℝ × Torus d => Ψ z.1 z.2) ⁻¹' Set.Iic c =
              {z | ρ z.1 z.2 ≤ macroDensity v m g z.2 c} := by
            ext z
            exact hΨle z.1 z.2 hc
          rw [h1]
          exact measurableSet_le hρ_joint
            ((hRm (ψ := fun _ => c) measurable_const fun _ => hc).comp measurable_snd)
        · have h1 : (fun z : ℝ × Torus d => Ψ z.1 z.2) ⁻¹' Set.Iic c = ∅ := by
            ext z
            simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
            exact hc.trans_le (hΨ0 z.1 z.2)
          rw [h1]
          exact MeasurableSet.empty
      ρ_nonneg := hρ_nonneg
      Ψ_nonneg := hΨ0
      Ψ_le := fun s u => by
        have h1 := (hR u (hΨ0 s u)).1
        rw [hRΨ, div_le_iff₀ (by positivity)] at h1
        linarith
      ρ_le := fun s u => by
        have h1 := (hR u (hΨ0 s u)).2
        rwa [hRΨ] at h1
      bdd := fun s => by
        have h0 : AEStronglyMeasurable (ρ s) (torusVolume d) := (hρ_mem s).aestronglyMeasurable
        have h1 : eLpNorm (ρ s) ∞ (torusVolume d) < ∞ := (hρ_mem s).eLpNorm_lt_top
        rw [eLpNorm_exponent_top h0] at h1
        refine ⟨(eLpNormEssSup (ρ s) (torusVolume d)).toReal, ?_⟩
        filter_upwards [ae_le_eLpNormEssSup (f := ρ s) (μ := torusVolume d)] with u hu
        have h2 := ENNReal.toReal_mono h1.ne hu
        rw [toReal_eNorm] at h2
        exact (le_abs_self _).trans h2
      weak := fun k σ t ht => by
        have h1 := hρ_weak (mode k σ) (contDiff_torusLift_mode k σ) t ht
        have h2 : ∀ s, ∫ u, torusLaplacian (mode k σ) u * Φ u (ρ s u) ∂torusVolume d =
            -symb k * ∫ u, mode k σ u * Ψ s u ∂torusVolume d := by
          intro s
          rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
            simp only [torusLaplacian_mode, Ψ]; ring)
        simp only [h2] at h1
        rw [intervalIntegral.integral_const_mul] at h1
        rw [h1, show ρ 0 = ρ0 from funext hρ_init]
        ring }
  filter_upwards [hμ0_prof, hμ0_bdd, hμ_zr, hp_bdd,
    ae_tendsto_envDiff hg ha hab.le hv hv_nonneg hm_stat hm_erg hp_bdd] with q h1 h2 h3 h4 h5
  intro t ht G δ hδ
  obtain ⟨φ, hφ, C, hC⟩ := h2
  have S : Setup d g gs g0 a b φ |C| (fun N => (chemEnv v q : Site d N → ℝ)) (μ0 q) (μ q) :=
    { rate := hg
      a_pos := ha
      p_ge := fun N x => (h4 N x).1
      p_le := fun N x => (h4 N x).2
      φ_pos := hφ
      C_nonneg := abs_nonneg C
      prob := hμ_prob q
      evol := h3
      ent := fun N => (hC N).1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) }
  have hprof : ∀ G : C(Torus d, ℝ), ∀ δ : ℝ, 0 < δ → Filter.Tendsto
      (fun N => (μ0 q N) {η | δ ≤ |empiricalMean G η - macroMean G (ρ 0)|}) Filter.atTop
      (nhds 0) := by
    rw [show ρ 0 = ρ0 from funext hρ_init]
    exact h1
  refine S.hydrodynamic_limit hd hsol ht.le hprof
    (rt := fun A0 s u => min (ρ s u) (macroDensity v m g u A0)) (fun A0 hA0 => ?_) G hδ
  have hmin : ∀ s u, min (ρ s u) (macroDensity v m g u A0) =
      macroDensity v m g u (min (Ψ s u) A0) := by
    intro s u
    rcases le_total (Ψ s u) A0 with h | h
    · rw [min_eq_left h, hRΨ, min_eq_left ((hΨle s u hA0).1 h)]
    · rw [min_eq_right h, min_eq_right]
      rw [← hRΨ s u]
      exact ((hR_mono u).le_iff_le hA0 (hΨ0 s u)).2 h
  exact
    { meas := hρ_joint.min
        ((hRm (ψ := fun _ => A0) measurable_const fun _ => hA0).comp measurable_snd)
      nonneg := fun s u => by
        rw [hmin]
        exact le_trans (by have := le_min (hΨ0 s u) hA0; positivity)
          (hR u (le_min (hΨ0 s u) hA0)).1
      le := fun s u => min_le_left _ _
      le_min := fun s u => by
        rw [hmin]
        exact (hR u (le_min (hΨ0 s u) hA0)).2
      eq := fun s u h => min_eq_left ((hΨle s u hA0).1 h)
      lim := fun s h hh hhb => by
        have h6 := h5 (fun u => min (Ψ s u) A0) A0 ((hsol.meas_Ψ s).min measurable_const)
          (fun u => le_min (hΨ0 s u) hA0) (fun u => min_le_right _ _) h hh hhb
        simp only [hmin]
        exact h6 }

end WantedExt.Biology.ZeroRangeChemotaxisWanted
