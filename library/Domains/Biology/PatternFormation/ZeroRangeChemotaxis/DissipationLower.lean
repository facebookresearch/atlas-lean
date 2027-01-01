/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.EnergySum

import Mathlib.Tactic

/-!
# Asymptotic nonnegativity of the dissipation

The time integral of the dissipation of the Fejér-weighted energy is asymptotically nonnegative,
first as the lattice is refined and then as the number of frequencies grows.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus InformationTheory
open scoped ENNReal Real

variable {d K : ℕ}

/-- Functions `r` of time and space, jointly measurable, with `0 ≤ r ≤ ρ`, `r ≤ min Ψ A0 / (a g0)`
and `r = ρ` where `Ψ ≤ A0`, such that at each time `envDiff` at the fugacity `min Ψ A0` and the
density `r` tends to `0` along the lattices, against every bounded measurable function. -/
structure Homog (d : ℕ) (g : ℕ → ℝ) (a g0 : ℝ) (p : (N : ℕ) → Site d N → ℝ)
    (ρ Ψ : ℝ → Torus d → ℝ) (A0 : ℝ) (r : ℝ → Torus d → ℝ) : Prop where
  /-- The function `r` is jointly measurable in time and space. -/
  meas : Measurable fun z : ℝ × Torus d => r z.1 z.2
  /-- The function `r` is nonnegative. -/
  nonneg : ∀ s u, 0 ≤ r s u
  /-- The function `r` is at most `ρ`. -/
  le : ∀ s u, r s u ≤ ρ s u
  /-- The function `r` is at most `min Ψ A0 / (a * g0)`. -/
  le_min : ∀ s u, r s u ≤ min (Ψ s u) A0 / (a * g0)
  /-- The function `r` equals `ρ` where `Ψ ≤ A0`. -/
  eq : ∀ s u, Ψ s u ≤ A0 → r s u = ρ s u
  /-- At each time, `envDiff` tends to `0` against every bounded measurable function. -/
  lim : ∀ (s : ℝ) (h : Torus d → ℝ), Measurable h → (∃ C, ∀ u, |h u| ≤ C) →
    Tendsto (fun n : ℕ => envDiff g (p (n + 1)) (fun u => min (Ψ s u) A0) (r s) h) atTop (𝓝 0)

private theorem cellOsc_eq (d K N : ℕ) :
    cellOsc d K N = (fejerSum d K fun k _ => ∑ i, 2 * π * |(k i : ℝ)|) / N := by
  simp only [cellOsc, fejerSum, ← Finset.sum_div, mul_div_assoc']

private theorem tendsto_cellOsc (d K : ℕ) :
    Tendsto (fun n : ℕ => cellOsc d K (n + 1)) atTop (𝓝 0) := by
  simp only [cellOsc_eq]
  exact (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)

namespace Setup

variable {g : ℕ → ℝ} {gs g0 a b φ0 C0 : ℝ} {p : (N : ℕ) → Site d N → ℝ}
  {μ0 : (N : ℕ) → Measure (Config d N)} {μ : (N : ℕ) → ℝ → Measure (Config d N)}
  {ρ Ψ : ℝ → Torus d → ℝ}

-- Lower bound for the dissipation at a fixed time, on a fixed lattice.
private theorem dissipation_ge (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (h : LimitSol d a b gs g0 ρ Ψ)
    {L n Q : ℕ}
    (hQ : L * (n + 1) ^ d = Q + 1) (hK : 0 < K) {A A0 κ D ε' : ℝ} (hA : 0 < A) (hA0 : 0 ≤ A0)
    (hA0A : A0 ≤ A) (hκ : 0 < κ) {r : ℝ → Torus d → ℝ} (hr : Homog d g a g0 p ρ Ψ A0 r) {s : ℝ}
    (hLE : ∀ B : Site d (n + 1) → ℝ → ℝ, (∀ x, IsTest (2 * A) (2 * A + 3) (B x)) →
      |secAvg (mass (μ (n + 1) s)) (Q + 1) (fun η => ∑ x, ((η x : ℝ) -
          siteMean g (fluxAvg K g (p (n + 1)) η (siteEmbed x) / p (n + 1) x)) *
          B x (fluxAvg K g (p (n + 1)) η (siteEmbed x)))| ≤
        D * exchError K g (p (n + 1)) (mass (μ (n + 1) s)) Q b gs + ε' * ((n + 1 : ℕ) : ℝ) ^ d) :
    -(D * exchError K g (p (n + 1)) (mass (μ (n + 1) s)) Q b gs / ((n + 1 : ℕ) : ℝ) ^ d + ε') -
      (1 / (a * g0) * κ + 2 * (A0 / (a * g0)) / A) *
        sectorMean μ L n s (fun η => ∫ u, fluxAvg K g (p (n + 1)) η u ^ 2 ∂torusVolume d) -
      (1 / (a * g0) / κ * ∫ u, (if A0 < Ψ s u then Ψ s u else 0) ^ 2 ∂torusVolume d +
        (2 * A / (a * g0) + A0 / (a * g0)) *
          ∫ u, |smooth K (fun u => min (Ψ s u) A0) u - min (Ψ s u) A0| ∂torusVolume d +
        (2 * (A0 / (a * g0)) / A * (b * gs * L * cellOsc d K (n + 1)) ^ 2 +
          2 * A / (a * g0) * (A0 * cellOsc d K (n + 1)) +
          A0 / (a * g0) * (b * gs * L * cellOsc d K (n + 1))) +
        (b * gs * L * fejerSum d K (fun k σ =>
          |envDiff g (p (n + 1)) (fun u => min (Ψ s u) A0) (r s) (mode k σ)|) +
          |envDiff g (p (n + 1)) (fun u => min (Ψ s u) A0) (r s) fun u => min (Ψ s u) A0|)) ≤
      dissipation g p μ ρ Ψ L K n s := by
  have hprob := S.prob (n + 1)
  have hg0 := S.rate.slope_pos
  have ha := S.a_pos
  have hbg := S.bgs_nonneg
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ d := by positivity
  have hosc := cellOsc_nonneg (d := d) (K := K) (N := n + 1)
  obtain ⟨CΨ, hCΨ⟩ := h.bddΨ hbg s
  have hQL : ((L * (n + 1) ^ d : ℕ) : ℝ) ≤ (L : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d := by
    push_cast; exact le_rfl
  set c := 1 / (a * g0) * κ + 2 * (A0 / (a * g0)) / A
  set Rest : ℝ := 1 / (a * g0) / κ * ∫ u, (if A0 < Ψ s u then Ψ s u else 0) ^ 2 ∂torusVolume d +
        (2 * A / (a * g0) + A0 / (a * g0)) *
          ∫ u, |smooth K (fun u => min (Ψ s u) A0) u - min (Ψ s u) A0| ∂torusVolume d +
        (2 * (A0 / (a * g0)) / A * (b * gs * L * cellOsc d K (n + 1)) ^ 2 +
          2 * A / (a * g0) * (A0 * cellOsc d K (n + 1)) +
          A0 / (a * g0) * (b * gs * L * cellOsc d K (n + 1))) +
        (b * gs * L * fejerSum d K (fun k σ =>
          |envDiff g (p (n + 1)) (fun u => min (Ψ s u) A0) (r s) (mode k σ)|) +
          |envDiff g (p (n + 1)) (fun u => min (Ψ s u) A0) (r s) fun u => min (Ψ s u) A0|)
  have hRest : 0 ≤ Rest := by
    have h1 : 0 ≤ ∫ u, (if A0 < Ψ s u then Ψ s u else 0) ^ 2 ∂torusVolume d :=
      integral_nonneg fun _ => sq_nonneg _
    have h2 : 0 ≤ ∫ u, |smooth K (fun u => min (Ψ s u) A0) u - min (Ψ s u) A0| ∂torusVolume d :=
      integral_nonneg fun _ => abs_nonneg _
    have h3 : 0 ≤ fejerSum d K (fun k σ =>
        |envDiff g (p (n + 1)) (fun u => min (Ψ s u) A0) (r s) (mode k σ)|) :=
      fejerSum_nonneg fun _ _ => abs_nonneg _
    positivity
  set B : Site d (n + 1) → ℝ → ℝ := fun x φ =>
    (φ - smooth K (fun u => min (Ψ s u) A0) (siteEmbed x)) * cutoff A φ
  have hB : ∀ x, IsTest (2 * A) (2 * A + 3) (B x) := fun x =>
    isTest_cutoff hA (smooth_nonneg K (fun u => le_min (h.Ψ_nonneg s u) hA0) _)
      ((smooth_le hK (h.int_min hA0 s) (fun u => min_le_right _ _) _).trans hA0A)
  have hLE' := hLE B hB
  rw [← hQ] at hLE'
  have hJ : dissipation g p μ ρ Ψ L K n s = sectorMean μ L n s fun η => fejerSum d K fun k σ =>
      (densityMode k σ η - ∫ u, mode k σ u * ρ s u ∂torusVolume d) *
        (fluxMode g (p (n + 1)) k σ η - ∫ u, mode k σ u * Ψ s u ∂torusVolume d) :=
    (sectorMean_fejerSum μ L n s _).symm
  rw [hJ]
  have hconf : sectorMean μ L n s (fun η => (∑ x, ((η x : ℝ) -
        siteMean g (fluxAvg K g (p (n + 1)) η (siteEmbed x) / p (n + 1) x)) *
        B x (fluxAvg K g (p (n + 1)) η (siteEmbed x))) / ((n + 1 : ℕ) : ℝ) ^ d -
        c * ∫ u, fluxAvg K g (p (n + 1)) η u ^ 2 ∂torusVolume d - Rest) ≤
      sectorMean μ L n s fun η => fejerSum d K fun k σ =>
      (densityMode k σ η - ∫ u, mode k σ u * ρ s u ∂torusVolume d) *
        (fluxMode g (p (n + 1)) k σ η - ∫ u, mode k σ u * Ψ s u ∂torusVolume d) :=
    secAvg_mono (mass_nonneg _) fun η hη =>
      config_lower S.rate ha (S.p_ge (n + 1)) (S.p_le (n + 1)) hK hQL hA hA0 hA0A hκ (h.meas_Ψ s)
        (h.Ψ_nonneg s) hCΨ (h.meas_ρ s) (h.ρ_le s) (hr.meas.comp measurable_prodMk_left)
        (hr.nonneg s) (hr.le s) (hr.le_min s) (hr.eq s) hη
  refine le_trans ?_ hconf
  have e1 : sectorMean μ L n s (fun η => (∑ x, ((η x : ℝ) -
        siteMean g (fluxAvg K g (p (n + 1)) η (siteEmbed x) / p (n + 1) x)) *
        B x (fluxAvg K g (p (n + 1)) η (siteEmbed x))) / ((n + 1 : ℕ) : ℝ) ^ d -
        c * ∫ u, fluxAvg K g (p (n + 1)) η u ^ 2 ∂torusVolume d - Rest) =
      (((n + 1 : ℕ) : ℝ) ^ d)⁻¹ * sectorMean μ L n s (fun η => ∑ x, ((η x : ℝ) -
        siteMean g (fluxAvg K g (p (n + 1)) η (siteEmbed x) / p (n + 1) x)) *
        B x (fluxAvg K g (p (n + 1)) η (siteEmbed x))) -
      c * sectorMean μ L n s (fun η => ∫ u, fluxAvg K g (p (n + 1)) η u ^ 2 ∂torusVolume d) -
      sectorMean μ L n s fun _ => Rest := by
    simp only [sectorMean]
    rw [secAvg_sub, secAvg_sub, secAvg_const_mul]
    congr 2
    rw [← secAvg_const_mul]
    exact secAvg_congr fun η _ => by rw [div_eq_inv_mul]
  rw [e1]
  have h1 : sectorMean μ L n s (fun _ => Rest) ≤ Rest :=
    secAvg_const_le (S.sum_mass_le (n + 1) s _) hRest
  have h2 :
      -(D * exchError K g (p (n + 1)) (mass (μ (n + 1) s)) Q b gs / ((n + 1 : ℕ) : ℝ) ^ d + ε') ≤
      (((n + 1 : ℕ) : ℝ) ^ d)⁻¹ * sectorMean μ L n s (fun η => ∑ x, ((η x : ℝ) -
        siteMean g (fluxAvg K g (p (n + 1)) η (siteEmbed x) / p (n + 1) x)) *
        B x (fluxAvg K g (p (n + 1)) η (siteEmbed x))) := by
    have h3 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hLE') (inv_nonneg.2 hn.le)
    refine le_trans (le_of_eq ?_) h3
    field_simp
  linarith

/-- For large `K`, and then for large `n`, the integrated dissipation is at least `-ε`. -/
theorem eventually_lower (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (hd : 1 ≤ d)
    (h : LimitSol d a b gs g0 ρ Ψ) {L : ℕ} (hL : 0 < L) {T : ℝ} (hT : 0 ≤ T)
    (hprof : ∀ G : C(Torus d, ℝ), ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N => (μ0 N) {η | δ ≤ |empiricalMean G η - macroMean G (ρ 0)|}) atTop (𝓝 0))
    {rt : ℝ → ℝ → Torus d → ℝ} (hr : ∀ A0, 0 ≤ A0 → Homog d g a g0 p ρ Ψ A0 (rt A0)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ K in atTop, ∀ᶠ n in atTop, -ε ≤ ∫ s in (0)..T, dissipation g p μ ρ Ψ L K n s := by
  have hg0 := S.rate.slope_pos
  have ha := S.a_pos
  have hbg := S.bgs_nonneg
  have hag : 0 < a * g0 := by positivity
  obtain ⟨Ca, hCa, hCaK⟩ := S.exists_sq_fluxAvg_le hd L hT h hprof
  obtain ⟨Ce, hCe, hCeQ⟩ := S.exists_exch_le L hT
  obtain ⟨τ, hτ⟩ := S.exists_tail hL
  -- choice of the parameters
  set c₁ : ℝ := 1 / (a * g0)
  have hc₁ : 0 ≤ c₁ := by positivity
  set κ : ℝ := ε / (8 * (c₁ * Ca + 1))
  have hκ : 0 < κ := by positivity
  have hκ1 : c₁ * κ * Ca ≤ ε / 8 := by
    have e : c₁ * κ * Ca = ε / 8 * (c₁ * Ca / (c₁ * Ca + 1)) := by simp only [κ]; field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨A0n, hA0n⟩ : ∃ A0n : ℕ, c₁ / κ * ∫ s in (0)..T,
      ∫ u, (if (A0n : ℝ) < Ψ s u then Ψ s u else 0) ^ 2 ∂torusVolume d < ε / 8 := by
    have h1 := (h.tendsto_trunc hbg hT).const_mul (c₁ / κ)
    rw [mul_zero] at h1
    exact (h1.eventually (gt_mem_nhds (by positivity))).exists
  set A0 : ℝ := (A0n : ℝ)
  have hA0 : 0 ≤ A0 := Nat.cast_nonneg _
  set A : ℝ := max (max A0 1) (16 * (A0 / (a * g0)) * Ca / ε)
  have hA0A : A0 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA : 0 < A := one_pos.trans_le ((le_max_right A0 1).trans (le_max_left _ _))
  have hA1 : 2 * (A0 / (a * g0)) / A * Ca ≤ ε / 8 := by
    have h1 : 16 * (A0 / (a * g0)) * Ca / ε ≤ A := le_max_right _ _
    rw [div_le_iff₀ hε] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]
    linarith
  set ε' : ℝ := ε / (8 * (T + 1))
  have hε' : 0 < ε' := by positivity
  have hε'T : T * ε' ≤ ε / 8 := by
    have e : T * ε' = ε / 8 * (T / (T + 1)) := by simp only [ε']; field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨D, hD, hLE⟩ := local_equilibrium (d := d) S.rate ha b (A := 2 * A) (C := 2 * A + 3)
    (by positivity) (by positivity) τ hε'
  have hH := hr A0 hA0
  set c₂ : ℝ := 2 * A / (a * g0) + A0 / (a * g0)
  -- limits in the number of frequencies
  have hK1 : Tendsto (fun K : ℕ => D * Ce / √(K : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have hK2 := (h.tendsto_smoothErr hA0 T).const_mul c₂
  rw [mul_zero] at hK2
  have hε16 : 0 < ε / 16 := by positivity
  have hε8 : 0 < ε / 8 := by positivity
  filter_upwards [hK1.eventually (gt_mem_nhds hε16), hK2.eventually (gt_mem_nhds hε8),
    eventually_gt_atTop 0] with K hK1 hK2 hK
  -- limits in the size of the lattice
  set cK : ℝ := 2 * (K : ℝ) ^ d * (b * gs) * (b * gs + 1) * L
  have hcK : 0 ≤ cK := by positivity
  have hn1 : Tendsto (fun n : ℕ => T * (D * cK) / ((n + 1 : ℕ) : ℝ) ^ d) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d) atTop atTop :=
      (tendsto_pow_atTop (by omega)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact h3.const_div_atTop _
  have hn2 : Tendsto (fun n : ℕ => T * (2 * (A0 / (a * g0)) / A *
      (b * gs * L * cellOsc d K (n + 1)) ^ 2 + 2 * A / (a * g0) * (A0 * cellOsc d K (n + 1)) +
      A0 / (a * g0) * (b * gs * L * cellOsc d K (n + 1)))) atTop (𝓝 0) := by
    have h1 := tendsto_cellOsc d K
    have h2 := (((((h1.const_mul (b * gs * L)).pow 2).const_mul (2 * (A0 / (a * g0)) / A)).add
      ((h1.const_mul A0).const_mul (2 * A / (a * g0)))).add
      ((h1.const_mul (b * gs * L)).const_mul (A0 / (a * g0)))).const_mul T
    simpa using h2
  have hψ0 : ∀ s u, 0 ≤ min (Ψ s u) A0 := fun s u => le_min (h.Ψ_nonneg s u) hA0
  have hψA : ∀ s u, min (Ψ s u) A0 ≤ A0 := fun s u => min_le_right _ _
  have hrA : ∀ s u, rt A0 s u ≤ A0 / (a * g0) := fun s u =>
    (hH.le_min s u).trans (div_le_div_of_nonneg_right (hψA s u) hag.le)
  have hmode : ∀ k σ, Measurable fun z : ℝ × Torus d => mode k σ z.2 := fun k σ =>
    (mode k σ).continuous.measurable.comp measurable_snd
  have hn3 : Tendsto (fun n : ℕ => b * gs * L * (fejerSum d K fun k σ => ∫ s in (0)..T,
      |envDiff g (p (n + 1)) (fun u => min (Ψ s u) A0) (rt A0 s) (mode k σ)|) +
      ∫ s in (0)..T, |envDiff g (p (n + 1)) (fun u => min (Ψ s u) A0) (rt A0 s)
        fun u => min (Ψ s u) A0|) atTop (𝓝 0) := by
    have h1 : ∀ k σ, Tendsto (fun n : ℕ => ∫ s in (0)..T,
        |envDiff g (p (n + 1)) (fun u => min (Ψ s u) A0) (rt A0 s) (mode k σ)|) atTop (𝓝 0) :=
      fun k σ => tendsto_integral_abs_envDiff S.rate ha (p := fun n => p (n + 1))
        (fun n => S.p_ge (n + 1)) (ψ := fun s u => min (Ψ s u) A0) (r := rt A0)
        (h := fun _ => mode k σ) (h.meas_min A0) hH.meas (hmode k σ) hψ0 hψA hH.nonneg hrA
        (fun _ => abs_mode_le k σ) (fun s => hH.lim s _ (mode k σ).continuous.measurable
          ⟨1, abs_mode_le k σ⟩) T
    have h2 : Tendsto (fun n : ℕ => ∫ s in (0)..T,
        |envDiff g (p (n + 1)) (fun u => min (Ψ s u) A0) (rt A0 s)
          fun u => min (Ψ s u) A0|) atTop (𝓝 0) :=
      tendsto_integral_abs_envDiff S.rate ha (p := fun n => p (n + 1))
        (fun n => S.p_ge (n + 1)) (ψ := fun s u => min (Ψ s u) A0) (r := rt A0)
        (h := fun s u => min (Ψ s u) A0) (Ch := A0) (h.meas_min A0) hH.meas (h.meas_min A0) hψ0 hψA
        hH.nonneg hrA (fun s u => by rw [abs_of_nonneg (hψ0 s u)]; exact hψA s u)
        (fun s => hH.lim s _ ((h.meas_Ψ s).min measurable_const) ⟨A0, fun u => by
          rw [abs_of_nonneg (hψ0 s u)]; exact hψA s u⟩) T
    have h3 := (tendsto_fejerSum (K := K) h1).const_mul (b * gs * L)
    rw [fejerSum_zero, mul_zero] at h3
    simpa using h3.add h2
  filter_upwards [hn1.eventually (gt_mem_nhds hε16), hn2.eventually (gt_mem_nhds hε8),
    hn3.eventually (gt_mem_nhds hε8), hCaK K hK, eventually_ge_atTop 2, eventually_ge_atTop K]
    with n hn1 hn2 hn3 hCan hn hKn
  have hprob := S.prob (n + 1)
  obtain ⟨Q, hQ⟩ : ∃ Q, L * (n + 1) ^ d = Q + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  have hNd : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ d := by positivity
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hK)
  -- the integrands
  set x : ℝ → ℝ := fun s => ((n + 1 : ℕ) : ℝ) * exch g (p (n + 1)) (mass (μ (n + 1) s)) Q
  set q : ℝ → ℝ := fun s => sectorMean μ L n s
    (fun η => ∫ u, fluxAvg K g (p (n + 1)) η u ^ 2 ∂torusVolume d)
  set t₁ : ℝ → ℝ := fun s => ∫ u, (if A0 < Ψ s u then Ψ s u else 0) ^ 2 ∂torusVolume d
  set t₂ : ℝ → ℝ := fun s =>
    ∫ u, |smooth K (fun u => min (Ψ s u) A0) u - min (Ψ s u) A0| ∂torusVolume d
  set e₁ : (Fin d → ℤ) → Bool → ℝ → ℝ := fun k σ s =>
    |envDiff g (p (n + 1)) (fun u => min (Ψ s u) A0) (rt A0 s) (mode k σ)|
  set e₂ : ℝ → ℝ := fun s =>
    |envDiff g (p (n + 1)) (fun u => min (Ψ s u) A0) (rt A0 s) fun u => min (Ψ s u) A0|
  set on : ℝ := 2 * (A0 / (a * g0)) / A * (b * gs * L * cellOsc d K (n + 1)) ^ 2 +
    2 * A / (a * g0) * (A0 * cellOsc d K (n + 1)) +
      A0 / (a * g0) * (b * gs * L * cellOsc d K (n + 1))
  set α : ℝ := D / √(K : ℝ) / ((n + 1 : ℕ) : ℝ) ^ d
  have hα : 0 ≤ α := by positivity
  set c₃ : ℝ := c₁ * κ + 2 * (A0 / (a * g0)) / A
  have hc₃ : 0 ≤ c₃ := by positivity
  set C₄ : ℝ := D * cK / ((n + 1 : ℕ) : ℝ) ^ d + ε' + on
  -- integrability
  have ix : IntervalIntegrable x volume 0 T :=
    (((IsZeroRangeEvolution.continuousOn_exch (S.evol (n + 1)) Q).mono (by
      rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable).const_mul _
  have iq : IntervalIntegrable q volume 0 T := S.intervalIntegrable_sectorMean L n _ hT
  have it₁ : IntervalIntegrable t₁ volume 0 T := h.intervalIntegrable_trunc hbg hT A0
  have it₂ : IntervalIntegrable t₂ volume 0 T :=
    LimitSol.intervalIntegrable_of_bdd (h.meas_smoothErr K hA0) hT
      fun s _ => h.abs_smoothErr_le hK hA0 s
  have ie₁ : ∀ k σ, IntervalIntegrable (e₁ k σ) volume 0 T := fun k σ =>
    LimitSol.intervalIntegrable_of_bdd (C := A0 / (a * g0) * 1)
      (meas_envDiff S.rate (S.p_pos (n + 1)) (h.meas_min A0) hH.meas (hmode k σ) hψ0).abs hT
      fun s _ => by
        rw [abs_abs]
        exact abs_envDiff_le S.rate ha (S.p_ge (n + 1)) (hψ0 s) (hψA s) (hH.nonneg s) (hrA s)
          (abs_mode_le k σ)
  have ie₂ : IntervalIntegrable e₂ volume 0 T :=
    LimitSol.intervalIntegrable_of_bdd (C := A0 / (a * g0) * A0)
      (meas_envDiff S.rate (S.p_pos (n + 1)) (h.meas_min A0) hH.meas (h.meas_min A0) hψ0).abs hT
      fun s _ => by
        rw [abs_abs]
        exact abs_envDiff_le S.rate ha (S.p_ge (n + 1)) (hψ0 s) (hψA s) (hH.nonneg s) (hrA s)
          fun u => by rw [abs_of_nonneg (hψ0 s u)]; exact hψA s u
  have iJ := S.intervalIntegrable_dissipation h L K n hT
  have ife := intervalIntegrable_fejerSum (K := K) ie₁
  -- pointwise inequality
  have hpt : ∀ s ∈ Icc 0 T, 0 ≤
      dissipation g p μ ρ Ψ L K n s + (α * x s + (c₃ * q s + (c₁ / κ * t₁ s +
      (c₂ * t₂ s + (b * gs * L * (fejerSum d K fun k σ => e₁ k σ s) + (e₂ s + C₄)))))) := by
    intro s hs
    have h1 := S.dissipation_ge h hQ hK hA hA0 hA0A hκ hH (s := s) (D := D) (ε' := ε') fun B hB =>
      hLE (n + 1) K Q hK (by omega) (p (n + 1)) (S.p_ge (n + 1)) (S.p_le (n + 1)) _
        (mass_nonneg _) (S.sum_mass_le (n + 1) s _) (fun e he => by
          rw [← hQ]; exact hτ e he n hn s hs.1) B hB
    have e1 : D * exchError K g (p (n + 1)) (mass (μ (n + 1) s)) Q b gs /
        ((n + 1 : ℕ) : ℝ) ^ d = α * x s + D * cK / ((n + 1 : ℕ) : ℝ) ^ d := by
      have hQ' : (Q : ℝ) + 1 = L * ((n + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hQ.symm
      simp only [exchError, α, x, cK, hQ']
      field_simp
    rw [e1] at h1
    simp only [C₄, on]
    linarith
  have hint := intervalIntegral.integral_nonneg (μ := volume) hT hpt
  have j1 : IntervalIntegrable (fun s => e₂ s + C₄) volume 0 T := ie₂.add intervalIntegrable_const
  have j2 := (ife.const_mul (b * gs * L)).add j1
  have j3 := (it₂.const_mul c₂).add j2
  have j4 := (it₁.const_mul (c₁ / κ)).add j3
  have j5 := (iq.const_mul c₃).add j4
  have j6 := (ix.const_mul α).add j5
  rw [intervalIntegral.integral_add iJ j6, intervalIntegral.integral_add (ix.const_mul α) j5,
    intervalIntegral.integral_add (iq.const_mul c₃) j4,
    intervalIntegral.integral_add (it₁.const_mul (c₁ / κ)) j3,
    intervalIntegral.integral_add (it₂.const_mul c₂) j2,
    intervalIntegral.integral_add (ife.const_mul (b * gs * L)) j1,
    intervalIntegral.integral_add ie₂ intervalIntegrable_const,
    intervalIntegral.integral_const_mul α x, intervalIntegral.integral_const_mul c₃ q,
    intervalIntegral.integral_const_mul (c₁ / κ) t₁, intervalIntegral.integral_const_mul c₂ t₂,
    intervalIntegral.integral_const_mul (b * gs * L) fun s => fejerSum d K fun k σ => e₁ k σ s,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_fejerSum ie₁] at hint
  -- the individual bounds
  have b1 : α * ∫ s in (0)..T, x s ≤ ε / 16 := by
    have h1 := mul_le_mul_of_nonneg_left (hCeQ n hn Q hQ) hα
    have h2 : α * (Ce * ((n + 1 : ℕ) : ℝ) ^ d) = D * Ce / √(K : ℝ) := by
      simp only [α]; field_simp
    linarith
  have b2 : c₃ * ∫ s in (0)..T, q s ≤ ε / 8 + ε / 8 := by
    refine (mul_le_mul_of_nonneg_left hCan hc₃).trans ?_
    rw [add_mul]
    exact add_le_add hκ1 hA1
  have b3 : T * C₄ ≤ ε / 16 + ε / 8 + ε / 8 := by
    have e : T * C₄ = T * (D * cK) / ((n + 1 : ℕ) : ℝ) ^ d + T * ε' + T * on := by
      simp only [C₄]; ring
    rw [e]
    linarith
  linarith

end Setup

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
