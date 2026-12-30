/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.EnergyLimit

import Mathlib.Tactic

/-!
# Energy inequality against the limit density

The Fejér-weighted energy of the distance between the empirical density and the limit density, plus
twice the time integral of its dissipation, is asymptotically nonpositive.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus InformationTheory
open scoped ENNReal Real

variable {d K : ℕ}

/-- The weighted sum `fejerSum` over the modes `(k, σ)` of the `sectorMean` at time `s` of the
product of two differences: `densityMode k σ` minus the mode `(k, σ)` of `ρ s`, and `fluxMode k σ`
minus the mode `(k, σ)` of `Ψ s`. -/
noncomputable def dissipation (g : ℕ → ℝ) (p : (N : ℕ) → Site d N → ℝ)
    (μ : (N : ℕ) → ℝ → Measure (Config d N)) (ρ Ψ : ℝ → Torus d → ℝ) (L K n : ℕ) (s : ℝ) : ℝ :=
  fejerSum d K fun k σ => sectorMean μ L n s fun η =>
    (densityMode k σ η - ∫ u, mode k σ u * ρ s u ∂torusVolume d) *
      (fluxMode g (p (n + 1)) k σ η - ∫ u, mode k σ u * Ψ s u ∂torusVolume d)

namespace Setup

variable {g : ℕ → ℝ} {gs g0 a b φ0 C0 : ℝ} {p : (N : ℕ) → Site d N → ℝ}
  {μ0 : (N : ℕ) → Measure (Config d N)} {μ : (N : ℕ) → ℝ → Measure (Config d N)}
  {ρ Ψ : ℝ → Torus d → ℝ}

private theorem intervalIntegrable_pair (S : Setup d g gs g0 a b φ0 C0 p μ0 μ)
    (h : LimitSol d a b gs g0 ρ Ψ) (L n : ℕ) (k : Fin d → ℤ) (σ : Bool) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s => sectorMean μ L n s fun η =>
      (densityMode k σ η - ∫ u, mode k σ u * ρ s u ∂torusVolume d) *
        (fluxMode g (p (n + 1)) k σ η - ∫ u, mode k σ u * Ψ s u ∂torusVolume d)) volume 0 T := by
  have := S.prob (n + 1)
  have h1 := IntervalIntegrable.sum (sector d (n + 1) (L * (n + 1) ^ d))
    (f := fun η s => mass (μ (n + 1) s) η *
      ((densityMode k σ η - ∫ u, mode k σ u * ρ s u ∂torusVolume d) *
        (fluxMode g (p (n + 1)) k σ η - ∫ u, mode k σ u * Ψ s u ∂torusVolume d)))
    (μ := volume) (a := 0) (b := T) fun η _ => by
      have c1 : ContinuousOn (fun s => mass (μ (n + 1) s) η) (uIcc 0 T) :=
        (IsZeroRangeEvolution.continuousOn_mass (S.evol (n + 1)) η).mono
          (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)
      have c2 := h.continuousOn_coef_ρ k σ hT
      have i1 := h.intervalIntegrable_coef_Ψ k σ hT
      have i2 : IntervalIntegrable (fun s => fluxMode g (p (n + 1)) k σ η -
          ∫ u, mode k σ u * Ψ s u ∂torusVolume d) volume 0 T :=
        intervalIntegrable_const.sub i1
      have c3 : ContinuousOn (fun s => mass (μ (n + 1) s) η *
          (densityMode k σ η - ∫ u, mode k σ u * ρ s u ∂torusVolume d)) (uIcc 0 T) :=
        c1.mul (continuousOn_const.sub c2)
      refine (i2.continuousOn_mul c3).congr fun s _ => ?_
      ring
  convert h1 using 1
  funext s
  simp [sectorMean, secAvg]

/-- The dissipation of a `Setup` against a `LimitSol` is integrable in time on `[0, T]`. -/
theorem intervalIntegrable_dissipation (S : Setup d g gs g0 a b φ0 C0 p μ0 μ)
    (h : LimitSol d a b gs g0 ρ Ψ) (L K n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (dissipation g p μ ρ Ψ L K n) volume 0 T :=
  intervalIntegrable_fejerSum fun k σ => S.intervalIntegrable_pair h L n k σ hT

-- Convergence of the initial modes in absolute mean.
private theorem tendsto_init_abs (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (L : ℕ) {r₀ : Torus d → ℝ}
    (hprof : ∀ G : C(Torus d, ℝ), ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N => (μ0 N) {η | δ ≤ |empiricalMean G η - macroMean G r₀|}) atTop (𝓝 0))
    (k : Fin d → ℤ) (σ : Bool) :
    Tendsto (fun n => sectorMean μ L n 0 fun η =>
      |densityMode k σ η - ∫ u, mode k σ u * r₀ u ∂torusVolume d|)
      atTop (𝓝 0) := by
  have h1 := S.tendsto_init L hprof k σ
  set c := ∫ u, mode k σ u * r₀ u ∂torusVolume d
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h2 := h1.const_mul (2 / ε)
  rw [mul_zero] at h2
  obtain ⟨n₀, hn₀⟩ := (h2.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨n₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sectorMean_nonneg fun η => abs_nonneg _)]
  have h3 : sectorMean μ L n 0 (fun η => |densityMode k σ η - c|) ≤
      sectorMean μ L n 0 (fun η => ε / 2 + 2 / ε * (densityMode k σ η - c) ^ 2) := by
    refine secAvg_mono (mass_nonneg _) fun η _ => ?_
    set x := |densityMode k σ η - c|
    have hx : x ^ 2 = (densityMode k σ η - c) ^ 2 := sq_abs _
    rw [← hx]
    have h4 : 0 ≤ 2 / ε * (x - ε / 4) ^ 2 := by positivity
    have h5 : 2 / ε * (x - ε / 4) ^ 2 = 2 / ε * x ^ 2 - x + ε / 8 := by field_simp; ring
    linarith
  have h6 : sectorMean μ L n 0 (fun η => ε / 2 + 2 / ε * (densityMode k σ η - c) ^ 2) ≤
      ε / 2 + 2 / ε * sectorMean μ L n 0 (fun η => (densityMode k σ η - c) ^ 2) := by
    rw [sectorMean, secAvg_add, secAvg_const_mul]
    exact add_le_add_left (secAvg_const_le (S.sum_mass_le (n + 1) 0 _) (by positivity)) _
  linarith [hn₀ n hn]

/-- The mode `densityMode 0 σ η` is the particle number over `N ^ d` if `σ = true`, else `0`. -/
theorem densityMode_zero_eq {N : ℕ} (σ : Bool) (η : Config d N) :
    densityMode 0 σ η = if σ then ((∑ x, η x : ℕ) : ℝ) / (N : ℝ) ^ d else 0 := by
  cases σ
  · simp [densityMode, mode_zero_false]
  · simp [densityMode, mode_zero_true]

-- Energy inequality of one mode against the limit density, divided by the symbol.
private theorem mode_energy_limit (S : Setup d g gs g0 a b φ0 C0 p μ0 μ)
    (h : LimitSol d a b gs g0 ρ Ψ) (L : ℕ) {n : ℕ} (hn : 2 ≤ n) (k : Fin d → ℤ) (σ : Bool) {T : ℝ}
    (hT : 0 ≤ T) :
    (if k = 0 then 0 else sectorMean μ L n T (fun η =>
        (densityMode k σ η - ∫ u, mode k σ u * ρ T u ∂torusVolume d) ^ 2) / symb k) +
      2 * ∫ s in (0)..T, (sectorMean μ L n s fun η =>
        (densityMode k σ η - ∫ u, mode k σ u * ρ s u ∂torusVolume d) *
          (fluxMode g (p (n + 1)) k σ η - ∫ u, mode k σ u * Ψ s u ∂torusVolume d)) ≤
      sectorMean μ L n 0
        (fun η => (densityMode k σ η - ∫ u, mode k σ u * ρ 0 u ∂torusVolume d) ^ 2) +
        modeError b gs L (∫ u, ρ 0 u ∂torusVolume d) T n k +
        2 * T * (b * gs * L + b * gs * ∫ u, ρ 0 u ∂torusVolume d) *
          sectorMean μ L n 0
            (fun η => |densityMode k σ η - ∫ u, mode k σ u * ρ 0 u ∂torusVolume d|) := by
  have := S.prob (n + 1)
  have hbg := S.bgs_nonneg
  have hm₀ := h.mass_nonneg'
  have hp0 : ∀ x, 0 ≤ p (n + 1) x := fun x => (S.p_pos (n + 1) x).le
  have hQ : ((L * (n + 1) ^ d : ℕ) : ℝ) ≤ (L : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d := by
    push_cast; exact le_rfl
  set r : ℝ → ℝ := fun s => ∫ u, mode k σ u * ρ s u ∂torusVolume d
  set ψ : ℝ → ℝ := fun s => ∫ u, mode k σ u * Ψ s u ∂torusVolume d
  set m₀ := ∫ u, ρ 0 u ∂torusVolume d
  have hE0 : 0 ≤ sectorMean μ L n 0 (fun η => (densityMode k σ η - r 0) ^ 2) :=
      sectorMean_nonneg fun η => sq_nonneg _
  have hE1 : 0 ≤ sectorMean μ L n 0 (fun η => |densityMode k σ η - r 0|) :=
      sectorMean_nonneg fun η => abs_nonneg _
  have he0 : 0 ≤ modeError b gs L m₀ T n k := S.modeError_nonneg (Nat.cast_nonneg L) hm₀ hT n k
  have hZ : 0 ≤
      2 * T * (b * gs * L + b * gs * m₀) *
        sectorMean μ L n 0 (fun η => |densityMode k σ η - r 0|) := by
    positivity
  split_ifs with hk
  · subst hk
    have hrs : ∀ s ∈ Icc 0 T, r s = r 0 := fun s hs => by
      have := h.weak 0 σ s hs.1
      simpa only [symb_zero, zero_mul, sub_zero] using this
    have h1 : ∀ s ∈ Icc 0 T, (sectorMean μ L n s fun η => (densityMode 0 σ η - r s) *
        (fluxMode g (p (n + 1)) 0 σ η - ψ s)) ≤
        (b * gs * L + b * gs * m₀) * sectorMean μ L n 0 (fun η => |densityMode 0 σ η - r 0|) := by
      intro s hs
      rw [hrs s hs]
      have h2 : sectorMean μ L n s (fun η => |densityMode 0 σ η - r 0|) =
          sectorMean μ L n 0 (fun η => |densityMode 0 σ η - r 0|) := by
        have h3 := IsZeroRangeEvolution.secAvg_conserved S.rate.zero (S.evol (n + 1))
          (L * (n + 1) ^ d)
          (fun M => |(if σ then (M : ℝ) / ((n + 1 : ℕ) : ℝ) ^ d else 0) - r 0|) hs.1
        simp only [sectorMean, densityMode_zero_eq]
        exact h3
      rw [← h2, sectorMean, sectorMean, ← secAvg_const_mul]
      refine secAvg_mono (mass_nonneg _) fun η hη => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (abs_sub _ _).trans (add_le_add (abs_fluxMode_le S.rate hp0 (S.p_le (n + 1)) 0 σ hQ hη)
        (h.abs_coef_Ψ_le 0 σ hs.1))
    have h4 := intervalIntegral.integral_mono_on hT (S.intervalIntegrable_pair h L n 0 σ hT)
      (intervalIntegrable_const (c := (b * gs * L + b * gs * m₀) *
        sectorMean μ L n 0 (fun η => |densityMode 0 σ η - r 0|))) h1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h4
    linarith
  · have h1 := S.mode_energy L hn k σ hT (r := r) (ψ := ψ) (R' := m₀)
      (fun t ht => h.weak k σ t ht.1) (h.intervalIntegrable_coef_Ψ k σ hT)
      fun t ht => h.abs_coef_ρ_le k σ ht.1
    have h2 := (abs_le.1 h1).2
    have h3 := symb_pos hk
    have h4 := one_le_symb hk
    set I := ∫ s in (0)..T, sectorMean μ L n s fun η =>
        (densityMode k σ η - r s) * (fluxMode g (p (n + 1)) k σ η - ψ s)
    have h5 : sectorMean μ L n T (fun η => (densityMode k σ η - r T) ^ 2) / symb k + 2 * I =
        (sectorMean μ L n T (fun η => (densityMode k σ η - r T) ^ 2) + 2 * symb k * I) /
          symb k := by
      field_simp
    have h6 : (sectorMean μ L n T (fun η => (densityMode k σ η - r T) ^ 2) + 2 * symb k * I) /
        symb k ≤
        sectorMean μ L n 0 (fun η => (densityMode k σ η - r 0) ^ 2) +
          modeError b gs L m₀ T n k := by
      rw [div_le_iff₀ h3]
      have h7 : sectorMean μ L n 0 (fun η => (densityMode k σ η - r 0) ^ 2) +
          modeError b gs L m₀ T n k ≤
          (sectorMean μ L n 0 (fun η => (densityMode k σ η - r 0) ^ 2) +
            modeError b gs L m₀ T n k) * symb k :=
        le_mul_of_one_le_right (by positivity) h4
      linarith
    change sectorMean μ L n T (fun η => (densityMode k σ η - r T) ^ 2) / symb k + 2 * I ≤ _
    rw [h5]
    linarith

/-- For fixed `K`, the energy at `T` plus twice the integrated dissipation is eventually `≤ ε`. -/
theorem eventually_energy_le (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (hd : 1 ≤ d)
    (h : LimitSol d a b gs g0 ρ Ψ) (L K : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hprof : ∀ G : C(Torus d, ℝ), ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N => (μ0 N) {η | δ ≤ |empiricalMean G η - macroMean G (ρ 0)|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (fejerSum d K fun k σ => if k = 0 then 0 else sectorMean μ L n T (fun η =>
        (densityMode k σ η - ∫ u, mode k σ u * ρ T u ∂torusVolume d) ^ 2) / symb k) +
      2 * ∫ s in (0)..T, dissipation g p μ ρ Ψ L K n s ≤ ε := by
  have hlim : Tendsto (fun n => fejerSum d K fun k σ =>
      sectorMean μ L n 0
        (fun η => (densityMode k σ η - ∫ u, mode k σ u * ρ 0 u ∂torusVolume d) ^ 2) +
        modeError b gs L (∫ u, ρ 0 u ∂torusVolume d) T n k +
        2 * T * (b * gs * L + b * gs * ∫ u, ρ 0 u ∂torusVolume d) *
          sectorMean μ L n 0
            (fun η => |densityMode k σ η - ∫ u, mode k σ u * ρ 0 u ∂torusVolume d|)) atTop
      (𝓝 0) := by
    have := tendsto_fejerSum (d := d) (K := K) (c := fun _ _ => 0) (l := atTop)
      (f := fun n k σ =>
        sectorMean μ L n 0
          (fun η => (densityMode k σ η - ∫ u, mode k σ u * ρ 0 u ∂torusVolume d) ^ 2) +
        modeError b gs L (∫ u, ρ 0 u ∂torusVolume d) T n k +
        2 * T * (b * gs * L + b * gs * ∫ u, ρ 0 u ∂torusVolume d) *
          sectorMean μ L n 0
            (fun η => |densityMode k σ η - ∫ u, mode k σ u * ρ 0 u ∂torusVolume d|))
      fun k σ => by
        simpa using ((S.tendsto_init L hprof k σ).add
          (tendsto_modeError hd b gs L (∫ u, ρ 0 u ∂torusVolume d) T k)).add
          ((S.tendsto_init_abs L hprof k σ).const_mul
            (2 * T * (b * gs * L + b * gs * ∫ u, ρ 0 u ∂torusVolume d)))
    rwa [fejerSum_zero] at this
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 2] with n hn1 hn2
  refine le_trans (le_of_eq ?_) ((fejerSum_mono fun k σ =>
    S.mode_energy_limit h L hn2 k σ hT).trans hn1.le)
  rw [fejerSum_add, fejerSum_const_mul]
  congr 2
  exact integral_fejerSum fun k σ => S.intervalIntegrable_pair h L n k σ hT

end Setup

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
