/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.DissipationLower

import Mathlib.Tactic

/-!
# Hydrodynamic limit in a fixed environment

For a fixed environment and fixed `L > 0`, the `sectorMean` of the squared error of each Fourier
mode of the empirical density tends to zero. This mean counts only configurations with at most
`L N ^ d` particles. The empirical means against continuous functions converge in probability
without this restriction.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus InformationTheory
open scoped ENNReal Real

variable {d : ℕ}

private theorem siteEmbed_zero_mode_true (k : Fin d → ℤ) : mode k true (0 : Torus d) = 1 := by
  rw [mode_true]
  have : mFourier k (0 : Torus d) = 1 := by
    simp only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply]
    exact Finset.prod_eq_one fun i _ => fourier_eval_zero _
  rw [this, Complex.one_re]

/-- The `sectorMean` at time `T` of the square of `empiricalMean G - macroMean G f`. -/
private noncomputable def meanSqDist (μ : (N : ℕ) → ℝ → Measure (Config d N)) (L n : ℕ) (T : ℝ)
    (f : Torus d → ℝ) (G : C(Torus d, ℝ)) : ℝ :=
  sectorMean μ L n T fun η => (empiricalMean G η - macroMean G f) ^ 2

namespace Setup

variable {g : ℕ → ℝ} {gs g0 a b φ0 C0 : ℝ} {p : (N : ℕ) → Site d N → ℝ}
  {μ0 : (N : ℕ) → Measure (Config d N)} {μ : (N : ℕ) → ℝ → Measure (Config d N)}
  {ρ Ψ : ℝ → Torus d → ℝ}

-- For every Fourier mode, the `sectorMean` of the squared error tends to zero.
private theorem tendsto_mode (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (hd : 1 ≤ d)
    (h : LimitSol d a b gs g0 ρ Ψ) {L : ℕ} (hL : 0 < L) {T : ℝ} (hT : 0 ≤ T)
    (hprof : ∀ G : C(Torus d, ℝ), ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N => (μ0 N) {η | δ ≤ |empiricalMean G η - macroMean G (ρ 0)|}) atTop (𝓝 0))
    {rt : ℝ → ℝ → Torus d → ℝ} (hr : ∀ A0, 0 ≤ A0 → Homog d g a g0 p ρ Ψ A0 (rt A0))
    (k : Fin d → ℤ) (σ : Bool) :
    Tendsto (fun n => sectorMean μ L n T fun η =>
      (densityMode k σ η - ∫ u, mode k σ u * ρ T u ∂torusVolume d) ^ 2) atTop (𝓝 0) := by
  by_cases hk : k = 0
  · subst hk
    refine (S.tendsto_init L hprof 0 σ).congr fun n => ?_
    have := S.prob (n + 1)
    have h1 : ∫ u, mode 0 σ u * ρ T u ∂torusVolume d = ∫ u, mode 0 σ u * ρ 0 u ∂torusVolume d := by
      have := h.weak 0 σ T hT
      simpa only [symb_zero, zero_mul, sub_zero] using this
    rw [h1]
    have h3 := IsZeroRangeEvolution.secAvg_conserved S.rate.zero (S.evol (n + 1)) (L * (n + 1) ^ d)
      (fun M => ((if σ then (M : ℝ) / ((n + 1 : ℕ) : ℝ) ^ d else 0) -
        ∫ u, mode 0 σ u * ρ 0 u ∂torusVolume d) ^ 2) hT
    simp only [sectorMean, densityMode_zero_eq]
    exact h3.symm
  · have hs := symb_pos hk
    rw [Metric.tendsto_atTop]
    intro ε hε
    set ε₁ : ℝ := ε / (12 * symb k)
    have hε₁ : 0 < ε₁ := by positivity
    have h1 := S.eventually_lower hd h hL hT hprof hr hε₁
    have h2 := eventually_abs_smooth_sub_le (mode k true) (show (0 : ℝ) < 1 / 2 by norm_num)
    obtain ⟨K, ⟨hK1, hK2⟩, hK⟩ := ((h1.and h2).and (eventually_gt_atTop 0)).exists
    have h3 := S.eventually_energy_le hd h L K hT hprof hε₁
    obtain ⟨n₀, hn₀⟩ := (hK1.and h3).exists_forall_of_atTop
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨h4, h5⟩ := hn₀ n hn
    set E := sectorMean μ L n T fun η =>
        (densityMode k σ η - ∫ u, mode k σ u * ρ T u ∂torusVolume d) ^ 2
    have hE : 0 ≤ E := sectorMean_nonneg fun η => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hE]
    have hw : 1 / 2 ≤ smooth K (mode k true) 0 := by
      have h6 := (abs_le.1 (hK2 0)).1
      rw [siteEmbed_zero_mode_true] at h6
      linarith
    have h7 : smooth K (mode k true) 0 * (E / symb k) ≤ fejerSum d K fun k σ =>
        if k = 0 then 0 else sectorMean μ L n T (fun η =>
          (densityMode k σ η - ∫ u, mode k σ u * ρ T u ∂torusVolume d) ^ 2) / symb k := by
      rw [← sum_freq_eq, fejerSum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun P _ => ?_
      have hterm : ∀ σ', 0 ≤ (if freq P = 0 then 0 else sectorMean μ L n T (fun η =>
          (densityMode (freq P) σ' η - ∫ u, mode (freq P) σ' u * ρ T u ∂torusVolume d) ^ 2) /
            symb (freq P)) := by
        intro σ'
        split_ifs
        · exact le_rfl
        · exact div_nonneg (sectorMean_nonneg fun η => sq_nonneg _) (symb_nonneg _)
      by_cases hP : freq P = k
      · rw [ite_eq_left hP, one_mul]
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun σ' _ => hterm σ')
          (Finset.mem_univ σ))
        rw [hP, ite_eq_right hk]
      · rw [ite_eq_right hP, zero_mul]
        exact Finset.sum_nonneg fun σ' _ => hterm σ'
    have h8 : 1 / 2 * (E / symb k) ≤ smooth K (mode k true) 0 * (E / symb k) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    have h9 : 1 / 2 * (E / symb k) ≤ 3 * ε₁ := by linarith
    have h10 : E ≤ 6 * symb k * ε₁ := by
      have h11 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 2 * symb k by positivity)
      have h12 : 2 * symb k * (1 / 2 * (E / symb k)) = E := by field_simp
      linarith
    have h13 : 6 * symb k * ε₁ = ε / 2 := by simp only [ε₁]; field_simp; norm_num
    linarith

private theorem meanSqDist_nonneg {L n : ℕ} {T : ℝ} {f : Torus d → ℝ} {G : C(Torus d, ℝ)} :
    0 ≤ meanSqDist μ L n T f G :=
  sectorMean_nonneg fun _ => sq_nonneg _

private theorem integrable_mul_density {f : Torus d → ℝ} (hf : Integrable f (torusVolume d))
    (G : C(Torus d, ℝ)) : Integrable (fun u => G u * f u) (torusVolume d) :=
  (integrable_mul_continuous hf G.continuous).congr (Eventually.of_forall fun _ => mul_comm _ _)

private theorem meanSqDist_lin (L n : ℕ) (T : ℝ) {f : Torus d → ℝ}
    (hf : Integrable f (torusVolume d)) (α β : ℝ) (G G' : C(Torus d, ℝ)) :
    meanSqDist μ L n T f (α • G + β • G') ≤
      2 * α ^ 2 * meanSqDist μ L n T f G + 2 * β ^ 2 * meanSqDist μ L n T f G' := by
  have h1 : macroMean (α • G + β • G') f = α * macroMean G f + β * macroMean G' f := by
    simp only [macroMean]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_mul_density hf G).const_mul α)
        ((integrable_mul_density hf G').const_mul β)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ η : Config d (n + 1), empiricalMean (α • G + β • G') η =
      α * empiricalMean G η + β * empiricalMean G' η := by
    intro η
    simp only [empiricalMean, mul_div_assoc', Finset.mul_sum, ← add_div, ← Finset.sum_add_distrib,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [meanSqDist, meanSqDist, meanSqDist, sectorMean, sectorMean, sectorMean, ← secAvg_const_mul,
    ← secAvg_const_mul, ← secAvg_add]
  refine secAvg_mono (mass_nonneg _) fun η _ => ?_
  rw [h1, h2]
  nlinarith [sq_nonneg (α * (empiricalMean G η - macroMean G f) -
    β * (empiricalMean G' η - macroMean G' f))]

private theorem abs_empiricalMean_sub_le {L n : ℕ} {G G' : C(Torus d, ℝ)} {e : ℝ}
    (hG : ∀ u, |G u - G' u| ≤ e) {η : Config d (n + 1)}
    (hη : η ∈ sector d (n + 1) (L * (n + 1) ^ d)) :
    |empiricalMean G η - empiricalMean G' η| ≤ e * L := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ d := by positivity
  have he : 0 ≤ e := (abs_nonneg _).trans (hG 0)
  have h2 : ((∑ x, η x : ℕ) : ℝ) ≤ ((L * (n + 1) ^ d : ℕ) : ℝ) := Nat.cast_le.2 (mem_sector.1 hη)
  push_cast at h2
  rw [empiricalMean, empiricalMean, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn,
    div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x, |G (siteEmbed x) * (η x : ℝ) - G' (siteEmbed x) * (η x : ℝ)|
      ≤ ∑ x, e * (η x : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← sub_mul, abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (hG _) (Nat.cast_nonneg _)
    _ = e * ∑ x, (η x : ℝ) := by rw [Finset.mul_sum]
    _ ≤ e * (L * ((n : ℝ) + 1) ^ d) := mul_le_mul_of_nonneg_left h2 he
    _ = e * L * ((n + 1 : ℕ) : ℝ) ^ d := by push_cast; ring

private theorem meanSqDist_le_of_close (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (L n : ℕ) (T : ℝ)
    {f : Torus d → ℝ} (hf : Integrable f (torusVolume d)) (hf0 : ∀ u, 0 ≤ f u)
    {G G' : C(Torus d, ℝ)} {e : ℝ} (he : ∀ u, |G u - G' u| ≤ e) :
    meanSqDist μ L n T f G ≤ 2 * meanSqDist μ L n T f G' +
      2 * (e * (L + ∫ u, f u ∂torusVolume d)) ^ 2 := by
  have hm₀ : 0 ≤ ∫ u, f u ∂torusVolume d := integral_nonneg hf0
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he 0)
  have iG := integrable_mul_density hf G
  have iG' := integrable_mul_density hf G'
  have h1 : |macroMean G f - macroMean G' f| ≤ e * ∫ u, f u ∂torusVolume d := by
    rw [macroMean, macroMean, ← integral_sub iG iG', ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (iG.sub iG').abs (hf.const_mul e)
      fun u => ?_)
    simp only
    rw [← sub_mul, abs_mul, abs_of_nonneg (hf0 u)]
    exact mul_le_mul_of_nonneg_right (he u) (hf0 u)
  have h2 : meanSqDist μ L n T f G ≤ sectorMean μ L n T fun η =>
      2 * (empiricalMean G' η - macroMean G' f) ^ 2 +
        2 * (e * (L + ∫ u, f u ∂torusVolume d)) ^ 2 := by
    refine secAvg_mono (mass_nonneg _) fun η hη => ?_
    have h4 := abs_empiricalMean_sub_le (L := L) he hη
    set x := empiricalMean G η - macroMean G f
    set y := empiricalMean G' η - macroMean G' f
    have h5 : |x - y| ≤ e * (L + ∫ u, f u ∂torusVolume d) := by
      have e1 : x - y = (empiricalMean G η - empiricalMean G' η) -
          (macroMean G f - macroMean G' f) := by
        simp only [x, y]; ring
      rw [e1, mul_add]
      exact (abs_sub _ _).trans (add_le_add h4 h1)
    have h6 : (x - y) ^ 2 ≤ (e * (L + ∫ u, f u ∂torusVolume d)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h5 2
    nlinarith [sq_nonneg (x - 2 * y)]
  refine h2.trans ?_
  rw [sectorMean, secAvg_add, secAvg_const_mul]
  exact add_le_add_right (secAvg_const_le (S.sum_mass_le (n + 1) T _) (by positivity)) _

-- Against every continuous function, the `sectorMean` of the squared error tends to zero.
private theorem tendsto_meanSqDist (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) {L : ℕ} {T : ℝ}
    {f : Torus d → ℝ} (hf : Integrable f (torusVolume d)) (hf0 : ∀ u, 0 ≤ f u)
    (hmode : ∀ (k : Fin d → ℤ) (σ : Bool), Tendsto (fun n => sectorMean μ L n T fun η =>
      (densityMode k σ η - ∫ u, mode k σ u * f u ∂torusVolume d) ^ 2) atTop (𝓝 0))
    (G : C(Torus d, ℝ)) : Tendsto (fun n => meanSqDist μ L n T f G) atTop (𝓝 0) := by
  have hm₀ : 0 ≤ ∫ u, f u ∂torusVolume d := integral_nonneg hf0
  refine mode_induction (P := fun G => Tendsto (fun n => meanSqDist μ L n T f G) atTop (𝓝 0))
    (fun k σ => (hmode k σ).congr fun n => secAvg_congr fun η _ => ?_)
    (fun α β G G' h1 h2 =>
      squeeze_zero (fun n => meanSqDist_nonneg) (fun n => meanSqDist_lin L n T hf α β G G')
      (by simpa using (h1.const_mul (2 * α ^ 2)).add (h2.const_mul (2 * β ^ 2))))
    (fun G h => ?_) G
  · simp only [densityMode, empiricalMean, macroMean, mul_comm]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set M : ℝ := L + ∫ u, f u ∂torusVolume d + 1
    have hM : 0 < M := by positivity
    obtain ⟨G', hG', he⟩ := h (√(ε / 4) / M) (div_pos (Real.sqrt_pos.2 (by positivity)) hM)
    have h1 := hG'.const_mul 2
    rw [mul_zero] at h1
    obtain ⟨n₀, hn₀⟩ := (h1.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
    refine ⟨n₀, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg meanSqDist_nonneg]
    have h2 := S.meanSqDist_le_of_close L n T hf hf0 he
    have h3 : (√(ε / 4) / M * (L + ∫ u, f u ∂torusVolume d)) ^ 2 ≤ ε / 4 := by
      have h4 : √(ε / 4) / M * (L + ∫ u, f u ∂torusVolume d) ≤ √(ε / 4) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM]
        exact mul_le_mul_of_nonneg_left (by simp only [M]; linarith) (Real.sqrt_nonneg _)
      have h5 := pow_le_pow_left₀ (by positivity) h4 2
      rwa [Real.sq_sqrt (by positivity)] at h5
    linarith [hn₀ n hn]

/-- Hydrodynamic limit, in probability, in a fixed environment. -/
theorem hydrodynamic_limit (S : Setup d g gs g0 a b φ0 C0 p μ0 μ) (hd : 1 ≤ d)
    (h : LimitSol d a b gs g0 ρ Ψ) {T : ℝ} (hT : 0 ≤ T)
    (hprof : ∀ G : C(Torus d, ℝ), ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N => (μ0 N) {η | δ ≤ |empiricalMean G η - macroMean G (ρ 0)|}) atTop (𝓝 0))
    {rt : ℝ → ℝ → Torus d → ℝ} (hr : ∀ A0, 0 ≤ A0 → Homog d g a g0 p ρ Ψ A0 (rt A0))
    (G : C(Torus d, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N => (μ N T) {η | δ ≤ |empiricalMean G η - macroMean G (ρ T)|}) atTop (𝓝 0) := by
  set m₀ := ∫ u, ρ 0 u ∂torusVolume d
  have hm₀ : 0 ≤ m₀ := h.mass_nonneg'
  set L : ℕ := ⌈m₀⌉₊ + 1
  have hL : 0 < L := Nat.succ_pos _
  have hLm : m₀ + 1 ≤ L := by
    simp only [L]; push_cast; linarith [Nat.le_ceil m₀]
  have h1 := S.tendsto_meanSqDist (L := L) (T := T) (h.int_ρ T) (h.ρ_nonneg T)
    (fun k σ => S.tendsto_mode hd h hL hT hprof hr k σ) G
  -- the exceptional sector
  have h2 : Tendsto (fun n : ℕ => (μ0 (n + 1)).real
      {η | 1 ≤ |empiricalMean (mode 0 true) η - macroMean (mode 0 true) (ρ 0)|}) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((hprof (mode 0 true) 1 one_pos).comp (tendsto_add_atTop_nat 1))
    rw [ENNReal.toReal_zero] at this
    exact this
  have h3 : Tendsto (fun n : ℕ => (μ (n + 1) T).real
      {η | δ ≤ |empiricalMean G η - macroMean G (ρ T)|}) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ => (μ0 (n + 1)).real
      {η | 1 ≤ |empiricalMean (mode 0 true) η - macroMean (mode 0 true) (ρ 0)|} +
        (1 / δ ^ 2) * meanSqDist μ L n T (ρ T) G) atTop (𝓝 0) := by
      have := h2.add (h1.const_mul (1 / δ ^ 2))
      rwa [mul_zero, add_zero] at this
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h4
    have hprob := S.prob (n + 1)
    have hprob0 := S.prob0 (n + 1)
    set A : Set (Config d (n + 1)) := {η | δ ≤ |empiricalMean G η - macroMean G (ρ T)|}
    set Sc : Set (Config d (n + 1)) := (sector d (n + 1) (L * (n + 1) ^ d) : Set (Config d (n + 1)))
    have hScm : MeasurableSet Sc := Finset.measurableSet _
    -- conservation of the mass of the sector
    have c1 : (μ (n + 1) T).real Scᶜ = (μ0 (n + 1)).real Scᶜ := by
      rw [measureReal_compl hScm, measureReal_compl hScm]
      have c2 := IsZeroRangeEvolution.secAvg_conserved S.rate.zero (S.evol (n + 1))
        (L * (n + 1) ^ d) (fun _ => 1) hT
      rw [(S.evol (n + 1)).1] at c2
      simp only [secAvg, mul_one] at c2
      rw [sum_mass_sector, sum_mass_sector] at c2
      simp only [probReal_univ, Sc, c2]
    have c3 : Scᶜ ⊆ {η | 1 ≤ |empiricalMean (mode 0 true) η - macroMean (mode 0 true) (ρ 0)|} := by
      intro η hη
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ d := by positivity
      have c4 : L * (n + 1) ^ d < ∑ x, η x := by
        by_contra hcon
        exact hη (Finset.mem_coe.2 (mem_sector.2 (not_lt.1 hcon)))
      have c5 : (L : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d ≤ ∑ x, (η x : ℝ) := by exact_mod_cast c4.le
      have c6 : empiricalMean (mode 0 true) η = (∑ x, (η x : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ d := by
        simp only [empiricalMean, mode_zero_true, one_mul]
      have c7 : macroMean (mode 0 true) (ρ 0) = m₀ := by
        simp only [macroMean, mode_zero_true, one_mul, m₀]
      change 1 ≤ |empiricalMean (mode 0 true) η - macroMean (mode 0 true) (ρ 0)|
      rw [c6, c7]
      have c8 : (L : ℝ) ≤ (∑ x, (η x : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ d := (le_div_iff₀ hn).2 c5
      exact le_trans (by linarith) (le_abs_self _)
    -- Chebyshev on the sector
    have c9 : (μ (n + 1) T).real (Sc ∩ A) ≤ (1 / δ ^ 2) * meanSqDist μ L n T (ρ T) G := by
      have d1 : (μ (n + 1) T).real (Sc ∩ A) =
          sectorMean μ L n T (A.indicator fun _ => 1) := by
        rw [sectorMean, ← integral_indicator_sector, Set.indicator_indicator,
          integral_indicator_const]
        · simp [Sc]
        · exact (Set.to_countable _).measurableSet
      rw [d1, meanSqDist, sectorMean, sectorMean, ← secAvg_const_mul]
      refine secAvg_mono (mass_nonneg _) fun η _ => ?_
      by_cases hA : η ∈ A
      · rw [Set.indicator_of_mem hA]
        have d2 : δ ≤ |empiricalMean G η - macroMean G (ρ T)| := hA
        have d3 := pow_le_pow_left₀ hδ.le d2 2
        rw [sq_abs] at d3
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      · rw [Set.indicator_of_notMem hA]
        positivity
    calc (μ (n + 1) T).real A ≤ (μ (n + 1) T).real (Scᶜ ∪ (Sc ∩ A)) := by
          refine measureReal_mono fun η hη => ?_
          by_cases hS : η ∈ Sc
          · exact Or.inr ⟨hS, hη⟩
          · exact Or.inl hS
      _ ≤ (μ (n + 1) T).real Scᶜ + (μ (n + 1) T).real (Sc ∩ A) := measureReal_union_le _ _
      _ ≤ _ := by
          rw [c1]
          exact add_le_add (measureReal_mono c3) c9
  rw [← tendsto_add_atTop_iff_nat 1]
  have h5 := (ENNReal.tendsto_ofReal h3)
  rw [ENNReal.ofReal_zero] at h5
  refine h5.congr fun n => ?_
  have hprob := S.prob (n + 1)
  exact ofReal_measureReal

end Setup

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
