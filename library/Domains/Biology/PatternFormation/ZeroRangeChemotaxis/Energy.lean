/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.LocalEquilibrium
public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Smoothing

import Mathlib.Tactic

/-!
# Energy identity for Fourier modes of the empirical density

Evolution in time of the mean squared distance between a Fourier mode of the empirical density and a
given function of time, with explicit bounds for the error terms.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ENNReal Real

variable {d N : ℕ} {g : ℕ → ℝ} {gs g0 : ℝ}

/-- Fourier mode `N⁻ᵈ ∑_x η_x mode k σ (x / N)` of the empirical density. -/
noncomputable def densityMode (k : Fin d → ℤ) (σ : Bool) (η : Config d N) : ℝ :=
  (∑ x : Site d N, (η x : ℝ) * mode k σ (siteEmbed x)) / (N : ℝ) ^ d

/-- Fourier mode `N⁻ᵈ ∑_x p_x g(η_x) mode k σ (x / N)` of the exit rates. -/
noncomputable def fluxMode (g : ℕ → ℝ) (p : Site d N → ℝ) (k : Fin d → ℤ) (σ : Bool)
    (η : Config d N) : ℝ :=
  (∑ x : Site d N, flux g p η x * mode k σ (siteEmbed x)) / (N : ℝ) ^ d

section Calculus

/-- The product rule holds for functions given as integrals of interval integrable functions. -/
theorem mul_sub_mul_eq_integral {T : ℝ} (hT : 0 ≤ T) {u v u' v' : ℝ → ℝ}
    (hu : ∀ t ∈ Icc 0 T, u t = u 0 + ∫ s in (0)..t, u' s)
    (hv : ∀ t ∈ Icc 0 T, v t = v 0 + ∫ s in (0)..t, v' s)
    (hu' : IntervalIntegrable u' volume 0 T) (hv' : IntervalIntegrable v' volume 0 T) :
    u T * v T - u 0 * v 0 = ∫ s in (0)..T, (u' s * v s + u s * v' s) := by
  set U : ℝ → ℝ := fun t => u 0 + ∫ s in (0)..t, u' s
  set V : ℝ → ℝ := fun t => v 0 + ∫ s in (0)..t, v' s
  have hac : ∀ {w' : ℝ → ℝ} (c : ℝ), IntervalIntegrable w' volume 0 T →
      AbsolutelyContinuousOnInterval (fun t => c + ∫ s in (0)..t, w' s) 0 T := by
    intro w' c hw
    have h1 := hw.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 T :=
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h2.add h1
  have hU := hac (u 0) hu'
  have hV := hac (v 0) hv'
  have h1 := hU.integral_deriv_mul_eq_sub hV
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have hT' : T ∈ Icc 0 T := right_mem_Icc.2 hT
  rw [hu T hT', hv T hT']
  have e0 : u 0 * v 0 = (u 0 + ∫ s in (0)..(0 : ℝ), u' s) * (v 0 + ∫ s in (0)..(0 : ℝ), v' s) := by
    simp
  conv_lhs => rw [e0]
  rw [← h1]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hu'.ae_hasDerivAt_integral, hv'.ae_hasDerivAt_integral] with s h2 h3 hs
  have hs' : s ∈ uIcc 0 T := uIoc_subset_uIcc hs
  have hs'' : s ∈ Icc 0 T := by rwa [uIcc_of_le hT] at hs'
  have d1 : deriv (fun t => u 0 + ∫ s in (0)..t, u' s) s = u' s :=
    ((h2 hs' 0 (by simp)).const_add _).deriv
  have d2 : deriv (fun t => v 0 + ∫ s in (0)..t, v' s) s = v' s :=
    ((h3 hs' 0 (by simp)).const_add _).deriv
  rw [d1, d2, hu s hs'', hv s hs'']

end Calculus

section Generator

variable {p : Site d N → ℝ}

private theorem zeroRangeGen_eq [NeZero N] (hN : 3 ≤ N) (F : Config d N → ℝ) (η : Config d N) :
    zeroRangeGen g p F η = ∑ x : Site d N, (N : ℝ) ^ 2 * flux g p η x * ∑ i : Fin d,
      ((F (jumpConfig η x (x + Pi.single i 1)) - F η) +
        (F (jumpConfig η x (x - Pi.single i 1)) - F η)) := by
  unfold zeroRangeGen
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 := sum_neighbour hN x fun y => F (jumpConfig η x y) - F η
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [flux]
  ring

private theorem densityMode_jumpConfig (k : Fin d → ℤ) (σ : Bool) {η : Config d N} {x : Site d N}
    (h : η x ≠ 0)
    (y : Site d N) :
    densityMode k σ (jumpConfig η x y) =
      densityMode k σ η + (mode k σ (siteEmbed y) - mode k σ (siteEmbed x)) / (N : ℝ) ^ d := by
  have key : ∀ (ξ : Config d N) (z : Site d N), densityMode k σ (ξ + Pi.single z 1) =
      densityMode k σ ξ + mode k σ (siteEmbed z) / (N : ℝ) ^ d := by
    intro ξ z
    rw [densityMode, densityMode, ← add_div]
    congr 1
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hw
      simp [Pi.single_eq_of_ne hw]
    · simp
  conv_lhs => rw [← sub_single_add_single h, jumpConfig_add_single, key]
  conv_rhs => rw [← sub_single_add_single h, key]
  ring

variable [NeZero N]

private theorem sum_mode_neighbour (k : Fin d → ℤ) (σ : Bool) (x : Site d N) :
    ∑ i : Fin d, ((mode k σ (siteEmbed (x + Pi.single i 1)) - mode k σ (siteEmbed x)) +
      (mode k σ (siteEmbed (x - Pi.single i 1)) - mode k σ (siteEmbed x))) =
      -(symbN N k / (N : ℝ) ^ 2) * mode k σ (siteEmbed x) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 : ∀ i : Fin d, (mode k σ (siteEmbed (x + Pi.single i 1)) - mode k σ (siteEmbed x)) +
      (mode k σ (siteEmbed (x - Pi.single i 1)) - mode k σ (siteEmbed x)) =
      -(2 * (1 - Real.cos (2 * π * k i / N))) * mode k σ (siteEmbed x) := by
    intro i
    have := mode_add_add_mode_sub k σ (siteEmbed x) (siteEmbed (Pi.single i 1 : Site d N))
    rw [mFourier_siteEmbed_single_re] at this
    rw [siteEmbed_add, siteEmbed_sub]
    linarith
  simp only [h1, ← Finset.sum_mul, Finset.sum_neg_distrib, symbN]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]

private theorem zeroRangeGen_densityMode (hN : 3 ≤ N) (hg : g 0 = 0) (k : Fin d → ℤ) (σ : Bool)
    (η : Config d N) :
    zeroRangeGen g p (densityMode k σ) η = -symbN N k * fluxMode g p k σ η := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [zeroRangeGen_eq hN, fluxMode, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : η x = 0
  · simp [flux, hx, hg]
  · simp only [densityMode_jumpConfig k σ hx, add_sub_cancel_left, ← add_div, ← Finset.sum_div]
    rw [sum_mode_neighbour]
    field_simp

/-- Sum over sites `x` and the `2d` unit directions of `N² p x g (η x)` times the squared
change in `mode k σ` along that step divided by `N ^ (2 * d)`. Opposite directions count separately
even when they lead to the same site. For `N ≥ 3` and `g 0 = 0` this is the sum of the jump rates
times the squared increments of `densityMode k σ` over nearest-neighbour jumps from `η`. -/
private noncomputable def modeVariation (g : ℕ → ℝ) (p : Site d N → ℝ) (k : Fin d → ℤ) (σ : Bool)
    (η : Config d N) : ℝ :=
  ∑ x : Site d N, (N : ℝ) ^ 2 * flux g p η x * ∑ i : Fin d,
    (((mode k σ (siteEmbed (x + Pi.single i 1)) - mode k σ (siteEmbed x)) / (N : ℝ) ^ d) ^ 2 +
      ((mode k σ (siteEmbed (x - Pi.single i 1)) - mode k σ (siteEmbed x)) / (N : ℝ) ^ d) ^ 2)

private theorem zeroRangeGen_densityMode_sq (hN : 3 ≤ N) (hg : g 0 = 0) (k : Fin d → ℤ) (σ : Bool)
    (η : Config d N) :
    zeroRangeGen g p (fun η => densityMode k σ η ^ 2) η =
      -2 * symbN N k * (densityMode k σ η * fluxMode g p k σ η) + modeVariation g p k σ η := by
  have h1 := zeroRangeGen_densityMode (p := p) hN hg k σ η
  have h2 : -2 * symbN N k * (densityMode k σ η * fluxMode g p k σ η) =
      2 * densityMode k σ η * zeroRangeGen g p (densityMode k σ) η := by rw [h1]; ring
  rw [h2, zeroRangeGen_eq hN, zeroRangeGen_eq hN, Finset.mul_sum, modeVariation,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : η x = 0
  · simp [flux, hx, hg]
  · simp only [densityMode_jumpConfig k σ hx, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private theorem modeVariation_nonneg (hg : IsRate g gs g0) (hp0 : ∀ x, 0 ≤ p x) (k : Fin d → ℤ)
    (σ : Bool) (η : Config d N) : 0 ≤ modeVariation g p k σ η :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (sq_nonneg _) (flux_nonneg hg hp0 η x))
    (Finset.sum_nonneg fun i _ => by positivity)

private theorem modeVariation_le (hg : IsRate g gs g0) (hp0 : ∀ x, 0 ≤ p x) (k : Fin d → ℤ)
    (σ : Bool) (η : Config d N) :
    modeVariation g p k σ η ≤ 2 * symb k * (∑ x, flux g p η x) / ((N : ℝ) ^ d) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 : ∀ (x : Site d N) (i : Fin d),
      ((mode k σ (siteEmbed (x + Pi.single i 1)) - mode k σ (siteEmbed x)) / (N : ℝ) ^ d) ^ 2 +
      ((mode k σ (siteEmbed (x - Pi.single i 1)) - mode k σ (siteEmbed x)) / (N : ℝ) ^ d) ^ 2 ≤
      2 * (2 * π * k i) ^ 2 / ((N : ℝ) ^ 2 * ((N : ℝ) ^ d) ^ 2) := by
    intro x i
    have h2 : ∀ {D : ℝ}, |D| ≤ 2 * π * |(k i : ℝ)| / N →
        (D / (N : ℝ) ^ d) ^ 2 ≤ (2 * π * k i) ^ 2 / ((N : ℝ) ^ 2 * ((N : ℝ) ^ d) ^ 2) := by
      intro D hD
      have h3 := pow_le_pow_left₀ (abs_nonneg _) hD 2
      rw [sq_abs, div_pow, mul_pow, sq_abs, ← mul_pow] at h3
      rw [div_pow, ← div_div]
      exact div_le_div_of_nonneg_right h3 (by positivity)
    have h4 := h2 ((abs_mode_add_sub_le k σ (siteEmbed x)
      (siteEmbed (Pi.single i 1 : Site d N))).trans
        (norm_mFourier_siteEmbed_single_sub_one_le k i))
    have h5 : |mode k σ (siteEmbed (x - Pi.single i 1)) - mode k σ (siteEmbed x)| ≤
        2 * π * |(k i : ℝ)| / N := by
      have h6 := (abs_mode_add_sub_le k σ (siteEmbed (x - Pi.single i 1))
        (siteEmbed (Pi.single i 1 : Site d N))).trans
          (norm_mFourier_siteEmbed_single_sub_one_le k i)
      rw [← siteEmbed_add, sub_add_cancel, abs_sub_comm] at h6
      exact h6
    have h7 := h2 h5
    rw [siteEmbed_add]
    calc _ ≤ (2 * π * k i) ^ 2 / ((N : ℝ) ^ 2 * ((N : ℝ) ^ d) ^ 2) +
          (2 * π * k i) ^ 2 / ((N : ℝ) ^ 2 * ((N : ℝ) ^ d) ^ 2) := add_le_add h4 h7
      _ = _ := by ring
  calc modeVariation g p k σ η ≤ ∑ x : Site d N, (N : ℝ) ^ 2 * flux g p η x *
        ∑ i : Fin d, 2 * (2 * π * k i) ^ 2 / ((N : ℝ) ^ 2 * ((N : ℝ) ^ d) ^ 2) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => h1 x i) (mul_nonneg (sq_nonneg _) (flux_nonneg hg hp0 η x))
    _ = 2 * symb k * (∑ x, flux g p η x) / ((N : ℝ) ^ d) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, symb]
        field_simp

private theorem sum_flux_le (hg : IsRate g gs g0) {b : ℝ} (hp0 : ∀ x, 0 ≤ p x) (hpb : ∀ x, p x ≤ b)
    {Q : ℕ} {L : ℝ} (hQ : (Q : ℝ) ≤ L * (N : ℝ) ^ d) {η : Config d N} (hη : η ∈ sector d N Q) :
    ∑ x, flux g p η x ≤ b * gs * L * (N : ℝ) ^ d := by
  have hb : 0 ≤ b := (hp0 (fun _ => 0)).trans (hpb _)
  have hgs := hg.lip_pos.le
  have h2 : ((∑ x, η x : ℕ) : ℝ) ≤ Q := Nat.cast_le.2 (mem_sector.1 hη)
  push_cast at h2
  calc ∑ x, flux g p η x ≤ ∑ x, b * gs * (η x : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [flux, mul_assoc]
        exact mul_le_mul (hpb x) (hg.le_mul _) (hg.nonneg _) hb
    _ = b * gs * ∑ x, (η x : ℝ) := by rw [Finset.mul_sum]
    _ ≤ b * gs * (L * (N : ℝ) ^ d) := mul_le_mul_of_nonneg_left (h2.trans hQ) (by positivity)
    _ = b * gs * L * (N : ℝ) ^ d := by ring

/-- With at most `L N ^ d` particles, `|densityMode k σ η|` is at most `L`. -/
theorem abs_densityMode_le (k : Fin d → ℤ) (σ : Bool) {Q : ℕ} {L : ℝ}
    (hQ : (Q : ℝ) ≤ L * (N : ℝ) ^ d)
    {η : Config d N} (hη : η ∈ sector d N Q) : |densityMode k σ η| ≤ L := by
  have hn : (0 : ℝ) < (N : ℝ) ^ d := by have := NeZero.pos N; positivity
  have h2 : ((∑ x, η x : ℕ) : ℝ) ≤ Q := Nat.cast_le.2 (mem_sector.1 hη)
  push_cast at h2
  rw [densityMode, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun x _ => ?_)
    (h2.trans hQ))
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_mode_le _ _ _)

/-- With at most `L N ^ d` particles and `0 ≤ p ≤ b`, `|fluxMode g p k σ η|` is at most `b gs L`. -/
theorem abs_fluxMode_le (hg : IsRate g gs g0) {b : ℝ} (hp0 : ∀ x, 0 ≤ p x) (hpb : ∀ x, p x ≤ b)
    (k : Fin d → ℤ) (σ : Bool) {Q : ℕ} {L : ℝ} (hQ : (Q : ℝ) ≤ L * (N : ℝ) ^ d) {η : Config d N}
    (hη : η ∈ sector d N Q) : |fluxMode g p k σ η| ≤ b * gs * L := by
  have hn : (0 : ℝ) < (N : ℝ) ^ d := by have := NeZero.pos N; positivity
  rw [fluxMode, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun x _ => ?_)
    (sum_flux_le hg hp0 hpb hQ hη))
  rw [abs_mul, abs_of_nonneg (flux_nonneg hg hp0 η x)]
  exact mul_le_of_le_one_right (flux_nonneg hg hp0 η x) (abs_mode_le _ _ _)

end Generator

section Evolution

variable {p : Site d N → ℝ} {μ0 : Measure (Config d N)} {μ : ℝ → Measure (Config d N)}
  [∀ t, IsProbabilityMeasure (μ t)]

/-- Along a zero-range evolution, sums over a sector are integrable on `[0, t]` for `t ≥ 0`. -/
theorem IsZeroRangeEvolution.intervalIntegrable_secAvg (h : IsZeroRangeEvolution g p μ0 μ) (Q : ℕ)
    (F : Config d N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => secAvg (mass (μ s)) Q F) volume 0 t :=
  ((IsZeroRangeEvolution.continuousOn_secAvg h Q F).mono
    (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable

-- Integrated forward equation on a sector.
private theorem IsZeroRangeEvolution.secAvg_eq (hg : g 0 = 0) (h : IsZeroRangeEvolution g p μ0 μ)
    (Q : ℕ) (F : Config d N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    secAvg (mass (μ t)) Q F = secAvg (mass (μ 0)) Q F +
      ∫ s in (0)..t, secAvg (mass (μ s)) Q (zeroRangeGen g p F) := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((IsZeroRangeEvolution.continuousOn_secAvg h Q F).mono Icc_subset_Ici_self)
    (fun s hs => IsZeroRangeEvolution.hasDerivAt_secAvg hg h Q F hs.1)
    (IsZeroRangeEvolution.intervalIntegrable_secAvg h Q (zeroRangeGen g p F) ht)
  rw [h1]
  ring

/-- If `g 0 = 0`, sector sums of a function of the number of particles are constant in time. -/
theorem IsZeroRangeEvolution.secAvg_conserved (hg : g 0 = 0) (h : IsZeroRangeEvolution g p μ0 μ)
    (Q : ℕ) (F : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    secAvg (mass (μ t)) Q (fun η => F (∑ x, η x)) =
      secAvg (mass (μ 0)) Q (fun η => F (∑ x, η x)) := by
  rw [IsZeroRangeEvolution.secAvg_eq hg h Q _ ht]
  have h1 : zeroRangeGen g p (fun η => F (∑ x, η x)) = fun _ => 0 := by
    funext η
    unfold zeroRangeGen
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hx : η x = 0
    · simp [hx, hg]
    · simp only [sum_jumpConfig hx, sub_self, mul_zero]
  simp [h1, secAvg]

variable [NeZero N]

/-- Energy identity, for `N ≥ 3`, of one mode against a given function, up to an explicit error. -/
theorem IsZeroRangeEvolution.abs_mode_energy_le (hN : 3 ≤ N) (hg : IsRate g gs g0) {b : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hpb : ∀ x, p x ≤ b) (h : IsZeroRangeEvolution g p μ0 μ) {Q : ℕ} {L : ℝ}
    (hL : 0 ≤ L) (hQ : (Q : ℝ) ≤ L * (N : ℝ) ^ d) (k : Fin d → ℤ) (σ : Bool) {T : ℝ} (hT : 0 ≤ T)
    {r ψ : ℝ → ℝ} {R' : ℝ} (hr : ∀ t ∈ Icc 0 T, r t = r 0 - symb k * ∫ s in (0)..t, ψ s)
    (hψ : IntervalIntegrable ψ volume 0 T) (hR : ∀ t ∈ Icc 0 T, |r t| ≤ R') :
    |secAvg (mass (μ T)) Q (fun η => (densityMode k σ η - r T) ^ 2) -
      secAvg (mass (μ 0)) Q (fun η => (densityMode k σ η - r 0) ^ 2) +
      2 * symb k * ∫ s in (0)..T, secAvg (mass (μ s)) Q
        (fun η => (densityMode k σ η - r s) * (fluxMode g p k σ η - ψ s))| ≤
      T * (2 * |symb k - symbN N k| * ((L + R') * (b * gs * L)) +
        2 * symb k * (b * gs * L) / (N : ℝ) ^ d) := by
  have hn : (0 : ℝ) < (N : ℝ) ^ d := by have := NeZero.pos N; positivity
  have hb : 0 ≤ b := (hp0 (fun _ => 0)).trans (hpb _)
  have hgs := hg.lip_pos.le
  have hm1 : ∀ s, ∑ η ∈ sector d N Q, mass (μ s) η ≤ 1 := fun s => by
    rw [sum_mass_sector]; exact measureReal_le_one
  set lN := symbN N k
  set lam := symb k
  set M₀ : ℝ := secAvg (mass (μ 0)) Q fun _ => 1
  have hMass : ∀ t, 0 ≤ t → secAvg (mass (μ t)) Q (fun _ => 1) = M₀ := fun t ht =>
    IsZeroRangeEvolution.secAvg_conserved hg.zero h Q (fun _ => 1) ht
  set x₁ : ℝ → ℝ := fun t => secAvg (mass (μ t)) Q (densityMode k σ)
  set x₂ : ℝ → ℝ := fun t => secAvg (mass (μ t)) Q fun η => densityMode k σ η ^ 2
  set y₁ : ℝ → ℝ := fun t => secAvg (mass (μ t)) Q (fluxMode g p k σ)
  set z₁ : ℝ → ℝ := fun t => secAvg (mass (μ t)) Q fun η => densityMode k σ η * fluxMode g p k σ η
  set γ₁ : ℝ → ℝ := fun t => secAvg (mass (μ t)) Q (modeVariation g p k σ)
  have hx₁ : ∀ t ∈ Icc 0 T, x₁ t = x₁ 0 + ∫ s in (0)..t, -lN * y₁ s := by
    intro t ht
    have h1 := IsZeroRangeEvolution.secAvg_eq hg.zero h Q (densityMode k σ) ht.1
    rw [show zeroRangeGen g p (densityMode k σ) = fun η => -lN * fluxMode g p k σ η from
      funext fun η => zeroRangeGen_densityMode hN hg.zero k σ η] at h1
    simpa only [secAvg_const_mul] using h1
  have hx₂ : x₂ T = x₂ 0 + ∫ s in (0)..T, (-2 * lN * z₁ s + γ₁ s) := by
    have h1 := IsZeroRangeEvolution.secAvg_eq hg.zero h Q (fun η => densityMode k σ η ^ 2) hT
    rw [show zeroRangeGen g p (fun η => densityMode k σ η ^ 2) = fun η =>
      -2 * lN * (densityMode k σ η * fluxMode g p k σ η) + modeVariation g p k σ η from
      funext fun η => zeroRangeGen_densityMode_sq hN hg.zero k σ η] at h1
    simpa only [secAvg_add, secAvg_const_mul] using h1
  have hr' : ∀ t ∈ Icc 0 T, r t = r 0 + ∫ s in (0)..t, -lam * ψ s := by
    intro t ht
    rw [hr t ht, intervalIntegral.integral_const_mul]
    ring
  have iy := IsZeroRangeEvolution.intervalIntegrable_secAvg h Q (fluxMode g p k σ) hT
  have ix := IsZeroRangeEvolution.intervalIntegrable_secAvg h Q (densityMode k σ) hT
  have iz := IsZeroRangeEvolution.intervalIntegrable_secAvg h Q
    (fun η => densityMode k σ η * fluxMode g p k σ η) hT
  have ig := IsZeroRangeEvolution.intervalIntegrable_secAvg h Q (modeVariation g p k σ) hT
  have hrx := mul_sub_mul_eq_integral hT hr' hx₁ (hψ.const_mul _) (iy.const_mul _)
  have hrr := mul_sub_mul_eq_integral hT hr' hr' (hψ.const_mul _) (hψ.const_mul _)
  -- continuity of the comparison function
  have hrc : ContinuousOn r (uIcc 0 T) := by
    have h1 : ContinuousOn (fun t => r 0 + ∫ s in (0)..t, -lam * ψ s) (uIcc 0 T) :=
      continuousOn_const.add
        (intervalIntegral.continuousOn_primitive_interval' (hψ.const_mul _) (by simp))
    refine h1.congr fun t ht => hr' t ?_
    rwa [uIcc_of_le hT] at ht
  have hx₁c : ContinuousOn x₁ (uIcc 0 T) :=
    (IsZeroRangeEvolution.continuousOn_secAvg h Q _).mono
      (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)
  have hexp : ∀ (t c e : ℝ) (_ : 0 ≤ t), secAvg (mass (μ t)) Q
      (fun η => (densityMode k σ η - c) * (fluxMode g p k σ η - e)) =
      z₁ t - e * x₁ t - c * y₁ t + c * e * M₀ := by
    intro t c e ht
    have e1 : (fun η : Config d N => (densityMode k σ η - c) * (fluxMode g p k σ η - e)) = fun η =>
        (densityMode k σ η * fluxMode g p k σ η - e * densityMode k σ η - c * fluxMode g p k σ η) +
          c * e * 1 := by
      funext η; ring
    rw [e1, secAvg_add, secAvg_sub, secAvg_sub, secAvg_const_mul, secAvg_const_mul,
      secAvg_const_mul, hMass t ht]
  have hexp2 : ∀ (t c : ℝ) (_ : 0 ≤ t),
      secAvg (mass (μ t)) Q (fun η => (densityMode k σ η - c) ^ 2) =
      x₂ t - 2 * (c * x₁ t) + c * c * M₀ := by
    intro t c ht
    have e1 : (fun η : Config d N => (densityMode k σ η - c) ^ 2) = fun η =>
        (densityMode k σ η ^ 2 - 2 * c * densityMode k σ η) + c * c * 1 := by
      funext η; ring
    rw [e1, secAvg_add, secAvg_sub, secAvg_const_mul, secAvg_const_mul, hMass t ht]
    ring
  have hJ : ∫ s in (0)..T, secAvg (mass (μ s)) Q
      (fun η => (densityMode k σ η - r s) * (fluxMode g p k σ η - ψ s)) =
      ∫ s in (0)..T, (z₁ s - ψ s * x₁ s - r s * y₁ s + r s * ψ s * M₀) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    exact hexp s (r s) (ψ s) hs.1
  have iψx := hψ.mul_continuousOn hx₁c
  have irψ := hψ.continuousOn_mul hrc
  have iry := iy.continuousOn_mul hrc
  -- the error integrand
  set E : ℝ → ℝ := fun s => 2 * (lam - lN) * (z₁ s - r s * y₁ s) + γ₁ s
  have key : secAvg (mass (μ T)) Q (fun η => (densityMode k σ η - r T) ^ 2) -
      secAvg (mass (μ 0)) Q (fun η => (densityMode k σ η - r 0) ^ 2) +
      2 * lam * ∫ s in (0)..T, secAvg (mass (μ s)) Q
        (fun η => (densityMode k σ η - r s) * (fluxMode g p k σ η - ψ s)) = ∫ s in (0)..T, E s := by
    rw [hexp2 T _ hT, hexp2 0 _ le_rfl, hJ, hx₂]
    have e1 : ∫ s in (0)..T, E s = ((∫ s in (0)..T, (-2 * lN * z₁ s + γ₁ s)) -
        2 * ∫ s in (0)..T, (-lam * ψ s * x₁ s + r s * (-lN * y₁ s))) +
        M₀ * (∫ s in (0)..T, (-lam * ψ s * r s + r s * (-lam * ψ s))) +
        2 * lam * ∫ s in (0)..T, (z₁ s - ψ s * x₁ s - r s * y₁ s + r s * ψ s * M₀) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      have i1 : IntervalIntegrable (fun s => -2 * lN * z₁ s + γ₁ s) volume 0 T :=
        (iz.const_mul _).add ig
      have i2 : IntervalIntegrable (fun s => 2 * (-lam * ψ s * x₁ s + r s * (-lN * y₁ s)))
          volume 0 T := by
        have := ((iψx.const_mul (-lam)).add (iry.const_mul (-lN))).const_mul 2
        refine this.congr fun s _ => ?_
        ring
      have i3 : IntervalIntegrable (fun s => M₀ * (-lam * ψ s * r s + r s * (-lam * ψ s)))
          volume 0 T := by
        have := irψ.const_mul (M₀ * (-2 * lam))
        refine this.congr fun s _ => ?_
        ring
      have i4 : IntervalIntegrable (fun s => 2 * lam * (z₁ s - ψ s * x₁ s - r s * y₁ s +
          r s * ψ s * M₀)) volume 0 T :=
        (((iz.sub iψx).sub iry).add (irψ.mul_const _)).const_mul _
      rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_add (i1.sub i2) i3,
        ← intervalIntegral.integral_add ((i1.sub i2).add i3) i4]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [E]
      ring
    rw [e1, ← hrx, ← hrr]
    ring
  rw [key]
  -- bound of the error integrand
  have hEb : ∀ s ∈ uIoc 0 T, ‖E s‖ ≤ 2 * |lam - lN| * ((L + R') * (b * gs * L)) +
      2 * lam * (b * gs * L) / (N : ℝ) ^ d := by
    intro s hs
    rw [uIoc_of_le hT] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hs' : s ∈ Icc 0 T := ⟨hs0, hs.2⟩
    have hRs := hR s hs'
    have hR0 : 0 ≤ R' := (abs_nonneg _).trans hRs
    have h1 : z₁ s - r s * y₁ s =
        secAvg (mass (μ s)) Q fun η => (densityMode k σ η - r s) * fluxMode g p k σ η := by
      have e1 : (fun η : Config d N => (densityMode k σ η - r s) * fluxMode g p k σ η) = fun η =>
          densityMode k σ η * fluxMode g p k σ η - r s * fluxMode g p k σ η := by
        funext η; ring
      rw [e1, secAvg_sub, secAvg_const_mul]
    have h2 : |z₁ s - r s * y₁ s| ≤ (L + R') * (b * gs * L) := by
      rw [h1]
      refine (abs_secAvg_le (F' := fun _ => (L + R') * (b * gs * L)) (mass_nonneg _)
        fun η hη => ?_).trans (secAvg_const_le (hm1 s) (by positivity))
      rw [abs_mul]
      refine mul_le_mul ?_ (abs_fluxMode_le hg hp0 hpb k σ hQ hη) (abs_nonneg _) (by positivity)
      exact (abs_sub _ _).trans (add_le_add (abs_densityMode_le k σ hQ hη) hRs)
    have h3 : |γ₁ s| ≤ 2 * lam * (b * gs * L) / (N : ℝ) ^ d := by
      have hlam := symb_nonneg k
      refine (abs_secAvg_le (F' := fun _ => 2 * lam * (b * gs * L) / (N : ℝ) ^ d) (mass_nonneg _)
        fun η hη => ?_).trans (secAvg_const_le (hm1 s) (by positivity))
      rw [abs_of_nonneg (modeVariation_nonneg hg hp0 k σ η)]
      refine (modeVariation_le hg hp0 k σ η).trans ?_
      have h4 := sum_flux_le hg hp0 hpb hQ hη
      rw [div_le_div_iff₀ (by positivity) hn]
      have h5 : 2 * lam * ∑ x, flux g p η x ≤ 2 * lam * (b * gs * L * (N : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 := mul_le_mul_of_nonneg_right h5 hn.le
      refine h6.trans (le_of_eq ?_)
      ring
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ h3)
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hEb
  rw [sub_zero, abs_of_nonneg hT, Real.norm_eq_abs] at h1
  linarith

end Evolution

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
