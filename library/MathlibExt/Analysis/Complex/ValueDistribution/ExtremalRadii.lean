/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.ExtremalSequence
public import MathlibExt.Analysis.Complex.ValueDistribution.PolyaPeaks
public import Mathlib.Analysis.Complex.ValueDistribution.Cartan

import Mathlib.Tactic.Linarith

/-!
# Radii of controlled growth for functions of finite order

The characteristic function of a non-constant meromorphic function tends to infinity. If its order
is finite and equal to `ρ`, there is a sequence of radii along which it grows at most with exponent
`ρ`: these are Pólya peaks of the characteristic function.
-/

public section

open MeasureTheory Metric Real Set Filter Topology MeromorphicOn

namespace ValueDistribution

variable {F : ℂ → ℂ}

-- The logarithmic counting function of a non-negative divisor with positive value at the origin is
-- at least `log r`.
theorem log_le_logCounting {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D) (h0 : 0 < D 0) {r : ℝ}
    (hr : 1 ≤ r) : Real.log r ≤ D.logCounting r := by
  classical
  have h1 : Function.locallyFinsuppWithin.single (0 : ℂ) (1 : ℤ) ≤ D := by
    intro z
    change Function.locallyFinsuppWithin.single (0 : ℂ) (1 : ℤ) z ≤ D z
    rw [Function.locallyFinsuppWithin.single_apply]
    split_ifs with hz
    · rw [hz]
      omega
    · exact hD z
  have h2 := Function.locallyFinsuppWithin.logCounting_le h1 hr
  have h3 : ‖(0 : ℂ)‖ ≤ r := by
    rw [norm_zero]
    linarith
  rwa [Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const h3, norm_zero,
    Real.log_zero, sub_zero, Int.cast_one, one_mul] at h2

/-- The characteristic function of a non-constant meromorphic function `F` tends to infinity;
non-constant means here that no function `F - b` vanishes identically near a point. -/
theorem tendsto_characteristic_atTop (hF : Meromorphic F)
    (hord : ∀ b z, meromorphicOrderAt (fun z ↦ F z - b) z ≠ ⊤) :
    Tendsto (characteristic F ⊤) atTop atTop := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ r, 1 ≤ r → Real.log r - C ≤ characteristic F ⊤ r := by
    have hF0 : meromorphicOrderAt F 0 ≠ ⊤ := by simpa using hord 0 0
    rcases lt_or_ge (meromorphicOrderAt F 0) 0 with h | h
    · -- a pole at the origin
      refine ⟨0, fun r hr ↦ ?_⟩
      have h1 : 0 < (divisor F univ)⁻ 0 := by
        rw [Function.locallyFinsuppWithin.negPart_apply, negPart_pos_iff,
          divisor_apply (fun z _ ↦ hF z) (mem_univ 0)]
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hF0
        rw [← hn] at h ⊢
        exact_mod_cast h
      have h2 := log_le_logCounting (negPart_nonneg (divisor F univ)) h1 hr
      have h3 : 0 ≤ proximity F ⊤ r := proximity_nonneg _
      rw [characteristic, Pi.add_apply, logCounting_top]
      linarith
    · -- a finite limit value at the origin
      obtain ⟨c, hc⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hF 0)).2 h
      have hFc : Meromorphic fun z ↦ F z - c := hF.sub (Meromorphic.const c)
      have h1 : Tendsto (fun z ↦ F z - c) (𝓝[≠] 0) (𝓝 0) := by simpa using hc.sub_const c
      have h2 := (tendsto_zero_iff_meromorphicOrderAt_pos (hFc 0)).1 h1
      have h3 : 0 < (divisor (fun z ↦ F z - c) univ)⁺ 0 := by
        rw [Function.locallyFinsuppWithin.posPart_apply, posPart_pos_iff,
          divisor_apply (fun z _ ↦ hFc z) (mem_univ 0)]
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (hord c 0)
        rw [← hn] at h2 ⊢
        exact_mod_cast h2
      obtain ⟨C, hC0, hC⟩ := exists_forall_proximity_add_le hF c
      refine ⟨C, fun r hr ↦ ?_⟩
      obtain ⟨-, h4, -, -, -, h5⟩ := hC r hr
      have h6 := log_le_logCounting (posPart_nonneg (divisor (fun z ↦ F z - c) univ)) h3 hr
      rw [← logCounting_zero] at h6
      linarith
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-C) Real.tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop 1] with r hr
  linarith [hC r hr]

/-- **Radii of controlled growth.** Let `F` be a non-constant meromorphic function with
characteristic function `T` such that the upper limit of `log T (exp s) / s` as `s → ∞` is `ρ`, and
such that for every `ε > 0` the sum of the proximity functions to the points of some finite set of
complex numbers is at least `(2 - ε) * T` for large radii. Then there is an extremal sequence for
`F` with exponent `ρ`. -/
theorem exists_isExtremalSequence (hF : Meromorphic F)
    (hord : ∀ b z, meromorphicOrderAt (fun z ↦ F z - b) z ≠ ⊤) {ρ : ℝ}
    (hup : ∀ η > 0, ∀ᶠ s in atTop, Real.log (characteristic F ⊤ (exp s)) ≤ (ρ + η) * s)
    (hlow : ∀ η > 0, ∃ᶠ s in atTop, (ρ - η) * s ≤ Real.log (characteristic F ⊤ (exp s)))
    (hdef : ∀ ε > 0, ∃ A : Finset ℂ, ∀ᶠ R in atTop,
      (2 - ε) * characteristic F ⊤ R ≤ ∑ c ∈ A, proximity F (c : WithTop ℂ) R) :
    ∃ r : ℕ → ℝ, IsExtremalSequence F ρ r := by
  have hT := tendsto_characteristic_atTop hF hord
  have hmono : ∀ s t : ℝ, s ≤ t → characteristic F ⊤ (exp s) ≤ characteristic F ⊤ (exp t) :=
    fun s t hst ↦ characteristic_monotoneOn hF (exp_pos s) (exp_pos t) (Real.exp_le_exp.2 hst)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → 1 ≤ characteristic F ⊤ (exp s) := by
    have h1 := (hT.comp Real.tendsto_exp_atTop).eventually_ge_atTop 1
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 h1
    exact ⟨s₀, hs₀⟩
  have hbdd : ∀ b, BddAbove ((fun s ↦ Real.log (characteristic F ⊤ (exp s))) '' Icc s₀ b) := by
    intro b
    refine ⟨Real.log (characteristic F ⊤ (exp b)), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact Real.log_le_log (by linarith [hs₀ s hs.1]) (hmono s b hs.2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpeak (k : ℕ) : ∃ s : ℝ, max (k : ℝ) (s₀ + (k + 1)) ≤ s ∧ ∀ u, |u| ≤ (k : ℝ) + 1 →
      Real.log (characteristic F ⊤ (exp (s + u))) ≤
        Real.log (characteristic F ⊤ (exp s)) + ρ * u + Real.log 2 := by
    obtain ⟨s, hs, hsu⟩ := frequently_atTop.1 (frequently_forall_abs_le_add_le hbdd hup hlow
      (a := (k : ℝ) + 1) (by positivity) hlog2) (max (k : ℝ) (s₀ + (k + 1)))
    exact ⟨s, hs, hsu⟩
  choose s hs hsu using hpeak
  have hs1 (k : ℕ) : (k : ℝ) ≤ s k := (le_max_left _ _).trans (hs k)
  have hs2 (k : ℕ) : s₀ + (k + 1) ≤ s k := (le_max_right _ _).trans (hs k)
  have hk0 (k : ℕ) : (0 : ℝ) ≤ k := k.cast_nonneg
  have hTk (k : ℕ) : 1 ≤ characteristic F ⊤ (exp (s k)) :=
    hs₀ _ (by linarith [hs2 k, hk0 k])
  have hrad : Tendsto (fun k ↦ exp (s k)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_atTop_mono hs1 tendsto_natCast_atTop_atTop)
  refine ⟨fun k ↦ exp (s k), ⟨hF, hord, hrad, hT.comp hrad, fun R ↦ ?_⟩, fun k ↦ exp_pos _,
    fun k ↦ by linarith [hTk k], hdef⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with k hk u hu
  have hk' : |u| ≤ (k : ℝ) + 1 := by linarith
  have h1 := hsu k u hk'
  have h2 : 1 ≤ characteristic F ⊤ (exp (s k + u)) :=
    hs₀ _ (by linarith [hs2 k, (abs_le.1 hk').1])
  have h3 : 0 < characteristic F ⊤ (exp (s k)) := by linarith [hTk k]
  rw [← Real.exp_add]
  have h4 : 2 * exp (ρ * u) * characteristic F ⊤ (exp (s k)) =
      exp (Real.log (characteristic F ⊤ (exp (s k))) + ρ * u + Real.log 2) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log h3, Real.exp_log two_pos]
    ring
  rw [h4, ← Real.exp_log (by linarith : 0 < characteristic F ⊤ (exp (s k + u)))]
  exact Real.exp_le_exp.2 h1

end ValueDistribution
