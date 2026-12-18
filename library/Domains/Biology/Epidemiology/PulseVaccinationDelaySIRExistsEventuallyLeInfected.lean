/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PulseVaccinationDelaySIR

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Persistence of the infection in an SIR model with pulse vaccination and distributed delay

For the SIR model with pulse vaccination and distributed time delay of Gao, Teng, Nieto and
Torres (2007) (`Domains.Biology.Epidemiology.PulseVaccinationDelaySIR`), this module proves
Theorem 2: for admissible parameters with `R_* = (1 - θ) e^{-μh} R* > 1`, the infected
fraction persists uniformly for solutions with `I(0) > 0` and `0 ≤ S, I ≤ 1` on `[-h, ∞)`.

For suitably small `q₀ > 0`, suppose `I ≤ q₀` on `(t₁,t₃]` with `t₁ ≥ 0`. Use the impulsive
comparator with `S' = (μ - R₀ q₀) - μ S` between pulses. From `t₁ + h + τ` through `t₃`,
the proof bounds `S` below by its fixed point minus an exponentially decaying error.
For a suitable `η > 0` the level `σ = fixedPoint − η` satisfies `R₀ e^{-μh} σ > 1`.
Only after the additional delay `T₁` does this yield `S ≥ σ` on `[t₁ + h + τ + T₁,t₃]`.
If `I` stayed below `q₀` indefinitely, geometric growth would contradict `I ≤ 1`.
Hence `I ≥ q₀` at arbitrarily large times, and on every later excursion below `q₀` the
infected fraction stays at least `q₀ e^{-(2h + τ + T₁)}`.

## Main results

* `exists_eventually_le_infected` (Theorem 2): there is `q > 0` such that every solution with
  values in `[0, 1] × [0, 1]` on `[-h, ∞)` and `I(0) > 0` satisfies `I(t) ≥ q` for all large `t`.

## References

* S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with pulse
  vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007 (2007),
  64870, Section 3, Theorem 2 (Eq. (25)) and the Appendix, doi:10.1155/2007/64870.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PulseVaccinationDelaySIRWanted

open Real Filter Set Topology MeasureTheory
open Domains.Biology.Epidemiology.PulseVaccinationDelaySIR
open MathlibExt.Analysis.ODE.ImpulsiveLinear (periodicSolution fixedPoint periodicMax)

variable {p : Params} {S I : ℝ → ℝ}

-- A nonnegative time lies in a period interval `[kτ, (k + 1) τ)`.
private theorem exists_nat_mem_Ico {τ x : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) :
    ∃ k : ℕ, (k : ℝ) * τ ≤ x ∧ x < (k + 1) * τ := by
  refine ⟨⌊x / τ⌋₊, ?_, ?_⟩
  · exact (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg hx hτ.le))
  · exact (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (x / τ))

-- A positive time lies in a period interval `(kτ, (k + 1) τ]`.
private theorem exists_nat_mem_Ioc {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    ∃ k : ℕ, x ∈ Ioc ((k : ℝ) * τ) ((k + 1) * τ) := by
  have hpos : 0 < x / τ := div_pos hx hτ
  have hn : 1 ≤ ⌈x / τ⌉₊ := Nat.one_le_iff_ne_zero.mpr (by simp [Nat.ceil_eq_zero]; linarith)
  have h1 := Nat.le_ceil (x / τ)
  have h2 := Nat.ceil_lt_add_one hpos.le
  refine ⟨⌈x / τ⌉₊ - 1, ?_, ?_⟩
  · rw [Nat.cast_sub hn]; push_cast
    have := mul_lt_mul_of_pos_right (show (⌈x / τ⌉₊ : ℝ) - 1 < x / τ by linarith) hτ
    rwa [div_mul_cancel₀ _ hτ.ne'] at this
  · rw [Nat.cast_sub hn]; push_cast
    have := mul_le_mul_of_nonneg_right h1 hτ.le
    rw [div_mul_cancel₀ _ hτ.ne'] at this
    linarith

-- A continuous function with nonnegative derivative between the pulse times is nondecreasing.
private theorem le_of_hasDerivAt_pieces {τ : ℝ} (hτ : 0 < τ) {G G' : ℝ → ℝ} {u t : ℝ}
    (hu : 0 ≤ u) (hut : u ≤ t) (hc : ContinuousOn G (Icc u t))
    (hd : ∀ k : ℕ, ∀ v ∈ Ioo ((k : ℝ) * τ) ((k + 1) * τ), v ∈ Ioo u t → HasDerivAt G (G' v) v)
    (hn : ∀ v ∈ Ioo u t, 0 ≤ G' v) : G u ≤ G t := by
  have hsub : Icc u t ⊆ G ⁻¹' Ici (G u) := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (le_refl (G u)) ?_
    · rw [inter_comm]; exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    · rintro x ⟨hx, hxu, hxt⟩
      obtain ⟨k, hk1, hk2⟩ := exists_nat_mem_Ico hτ (hu.trans hxu)
      have hxy : x < min ((k + 1) * τ) t := lt_min hk2 hxt
      have hmem : ∀ v ∈ Ioo x (min ((k + 1) * τ) t),
          v ∈ Ioo ((k : ℝ) * τ) ((k + 1) * τ) ∧ v ∈ Ioo u t := fun v hv =>
        ⟨⟨hk1.trans_lt hv.1, hv.2.trans_le (min_le_left _ _)⟩,
          ⟨hxu.trans_lt hv.1, hv.2.trans_le (min_le_right _ _)⟩⟩
      have hmono : MonotoneOn G (Icc x (min ((k + 1) * τ) t)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (hc.mono (Icc_subset_Icc hxu (min_le_right _ _)))
        · rw [interior_Icc]; intro v hv
          exact (hd k v (hmem v hv).1 (hmem v hv).2).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro v hv
          rw [(hd k v (hmem v hv).1 (hmem v hv).2).deriv]
          exact hn v (hmem v hv).2
      filter_upwards [Ioo_mem_nhdsGT hxy] with v hv
      exact le_trans hx (hmono ⟨le_rfl, hxy.le⟩ ⟨hv.1.le, hv.2.le⟩ hv.1.le)
  exact hsub ⟨hut, le_rfl⟩

-- The susceptible fraction, frozen before `-h`, is measurable: it is continuous outside the
-- countably many pulse times and `-h`.
private theorem measurable_susceptible (hp : p.Admissible) (hsol : p.IsSolution S I) :
    Measurable fun x => S (max x (-p.h)) := by
  apply measurable_of_countable_not_continuousAt
  refine Set.Countable.mono ?_ ((countable_range fun k : ℕ => (k : ℝ) * p.τ).insert (-p.h))
  intro x hx
  by_contra hmem
  simp only [mem_insert_iff, mem_range, not_or] at hmem
  apply hx
  rcases lt_trichotomy x (-p.h) with h1 | h1 | h1
  · have hev : (fun y => S (max y (-p.h))) =ᶠ[𝓝 x] fun _ => S (-p.h) := by
      filter_upwards [Iio_mem_nhds h1] with y hy
      rw [max_eq_right (le_of_lt hy)]
    exact continuousAt_const.congr hev.symm
  · exact absurd h1 hmem.1
  · have hev : (fun y => S (max y (-p.h))) =ᶠ[𝓝 x] S := by
      filter_upwards [Ioi_mem_nhds h1] with y hy
      rw [max_eq_left (le_of_lt hy)]
    refine ContinuousAt.congr ?_ hev.symm
    rcases lt_or_ge x 0 with h2 | h2
    · exact hsol.continuousOn_S.continuousAt (Icc_mem_nhds h1 h2)
    · obtain ⟨k, hk1, hk2⟩ := exists_nat_mem_Ico hp.τ_pos h2
      have hk1' : (k : ℝ) * p.τ < x := lt_of_le_of_ne hk1 fun h => hmem.2 ⟨k, h⟩
      exact (hsol.hasDerivAt_S k x ⟨hk1', hk2⟩).continuousAt

-- The integrand of the incidence of a solution with values in `[0, 1]` is integrable.
private theorem intervalIntegrable_incidence (hp : p.Admissible) (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1) {t : ℝ}
    (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => p.f s * S (t - s) * I (t - s) * exp (-p.μ * s)) volume 0 p.h := by
  have hh := hp.h_pos
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le]
  have hf : IntegrableOn p.f (Ioc 0 p.h) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp hp.kernel.intervalIntegrable
  have h2 : Continuous fun s => I (max (t - s) (-p.h)) :=
    hsol.continuousOn_I.comp_continuous (by fun_prop) fun s => le_max_right _ _
  have hmeas : Measurable fun s =>
      S (max (t - s) (-p.h)) * I (max (t - s) (-p.h)) * exp (-p.μ * s) :=
    (((measurable_susceptible hp hsol).comp (measurable_const.sub measurable_id)).mul
      h2.measurable).mul (by fun_prop : Continuous fun s => exp (-p.μ * s)).measurable
  have hint : IntegrableOn (fun s => p.f s *
      (S (max (t - s) (-p.h)) * I (max (t - s) (-p.h)) * exp (-p.μ * s))) (Ioc 0 p.h) := by
    refine Integrable.mul_bdd (c := 1) hf hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    have hts : -p.h ≤ t - s := by linarith [hs.2]
    rw [max_eq_left hts]
    obtain ⟨h1, h2⟩ := hS _ hts
    obtain ⟨h3, h4⟩ := hI _ hts
    have he : exp (-p.μ * s) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hp.μ_pos, hs.1])
    have he0 := (exp_pos (-p.μ * s)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc S (t - s) * I (t - s) * exp (-p.μ * s) ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul h2 h4 h3 zero_le_one) he he0 (by norm_num)
      _ = 1 := by norm_num
  refine hint.congr_fun (fun s hs => ?_) measurableSet_Ioc
  have hts : -p.h ≤ t - s := by linarith [hs.2]
  simp only [max_eq_left hts]
  ring

-- Upper bound for the incidence when the infected fraction is small over the delay window.
private theorem incidence_le_mul (hp : p.Admissible) (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1) {t q : ℝ}
    (ht : 0 ≤ t) (hq : ∀ s ∈ Icc 0 p.h, I (t - s) ≤ q) : p.incidence S I t ≤ p.R₀ * q := by
  have hf := hp.kernel
  have hle : ∫ s in 0..p.h, p.f s * S (t - s) * I (t - s) * exp (-p.μ * s) ≤
      ∫ s in 0..p.h, p.f s * q := by
    refine intervalIntegral.integral_mono_on hp.h_pos.le
      (intervalIntegrable_incidence hp hsol hS hI ht) (hf.intervalIntegrable.mul_const q)
      fun s hs => ?_
    have hts : -p.h ≤ t - s := by linarith [hs.2]
    obtain ⟨h1, h2⟩ := hS _ hts
    obtain ⟨h3, h4⟩ := hI _ hts
    have he : exp (-p.μ * s) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hp.μ_pos, hs.1])
    have hq0 : 0 ≤ q := h3.trans (hq s hs)
    have hprod : S (t - s) * I (t - s) * exp (-p.μ * s) ≤ q := by
      calc S (t - s) * I (t - s) * exp (-p.μ * s) ≤ 1 * q * 1 :=
            mul_le_mul (mul_le_mul h2 (hq s hs) h3 zero_le_one) he (exp_pos _).le
              (by positivity)
        _ = q := by ring
    calc p.f s * S (t - s) * I (t - s) * exp (-p.μ * s) =
          p.f s * (S (t - s) * I (t - s) * exp (-p.μ * s)) := by ring
      _ ≤ p.f s * q := mul_le_mul_of_nonneg_left hprod (hf.nonneg s hs)
  rw [intervalIntegral.integral_mul_const, hf.integral_eq_one, one_mul] at hle
  rw [Params.incidence]
  exact mul_le_mul_of_nonneg_left hle hp.R₀_pos.le

-- Lower bound for the incidence when both fractions are bounded below over the delay window.
private theorem mul_le_incidence (hp : p.Admissible) (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1) {t σ m : ℝ}
    (ht : 0 ≤ t) (hm : 0 ≤ m) (hSσ : ∀ s ∈ Icc 0 p.h, σ ≤ S (t - s))
    (hIm : ∀ s ∈ Icc 0 p.h, m ≤ I (t - s)) :
    p.R₀ * exp (-p.μ * p.h) * σ * m ≤ p.incidence S I t := by
  have hf := hp.kernel
  have hle : ∫ s in 0..p.h, p.f s * (σ * m * exp (-p.μ * p.h)) ≤
      ∫ s in 0..p.h, p.f s * S (t - s) * I (t - s) * exp (-p.μ * s) := by
    refine intervalIntegral.integral_mono_on hp.h_pos.le (hf.intervalIntegrable.mul_const _)
      (intervalIntegrable_incidence hp hsol hS hI ht) fun s hs => ?_
    have hts : -p.h ≤ t - s := by linarith [hs.2]
    have h1 := (hS _ hts).1
    have h3 := (hI _ hts).1
    have hprod : σ * m * exp (-p.μ * p.h) ≤ S (t - s) * I (t - s) * exp (-p.μ * s) :=
      mul_le_mul (mul_le_mul (hSσ s hs) (hIm s hs) hm h1)
        (exp_le_exp.mpr (by nlinarith [hp.μ_pos, hs.2])) (exp_pos _).le (mul_nonneg h1 h3)
    calc p.f s * (σ * m * exp (-p.μ * p.h)) ≤
          p.f s * (S (t - s) * I (t - s) * exp (-p.μ * s)) :=
          mul_le_mul_of_nonneg_left hprod (hf.nonneg s hs)
      _ = p.f s * S (t - s) * I (t - s) * exp (-p.μ * s) := by ring
  rw [intervalIntegral.integral_mul_const, hf.integral_eq_one, one_mul] at hle
  rw [Params.incidence]
  calc p.R₀ * exp (-p.μ * p.h) * σ * m = p.R₀ * (σ * m * exp (-p.μ * p.h)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hp.R₀_pos.le

private theorem incidence_nonneg (hp : p.Admissible) (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ p.incidence S I t := by
  simpa using mul_le_incidence hp hsol hS hI ht le_rfl
    (fun s hs => (hS _ (by linarith [hs.2])).1) (fun s hs => (hI _ (by linarith [hs.2])).1)

-- Comparison for the infected fraction: if the incidence is at least `A` on `(u, t)`, then
-- `I(t) ≥ A + (I(u) - A) e^{-(t - u)}`.
private theorem add_mul_exp_le (hp : p.Admissible) (hsol : p.IsSolution S I) {u t A : ℝ}
    (hu : 0 ≤ u) (hut : u ≤ t) (hA : ∀ v ∈ Ioo u t, A ≤ p.incidence S I v) :
    A + (I u - A) * exp (-(t - u)) ≤ I t := by
  have hle := le_of_hasDerivAt_pieces hp.τ_pos (G := fun v => (I v - A) * exp v)
    (G' := fun v => (p.incidence S I v - A) * exp v) hu hut
    (((hsol.continuousOn_I.mono fun v hv => by
        simp only [mem_Ici]; linarith [hv.1, hp.h_pos]).sub continuousOn_const).mul
      continuous_exp.continuousOn)
    (fun k v hk _ => (((hsol.hasDerivAt_I k v hk).sub_const A).mul (hasDerivAt_exp v)).congr_deriv
      (by ring))
    (fun v hv => mul_nonneg (by linarith [hA v hv]) (exp_pos v).le)
  have hexp : exp (-(t - u)) = exp u / exp t := by rw [← exp_sub]; ring_nf
  have key : (I u - A) * exp (-(t - u)) ≤ I t - A := by
    rw [hexp, mul_div_assoc', div_le_iff₀ (exp_pos t)]
    exact hle
  linarith

private theorem mul_exp_le (hp : p.Admissible) (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1) {u t : ℝ}
    (hu : 0 ≤ u) (hut : u ≤ t) : I u * exp (-(t - u)) ≤ I t := by
  simpa using add_mul_exp_le hp hsol (A := 0) hu hut
    fun v hv => incidence_nonneg hp hsol hS hI (by linarith [hv.1])

-- On one period, a function with nonpositive derivative stays below its right limit at the
-- left end.
private theorem le_of_piece {g g' : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t) (hn : ∀ t ∈ Ioo a b, g' t ≤ 0)
    (hleft : ContinuousWithinAt g (Iic b) b) (hlim : Tendsto g (𝓝[>] a) (𝓝 L)) :
    ∀ t ∈ Ioc a b, g t ≤ L := by
  have hanti : AntitoneOn g (Ioc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc a b)
    · intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | htb
      · exact hleft.mono Ioc_subset_Iic_self
      · exact (hd t ⟨ht.1, htb⟩).continuousAt.continuousWithinAt
    · rw [interior_Ioc]; intro t ht; exact (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]; intro t ht; rw [(hd t ht).deriv]; exact hn t ht
  intro t ht
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
  exact hanti ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2.le

-- Decay of the positive part across pulses up to a final time `E`.
private theorem le_max_mul_exp_of_pulses_of_le {g g' : ℝ → ℝ} {r : ℕ → ℝ} {b τ E : ℝ}
    (hτ : 0 < τ) (k₀ : ℕ)
    (hd : ∀ k : ℕ, k₀ ≤ k → ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), t ≤ E → HasDerivAt g (g' t) t)
    (hle : ∀ k : ℕ, k₀ ≤ k → ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), t ≤ E → g' t ≤ -b * g t)
    (hleft : ∀ k : ℕ, ContinuousWithinAt g (Iic ((k + 1) * τ)) ((k + 1) * τ))
    (hjump : ∀ k : ℕ, Tendsto g (𝓝[>] (k * τ)) (𝓝 (r k)))
    (hr : ∀ k : ℕ, r k ≤ max (g (k * τ)) 0) :
    ∀ t, k₀ * τ ≤ t → t ≤ E → g t ≤ max (g (k₀ * τ)) 0 * exp (-b * (t - k₀ * τ)) := by
  set G : ℝ → ℝ := fun t => max (g t) 0 * exp (b * t) with hG
  have hcexp : Continuous fun s => exp (b * s) := by fun_prop
  have hpiece : ∀ k : ℕ, k₀ ≤ k → ∀ t ∈ Ioc (k * τ) ((k + 1) * τ), t ≤ E →
      G t ≤ G (k * τ) := by
    intro k hk t ht htE
    have hkq : (k : ℝ) * τ < min ((k + 1) * τ) E := lt_min (ht.1.trans_le ht.2) (ht.1.trans_le htE)
    have hleft' : ContinuousWithinAt (fun s => g s * exp (b * s)) (Iic (min ((k + 1) * τ) E))
        (min ((k + 1) * τ) E) := by
      rcases lt_or_ge E ((k + 1) * τ) with hE | hE
      · rw [min_eq_right hE.le]
        have hkE : (k : ℝ) * τ < E := ht.1.trans_le htE
        exact ((hd k hk E ⟨hkE, hE⟩ le_rfl).continuousAt.mul
          hcexp.continuousAt).continuousWithinAt
      · rw [min_eq_left hE]
        exact (hleft k).mul hcexp.continuousWithinAt
    have h1 : g t * exp (b * t) ≤ r k * exp (b * (k * τ)) := by
      refine le_of_piece (g := fun s => g s * exp (b * s))
        (g' := fun s => (g' s + b * g s) * exp (b * s)) hkq (fun s hs => ?_) (fun s hs => ?_)
        hleft' ?_ t ⟨ht.1, le_min ht.2 htE⟩
      · have := (hd k hk s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
          (hs.2.le.trans (min_le_right _ _))).mul (((hasDerivAt_id s).const_mul b).exp)
        refine this.congr_deriv ?_
        simp only [id]; ring
      · have := hle k hk s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
          (hs.2.le.trans (min_le_right _ _))
        have : g' s + b * g s ≤ 0 := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg this (exp_pos _).le
      · exact (hjump k).mul ((hcexp.tendsto _).mono_left nhdsWithin_le_nhds)
    have h2 : r k * exp (b * (k * τ)) ≤ max (g (k * τ)) 0 * exp (b * (k * τ)) :=
      mul_le_mul_of_nonneg_right (hr k) (exp_pos _).le
    simp only [hG]
    rcases le_total (g t) 0 with hneg | hpos
    · rw [max_eq_right hneg, zero_mul]; positivity
    · rw [max_eq_left hpos]; linarith
  have hind : ∀ n : ℕ, ((k₀ + n : ℕ) : ℝ) * τ ≤ E → G ((k₀ + n : ℕ) * τ) ≤ G (k₀ * τ) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hE
      have hm : (((k₀ + (n + 1) : ℕ) : ℝ) * τ) ∈ Ioc (((k₀ + n : ℕ) : ℝ) * τ)
          ((((k₀ + n : ℕ) : ℝ) + 1) * τ) := by
        push_cast; constructor <;> nlinarith
      have hE' : ((k₀ + n : ℕ) : ℝ) * τ ≤ E := hm.1.le.trans hE
      exact (hpiece (k₀ + n) (by omega) _ hm hE).trans (ih hE')
  intro t ht htE
  have hGt : G t ≤ G (k₀ * τ) := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · have ht0 : 0 < t := lt_of_le_of_lt (by positivity) hlt
      obtain ⟨k, hk⟩ := exists_nat_mem_Ioc hτ ht0
      have hkk : k₀ ≤ k := by
        have : (k₀ : ℝ) * τ < (k + 1) * τ := hlt.trans_le hk.2
        have : (k₀ : ℝ) < k + 1 := lt_of_mul_lt_mul_right this hτ.le
        exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
      have h1 := hpiece k hkk t hk htE
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkk
      exact h1.trans (hind n (hk.1.le.trans htE))
  have hexp : exp (-b * (t - k₀ * τ)) = exp (b * (k₀ * τ)) / exp (b * t) := by
    rw [← exp_sub]; ring_nf
  rw [hexp, mul_div_assoc', le_div_iff₀ (exp_pos _)]
  simp only [hG] at hGt
  calc g t * exp (b * t) ≤ max (g t) 0 * exp (b * t) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
    _ ≤ _ := hGt

-- If `I ≤ q₀` on `(t₁,t₃]`, then for `t₁ + h + τ ≤ t ≤ t₃` the lower bound for `S t`
-- is the comparator's fixed point minus `exp (-μ * (t - (t₁ + h + τ)))`.
private theorem fixedPoint_sub_exp_le (hp : p.Admissible) (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1)
    {q₀ t₁ t₃ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀μ : p.R₀ * q₀ ≤ p.μ) (ht₁ : 0 ≤ t₁)
    (hIq : ∀ s ∈ Ioc t₁ t₃, I s ≤ q₀) :
    ∀ t, t₁ + p.h + p.τ ≤ t → t ≤ t₃ →
      fixedPoint (p.μ - p.R₀ * q₀) p.μ p.θ p.τ - exp (-p.μ * (t - (t₁ + p.h + p.τ))) ≤ S t := by
  have hμ := hp.μ_pos; have hτ := hp.τ_pos; have hh := hp.h_pos
  have hθ0 := hp.θ_pos; have hθ1 := hp.θ_lt_one
  set a := p.μ - p.R₀ * q₀ with ha_def
  have ha : 0 ≤ a := by linarith
  set k₀ : ℕ := ⌈(t₁ + p.h) / p.τ⌉₊
  have hk₀1 : t₁ + p.h ≤ k₀ * p.τ := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
  have hk₀2 : (k₀ : ℝ) * p.τ < t₁ + p.h + p.τ := by
    have := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (show 0 ≤ (t₁ + p.h) / p.τ by positivity)) hτ
    rwa [add_mul, div_mul_cancel₀ _ hτ.ne', one_mul] at this
  have hu := MathlibExt.Analysis.ODE.ImpulsiveLinear.isSolution_periodicSolution (a := a) hμ hτ
    hθ0.le
  intro t ht htE
  have key := le_max_mul_exp_of_pulses_of_le
    (g := fun s => periodicSolution a p.μ p.θ p.τ s - S s)
    (g' := fun s => (a - p.μ * periodicSolution a p.μ p.θ p.τ s) -
      (p.μ - p.incidence S I s - p.μ * S s))
    (r := fun k => (1 - p.θ) * (periodicSolution a p.μ p.θ p.τ (k * p.τ) - S (k * p.τ)))
    (b := p.μ) (E := t₃) hτ k₀
    (fun k _ s hs _ => (hu.hasDerivAt k s hs).sub (hsol.hasDerivAt_S k s hs))
    (fun k hk s hs hsE => ?_) (fun k => (hu.pulsed.left k).sub (hsol.pulsed.left k))
    (fun k => ?_) (fun k => ?_) t (by linarith) htE
  · have hP := MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicSolution_le_periodicMax ha hμ hτ
      hθ0.le (k₀ * p.τ)
    have hM := MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicMax_le ha hμ hτ hθ0.le
    have haμ : a / p.μ ≤ 1 := (div_le_one hμ).mpr (by nlinarith [hp.R₀_pos])
    have hSk := (hS (k₀ * p.τ) (by nlinarith [k₀.cast_nonneg (α := ℝ)])).1
    have hmax : max (periodicSolution a p.μ p.θ p.τ (k₀ * p.τ) - S (k₀ * p.τ)) 0 ≤ 1 :=
      max_le (by linarith) zero_le_one
    have hexp : exp (-p.μ * (t - k₀ * p.τ)) ≤ exp (-p.μ * (t - (t₁ + p.h + p.τ))) :=
      exp_le_exp.mpr (by nlinarith)
    have hfix := MathlibExt.Analysis.ODE.ImpulsiveLinear.fixedPoint_le_periodicSolution ha hμ hτ
      hθ0.le t
    have h3 : max (periodicSolution a p.μ p.θ p.τ (k₀ * p.τ) - S (k₀ * p.τ)) 0 *
        exp (-p.μ * (t - k₀ * p.τ)) ≤ exp (-p.μ * (t - (t₁ + p.h + p.τ))) :=
      calc _ ≤ 1 * exp (-p.μ * (t - k₀ * p.τ)) :=
            mul_le_mul_of_nonneg_right hmax (exp_pos _).le
        _ ≤ _ := by rw [one_mul]; exact hexp
    linarith
  · have hks : (k₀ : ℝ) * p.τ ≤ k * p.τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have hinc := incidence_le_mul hp hsol hS hI hs0 (q := q₀) fun w hw =>
      hIq _ ⟨by linarith [hw.2, hs.1], by linarith [hw.1]⟩
    linarith
  · rw [mul_sub]
    exact (hu.pulsed.jump k).sub (hsol.pulsed.jump k)
  · rcases le_total (periodicSolution a p.μ p.θ p.τ (k * p.τ) - S (k * p.τ)) 0 with hneg | hpos
    · rw [max_eq_right hneg]; nlinarith
    · rw [max_eq_left hpos]; nlinarith

-- If `R₀ e^{-μh} σ e^{-δ} ≥ 1` and `S ≥ σ` on `[a - h, b]`, a lower bound of the infected
-- fraction on the window `[a - h, a]` persists on `[a - h, b]`.
private theorem le_infected_of_le (hp : p.Admissible) (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1)
    {σ δ a b L : ℝ} (hδ : 0 < δ)
    (hcδ : 1 ≤ p.R₀ * exp (-p.μ * p.h) * σ * exp (-δ)) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hSσ : ∀ t, a - p.h ≤ t → t ≤ b → σ ≤ S t) (hIL : ∀ t, a - p.h ≤ t → t ≤ a → L ≤ I t) :
    ∀ t, a - p.h ≤ t → t ≤ b → L ≤ I t := by
  have hh := hp.h_pos
  have key : ∀ n : ℕ, ∀ t, a - p.h ≤ t → t ≤ a + n * δ → t ≤ b → L ≤ I t := by
    intro n
    induction n with
    | zero => intro t h1 h2 _; exact hIL t h1 (by simpa using h2)
    | succ n ih =>
      intro t h1 h2 h3
      rcases le_or_gt t (a + n * δ) with h4 | h4
      · exact ih t h1 h4 h3
      have hnδ : 0 ≤ (n : ℝ) * δ := mul_nonneg n.cast_nonneg hδ.le
      have hu0 : 0 ≤ a + n * δ := by linarith
      have htu : t ≤ a + n * δ + δ := by push_cast at h2; linarith
      have hIu : L ≤ I (a + n * δ) := ih _ (by linarith) le_rfl (by linarith)
      have hlow : ∀ w, a + n * δ ≤ w → w ≤ t → L * exp (-δ) ≤ I w := by
        intro w hw1 hw2
        have h5 := mul_exp_le hp hsol hS hI hu0 hw1
        have he : exp (-δ) ≤ exp (-(w - (a + n * δ))) := exp_le_exp.mpr (by linarith)
        calc L * exp (-δ) ≤ I (a + n * δ) * exp (-(w - (a + n * δ))) :=
              mul_le_mul hIu he (exp_pos _).le (hL.trans hIu)
          _ ≤ I w := h5
      have hA : ∀ v ∈ Ioo (a + n * δ) t,
          p.R₀ * exp (-p.μ * p.h) * σ * (L * exp (-δ)) ≤ p.incidence S I v := by
        intro v hv
        refine mul_le_incidence hp hsol hS hI (by linarith [hv.1]) (by positivity)
          (fun s hs => hSσ _ (by linarith [hs.2, hv.1]) (by linarith [hs.1, hv.2]))
          fun s hs => ?_
        rcases le_or_gt (v - s) (a + n * δ) with h5 | h5
        · exact (mul_le_of_le_one_right hL (exp_le_one_iff.mpr (by linarith))).trans
            (ih _ (by linarith [hs.2, hv.1]) h5 (by linarith))
        · exact hlow _ h5.le (by linarith [hs.1, hv.2])
      have h6 := add_mul_exp_le hp hsol hu0 h4.le hA
      have hAL : L ≤ p.R₀ * exp (-p.μ * p.h) * σ * (L * exp (-δ)) := by
        calc L = 1 * L := (one_mul L).symm
          _ ≤ p.R₀ * exp (-p.μ * p.h) * σ * exp (-δ) * L := mul_le_mul_of_nonneg_right hcδ hL
          _ = _ := by ring
      have he1 : exp (-(t - (a + n * δ))) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have he0 := (exp_pos (-(t - (a + n * δ)))).le
      nlinarith [mul_nonneg (sub_nonneg.mpr hAL) (sub_nonneg.mpr he1),
        mul_nonneg (sub_nonneg.mpr hIu) he0]
  intro t h1 h2
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - a) / δ)
  exact key n t h1 (by rw [div_le_iff₀ hδ] at hn; linarith) h2

-- The persistence argument for given constants `q₀`, `η` and `T₁`.
private theorem eventually_le_infected_of_lt (hp : p.Admissible) {q₀ η T₁ : ℝ} (hq₀ : 0 < q₀)
    (hq₀μ : p.R₀ * q₀ ≤ p.μ) (hT₁ : 0 ≤ T₁) (hT₁η : exp (-p.μ * T₁) ≤ η)
    (hc : 1 < p.R₀ * exp (-p.μ * p.h) * (fixedPoint (p.μ - p.R₀ * q₀) p.μ p.θ p.τ - η))
    (hsol : p.IsSolution S I) (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1)
    (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1) (hI0 : 0 < I 0) :
    ∀ᶠ t in atTop, q₀ * exp (-(2 * p.h + p.τ + T₁)) ≤ I t := by
  have hh := hp.h_pos; have hτ := hp.τ_pos; have hμ := hp.μ_pos; have hR₀ := hp.R₀_pos
  set σ := fixedPoint (p.μ - p.R₀ * q₀) p.μ p.θ p.τ - η with hσ_def
  set Z := p.R₀ * exp (-p.μ * p.h) with hZ_def
  have hZ0 : 0 < Z := by positivity
  set c := Z * σ with hc_def
  have hσ0 : 0 < σ := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hZ0.le hneg]
  set D := 2 * p.h + p.τ + T₁ with hD_def
  have hD0 : 0 ≤ D := by positivity
  have hSlow : ∀ t₁ t₃, 0 ≤ t₁ → (∀ s ∈ Ioc t₁ t₃, I s ≤ q₀) →
      ∀ t, t₁ + D - p.h ≤ t → t ≤ t₃ → σ ≤ S t := by
    intro t₁ t₃ ht₁ hIq t ht htE
    have h1 := fixedPoint_sub_exp_le hp hsol hS hI hq₀.le hq₀μ ht₁ hIq t (by linarith) htE
    have h2 : exp (-p.μ * (t - (t₁ + p.h + p.τ))) ≤ exp (-p.μ * T₁) :=
      exp_le_exp.mpr (by nlinarith)
    linarith
  set δ := log c with hδ_def
  have hδ : 0 < δ := log_pos hc
  have hcδ : 1 ≤ Z * σ * exp (-δ) := by
    rw [exp_neg, exp_log (by linarith), mul_inv_cancel₀ (by linarith)]
  -- Step 1: the infected fraction reaches `q₀` at arbitrarily large times
  have hweak : ∀ T, ∃ t ≥ T, q₀ ≤ I t := by
    intro T
    by_contra hcon
    push Not at hcon
    have hT'0 : 0 ≤ max T 0 := le_max_right _ _
    set a := max T 0 + D with ha_def
    have ha0 : 0 ≤ a - p.h := by linarith
    have hL : 0 < I 0 * exp (-a) := by positivity
    have hSa : ∀ t, a - p.h ≤ t → σ ≤ S t := fun t ht =>
      hSlow (max T 0) t hT'0 (fun s hs => (hcon s ((le_max_left _ _).trans hs.1.le)).le) t
        (by linarith) le_rfl
    have hIa : ∀ t, a - p.h ≤ t → I 0 * exp (-a) ≤ I t := by
      intro t ht
      refine le_infected_of_le hp hsol hS hI hδ hcδ (a := a) (b := t) (by linarith)
        hL.le (fun s hs1 _ => hSa s hs1) (fun s hs1 hs2 => ?_) t ht le_rfl
      have h1 := mul_exp_le hp hsol hS hI le_rfl (show (0 : ℝ) ≤ s by linarith)
      have he : exp (-a) ≤ exp (-(s - 0)) := exp_le_exp.mpr (by linarith)
      exact (mul_le_mul_of_nonneg_left he hI0.le).trans h1
    set c' := (c + 1) / 2 with hc'_def
    have hc' : 1 < c' := by linarith
    set T₂ := log (2 * c / (c - 1)) with hT₂_def
    have hT₂ : 0 < T₂ := log_pos (by rw [one_lt_div (by linarith)]; linarith)
    have heT₂ : exp (-T₂) = (c - 1) / (2 * c) := by
      rw [exp_neg, exp_log (by apply div_pos <;> linarith), inv_div]
    have hgrow : ∀ n : ℕ, ∀ t, a - p.h + n * (T₂ + p.h) ≤ t → c' ^ n * (I 0 * exp (-a)) ≤ I t := by
      intro n
      induction n with
      | zero => intro t ht; simpa using hIa t (by simpa using ht)
      | succ n ih =>
        intro t ht
        have hn0 : 0 ≤ (n : ℝ) * (T₂ + p.h) := mul_nonneg n.cast_nonneg (by linarith)
        have han0 : 0 ≤ a + n * (T₂ + p.h) := by linarith
        have htan : a + n * (T₂ + p.h) + T₂ ≤ t := by push_cast at ht; linarith
        have hA : ∀ v ∈ Ioo (a + n * (T₂ + p.h)) t,
            Z * σ * (c' ^ n * (I 0 * exp (-a))) ≤ p.incidence S I v := fun v hv =>
          mul_le_incidence hp hsol hS hI (by linarith [hv.1]) (by positivity)
            (fun s hs => hSa _ (by linarith [hs.2, hv.1]))
            (fun s hs => ih _ (by linarith [hs.2, hv.1]))
        have h1 := add_mul_exp_le hp hsol han0 (by linarith) hA
        have h2 : 0 ≤ I (a + n * (T₂ + p.h)) := (hI _ (by linarith)).1
        have h3 : exp (-(t - (a + n * (T₂ + p.h)))) ≤ exp (-T₂) :=
          exp_le_exp.mpr (by linarith)
        rw [heT₂] at h3
        have hA0 : 0 ≤ Z * σ * (c' ^ n * (I 0 * exp (-a))) := by positivity
        have hid : Z * σ * (c' ^ n * (I 0 * exp (-a))) * (1 - (c - 1) / (2 * c)) =
            c' ^ (n + 1) * (I 0 * exp (-a)) := by
          rw [pow_succ, ← hc_def, hc'_def]
          field_simp
          ring
        nlinarith [mul_nonneg h2 (exp_pos (-(t - (a + n * (T₂ + p.h))))).le,
          mul_le_mul_of_nonneg_left h3 hA0]
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (I 0 * exp (-a))) hc'
    have h1 := hgrow n (a - p.h + n * (T₂ + p.h)) le_rfl
    have hn0 : 0 ≤ (n : ℝ) * (T₂ + p.h) := mul_nonneg n.cast_nonneg (by linarith)
    have h2 := (hI (a - p.h + n * (T₂ + p.h)) (by linarith)).2
    rw [div_lt_iff₀ hL] at hn
    linarith
  -- Step 2: after a time at which `I ≥ q₀`, every excursion below `q₀` stays above `q`
  obtain ⟨t₁, ht₁0, hIt₁⟩ := hweak 0
  have hq : q₀ * exp (-D) ≤ q₀ := mul_le_of_le_one_right hq₀.le (exp_le_one_iff.mpr (by linarith))
  refine eventually_atTop.mpr ⟨t₁, fun t ht => ?_⟩
  by_cases hIt : q₀ ≤ I t
  · exact hq.trans hIt
  push Not at hIt
  have hAc : IsClosed (Icc t₁ t ∩ I ⁻¹' Ici q₀) :=
    (hsol.continuousOn_I.mono fun s hs => by
      simp only [mem_Ici]; linarith [hs.1]).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hAne : (Icc t₁ t ∩ I ⁻¹' Ici q₀).Nonempty := ⟨t₁, ⟨le_rfl, ht⟩, hIt₁⟩
  have hAbdd : BddAbove (Icc t₁ t ∩ I ⁻¹' Ici q₀) := ⟨t, fun s hs => hs.1.2⟩
  have ht₀A := hAc.csSup_mem hAne hAbdd
  set t₀ := sSup (Icc t₁ t ∩ I ⁻¹' Ici q₀) with ht₀_def
  have hgt : ∀ s ∈ Ioc t₀ t, I s ≤ q₀ := by
    intro s hs
    by_contra hcon
    push Not at hcon
    have hsA : s ∈ Icc t₁ t ∩ I ⁻¹' Ici q₀ := ⟨⟨ht₀A.1.1.trans hs.1.le, hs.2⟩, hcon.le⟩
    exact absurd (le_csSup hAbdd hsA) (not_le.mpr hs.1)
  have ht₀0 : 0 ≤ t₀ := ht₁0.trans ht₀A.1.1
  have ht₀t : t₀ ≤ t := ht₀A.1.2
  have hIt₀ : q₀ ≤ I t₀ := ht₀A.2
  have hdec : ∀ s, t₀ ≤ s → s ≤ t₀ + D → q₀ * exp (-D) ≤ I s := by
    intro s h1 h2
    calc q₀ * exp (-D) ≤ I t₀ * exp (-(s - t₀)) :=
          mul_le_mul hIt₀ (exp_le_exp.mpr (by linarith)) (exp_pos _).le (hq₀.le.trans hIt₀)
      _ ≤ I s := mul_exp_le hp hsol hS hI ht₀0 h1
  rcases le_or_gt t (t₀ + D) with h1 | h1
  · exact hdec t ht₀t h1
  · exact le_infected_of_le hp hsol hS hI hδ hcδ (a := t₀ + D) (b := t) (by linarith)
      (by positivity) (fun s hs1 hs2 => hSlow t₀ t ht₀0 hgt s hs1 hs2)
      (fun s hs1 hs2 => hdec s (by linarith) hs2) t (by linarith) le_rfl

/-- **Theorem 2 (persistence of the infection).** For admissible parameters (`μ, R₀, h, τ > 0`,
`0 < θ < 1`, `f` a delay kernel on `[0, h]`) with `R_* = (1 - θ) e^{-μh} R* > 1`, there is `q > 0`
such that every solution with `0 ≤ S, I ≤ 1` on `[-h, ∞)` and `I(0) > 0` satisfies `I(t) ≥ q` for
all large `t`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Theorem 2 (Eq. (25)). -/
public theorem exists_eventually_le_infected (p : Params) (hp : p.Admissible)
    (hR : 1 < p.persistenceNumber) :
    ∃ q > 0, ∀ S I : ℝ → ℝ, p.IsSolution S I → (∀ t, -p.h ≤ t → S t ∈ Icc 0 1) →
      (∀ t, -p.h ≤ t → I t ∈ Icc 0 1) → 0 < I 0 → ∀ᶠ t in atTop, q ≤ I t := by
  have hμ := hp.μ_pos; have hR₀ := hp.R₀_pos
  set X := (1 - p.θ) * (1 - exp (-p.μ * p.τ)) / (1 - (1 - p.θ) * exp (-p.μ * p.τ)) with hX_def
  set Z := p.R₀ * exp (-p.μ * p.h) with hZ_def
  have hZ0 : 0 < Z := by positivity
  have hZX : 1 < Z * X := by
    have : p.persistenceNumber = Z * X := by
      simp only [Params.persistenceNumber, Params.eradicationNumber, hX_def, hZ_def]
      ring
    linarith
  have hX0 : 0 < X := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hZ0.le hneg]
  set ε := (Z * X - 1) / (4 * (Z * X)) with hε_def
  set η := (Z * X - 1) / (4 * Z) with hη_def
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hη0 : 0 < η := div_pos (by linarith) (by positivity)
  have hε1 : ε ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  set q₀ := p.μ * ε / p.R₀ with hq₀_def
  have hq₀ : 0 < q₀ := by positivity
  have hRq : p.R₀ * q₀ = p.μ * ε := by rw [hq₀_def]; field_simp
  have hfix : fixedPoint (p.μ - p.R₀ * q₀) p.μ p.θ p.τ = (1 - ε) * X := by
    rw [hRq, fixedPoint, show (p.μ - p.μ * ε) / p.μ = 1 - ε by field_simp]
  set T₁ := |log η| / p.μ with hT₁_def
  have hT₁ : 0 ≤ T₁ := by positivity
  have hT₁η : exp (-p.μ * T₁) ≤ η := by
    have : -p.μ * T₁ = -|log η| := by rw [hT₁_def]; field_simp
    rw [this]
    calc exp (-|log η|) ≤ exp (log η) := exp_le_exp.mpr (neg_abs_le _)
      _ = η := exp_log hη0
  have hc : 1 < Z * (fixedPoint (p.μ - p.R₀ * q₀) p.μ p.θ p.τ - η) := by
    rw [hfix]
    have h1 : Z * X * ε = (Z * X - 1) / 4 := by rw [hε_def]; field_simp
    have h2 : Z * η = (Z * X - 1) / 4 := by rw [hη_def]; field_simp
    have h3 : Z * ((1 - ε) * X - η) = Z * X - Z * X * ε - Z * η := by ring
    linarith
  refine ⟨q₀ * exp (-(2 * p.h + p.τ + T₁)), by positivity, fun S I hsol hS hI hI0 => ?_⟩
  exact eventually_le_infected_of_lt hp hq₀ (by rw [hRq]; nlinarith) hT₁ hT₁η hc hsol hS hI hI0

end WantedExt.Biology.Epidemiology.PulseVaccinationDelaySIRWanted
