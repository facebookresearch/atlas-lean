/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.GlivenkoCantelli
import MathlibExt.InformationTheory.Pinsker
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Integration

set_option autoImplicit false

/-!
# The Dvoretzky–Kiefer–Wolfowitz inequality with Massart's constant

Let `X₀, X₁, …` be independent real random variables on a probability space, each with the law
of `X₀`, and let `F(x) = P(X₀ ≤ x)`. For every `n` and every `ε > 0`, the empirical distribution
function `F_{n+1}` of `X₀, …, Xₙ` satisfies
`P(∃ x, |F_{n+1}(x) - F(x)| > ε) ≤ 2 exp(-2 (n + 1) ε²)`. No continuity of `F` is assumed. The
empirical count is the one of the Glivenko–Cantelli theorem in this library
(`MathlibExt.Probability.Statistics.GlivenkoCantelliWanted.empiricalCount`), which counts the
indices `0, …, n`, so the sample size is `N = n + 1`.

## Main result

* `measure_exists_abs_empiricalCDF_sub_gt_le`: the inequality above.

## Proof outline

The one-sided bound `P(∃ x, F_{n+1}(x) - F(x) > η) ≤ exp(-2 (n + 1) η²)`, for every `η > 0`,
uses Lemmas 1 and 2 of Reeve's paper (Section 1) with two changes. An explicit saddle point
replaces Reeve's Lemma 3 and the rest of his proof of Theorem 1, and Pinsker's inequality for two
Bernoulli laws replaces the sharper lower bound for the relative entropy that Reeve uses to prove
Corollary 2. The bound obtained is therefore `exp(-2 N η²)` for every `η > 0`: the bound that
Reeve (p. 3) quotes from Massart's Theorem 1, without its restriction on the level, and slightly
weaker than Reeve's Corollary 2.

* For `λ > 0` and `F(t) > 0`, Reeve's process `M_t = ∏ᵢ ((1 + (λ / F(t)) 1{Xᵢ ≤ t}) / (1 + λ))` is a
  reverse martingale in `t` (Reeve, Lemma 1). Here this is proved in integrated form: for `s ≤ a`,
  the variables `M_s` and `M_a` have the same integral over every event determined by the
  variables `max Xᵢ a`. On boxes both integrals factor by independence into one-variable
  integrals, which agree by a direct computation, and the π-λ theorem extends the identity to all
  such events.
* Doob's maximal inequality `c P(∃ t ∈ T, c ≤ M_t) ≤ 1`, on a finite grid `T` where `F > 0`,
  follows by induction on `T`, adding a new smallest point at each step (the finite-grid step of
  Reeve's Lemma 2).
* For `η ≥ 1` the strict deviation event is empty. For `0 < η < 1`, the intermediate value
  theorem applied to the first-order conditions gives a saddle point
  `(p⋆, λ⋆)` of `(p, λ) ↦ (p + η) log (1 + λ / p) - log (1 + λ)`. At `λ⋆` the function of `p` is
  smallest at `p⋆`, where it equals the Bernoulli relative entropy `kl(p⋆ + η ‖ p⋆)`, which is at
  least `2 η²` by Pinsker's inequality
  (`MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc`). Hence, where `F(t) > 0`,
  `F_{n+1}(t) - F(t) > η` forces `M_t ≥ exp(2 (n + 1) η²)`; where `F(t) = 0`, almost surely no
  observation is at most `t`. So the upper deviation has probability at most
  `exp(-2 (n + 1) η²)`: on finite grids by Doob's inequality, on the rationals by continuity from
  below, and on `ℝ` by right continuity of `F`.
* The lower deviation of `X` at `x` is an upper deviation of `-X` at `-z`, where `z` is the
  smallest sample point above `x`. A union bound over the two deviations gives the factor `2`.

## References

* [H. W. J. Reeve, *A short proof of the Dvoretzky–Kiefer–Wolfowitz–Massart inequality*
  (p. 3, Corollary 2; Section 1, Lemmas 1 and 2)][reeve2024short]
* [P. Massart, *The tight constant in the Dvoretzky–Kiefer–Wolfowitz inequality*
  (Theorem 1, as stated on p. 3 of Reeve's paper)][massart1990tight]
* [A. Dvoretzky, J. Kiefer and J. Wolfowitz, *Asymptotic minimax character of the sample
  distribution function and of the classical multinomial estimator*][dvoretzky1956asymptotic]
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.GlivenkoCantelliWanted

namespace MathlibExt.Probability.Statistics.DKWInequalityWanted

section OneSided

open Set Filter Topology
open scoped ENNReal

/-! ### Real-variable inequalities -/

private lemma two_mul_log_lt_sub_inv {x : ℝ} (hx : 1 < x) : 2 * Real.log x < x - x⁻¹ := by
  have h := Real.self_lt_sinh_iff.mpr (Real.log_pos hx)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by linarith)] at h
  linarith

/-- For `0 < η < 1` some `p ∈ (0, 1 - η)` satisfies the first-order condition for a saddle point
of `(p, λ) ↦ (p + η) log (1 + λ / p) - log (1 + λ)` with `λ = η / (1 - (p + η))`: the logit
increment `logit (p + η) - logit p` equals `η / (p (1 - p))`, that is `η logit' p`. -/
private lemma exists_saddle_point {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ p : ℝ, 0 < p ∧ p < 1 - η ∧ Real.log (p + η) - Real.log (1 - (p + η)) -
      (Real.log p - Real.log (1 - p)) = η / (p * (1 - p)) := by
  have hcont : ∀ a b : ℝ, 0 < a → b < 1 - η → ContinuousOn (fun p : ℝ => Real.log (p + η) -
      Real.log (1 - (p + η)) - (Real.log p - Real.log (1 - p)) - η / (p * (1 - p)))
      (Icc a b) := by
    intro a b ha hb
    have h1 : ContinuousOn (fun p : ℝ => Real.log (p + η)) (Icc a b) :=
      ContinuousOn.log (by fun_prop) (fun r hr => by simp only [mem_Icc] at hr; linarith)
    have h2 : ContinuousOn (fun p : ℝ => Real.log (1 - (p + η))) (Icc a b) :=
      ContinuousOn.log (by fun_prop) (fun r hr => by simp only [mem_Icc] at hr; linarith)
    have h3 : ContinuousOn (fun p : ℝ => Real.log p) (Icc a b) :=
      ContinuousOn.log (by fun_prop) (fun r hr => by simp only [mem_Icc] at hr; linarith)
    have h4 : ContinuousOn (fun p : ℝ => Real.log (1 - p)) (Icc a b) :=
      ContinuousOn.log (by fun_prop) (fun r hr => by simp only [mem_Icc] at hr; linarith)
    have h5 : ContinuousOn (fun p : ℝ => η / (p * (1 - p))) (Icc a b) :=
      ContinuousOn.div (f := fun _ => η) (g := fun p => p * (1 - p)) continuousOn_const
        (by fun_prop) (fun r hr => by
          simp only [mem_Icc] at hr
          exact mul_ne_zero (by linarith) (by linarith))
    fun_prop
  have hlo : Real.log ((1 - η) / 2 + η) - Real.log (1 - ((1 - η) / 2 + η)) -
      (Real.log ((1 - η) / 2) - Real.log (1 - (1 - η) / 2)) -
      η / ((1 - η) / 2 * (1 - (1 - η) / 2)) < 0 := by
    have hx : 1 < (1 + η) / (1 - η) := by rw [one_lt_div (by linarith)]; linarith
    have h := two_mul_log_lt_sub_inv hx
    have e1 : (1 - η) / 2 + η = (1 + η) / 2 := by ring
    have e2 : 1 - ((1 + η) / 2) = (1 - η) / 2 := by ring
    have e3 : 1 - (1 - η) / 2 = (1 + η) / 2 := by ring
    have l1 : Real.log ((1 + η) / 2) = Real.log (1 + η) - Real.log 2 :=
      Real.log_div (by linarith) (by norm_num)
    have l2 : Real.log ((1 - η) / 2) = Real.log (1 - η) - Real.log 2 :=
      Real.log_div (by linarith) (by norm_num)
    have l3 : Real.log ((1 + η) / (1 - η)) = Real.log (1 + η) - Real.log (1 - η) :=
      Real.log_div (by linarith) (by linarith)
    have e4 : (1 + η) / (1 - η) - ((1 + η) / (1 - η))⁻¹ =
        η / ((1 - η) / 2 * ((1 + η) / 2)) := by
      have : (1 - η) ≠ 0 := by linarith
      have : (1 + η) ≠ 0 := by linarith
      field_simp
      ring
    rw [e1, e2, e3, l1, l2]
    rw [l3, e4] at h
    linarith
  have hlim : Tendsto (fun p : ℝ => Real.log (p + η) - Real.log (1 - (p + η)) -
      (Real.log p - Real.log (1 - p)) - η / (p * (1 - p))) (𝓝[<] (1 - η)) atTop := by
    have hA : ContinuousAt (fun p : ℝ => Real.log (p + η) - (Real.log p - Real.log (1 - p)) -
        η / (p * (1 - p))) (1 - η) := by
      have h1 : ContinuousAt (fun p : ℝ => Real.log (p + η)) (1 - η) :=
        ContinuousAt.log (by fun_prop) (by linarith)
      have h3 : ContinuousAt (fun p : ℝ => Real.log p) (1 - η) :=
        ContinuousAt.log (by fun_prop) (by linarith)
      have h4 : ContinuousAt (fun p : ℝ => Real.log (1 - p)) (1 - η) :=
        ContinuousAt.log (by fun_prop) (by linarith)
      have h5 : ContinuousAt (fun p : ℝ => η / (p * (1 - p))) (1 - η) :=
        ContinuousAt.div (f := fun _ => η) (g := fun p => p * (1 - p)) continuousAt_const
          (by fun_prop) (mul_ne_zero (by linarith) (by linarith))
      fun_prop
    have hB : Tendsto (fun p : ℝ => -Real.log (1 - (p + η))) (𝓝[<] (1 - η)) atTop := by
      have h1 : Tendsto (fun p : ℝ => 1 - (p + η)) (𝓝[<] (1 - η)) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · have h : Tendsto (fun p : ℝ => 1 - (p + η)) (𝓝 (1 - η)) (𝓝 (1 - ((1 - η) + η))) :=
            (continuous_const.sub (continuous_id.add continuous_const)).tendsto _
          rw [show 1 - ((1 - η) + η) = (0 : ℝ) by ring] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with p hp
          simp only [mem_Iio] at hp
          simp only [mem_Ioi]
          linarith
      exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
    have := (hA.tendsto.mono_left nhdsWithin_le_nhds).add_atTop hB
    refine this.congr (fun p => ?_)
    ring
  obtain ⟨b, hb, hbmem⟩ := ((hlim.eventually_gt_atTop 0).and
    (Ioo_mem_nhdsLT (show (1 - η) / 2 < 1 - η by linarith))).exists
  have hab : (1 - η) / 2 ≤ b := hbmem.1.le
  obtain ⟨p, hp, hp0⟩ := intermediate_value_Icc hab
    (hcont _ _ (by linarith) hbmem.2) ⟨hlo.le, hb.le⟩
  refine ⟨p, by linarith [hp.1], by linarith [hp.2, hbmem.2], ?_⟩
  simp only at hp0
  linarith

/-- For every level `η ∈ (0, 1)` a single `λ > 0` satisfies
`2 η² ≤ (p + η) log (1 + λ / p) - log (1 + λ)` for every `p > 0`. -/
private lemma exists_pos_forall_two_mul_sq_le {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ l : ℝ, 0 < l ∧ ∀ p : ℝ, 0 < p →
      2 * η ^ 2 ≤ (p + η) * Real.log (1 + l / p) - Real.log (1 + l) := by
  obtain ⟨ps, hps0, hps1, hD⟩ := exists_saddle_point hη hη1
  have hq1 : 0 < 1 - (ps + η) := by linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = η / (1 - (ps + η)) := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hlogc : ContinuousOn (fun p : ℝ => Real.log (p + l)) (Ioi 0) :=
    ContinuousOn.log (by fun_prop) (fun r hr => by simp only [mem_Ioi] at hr; linarith)
  have hlogc' : ContinuousOn (fun p : ℝ => Real.log p) (Ioi 0) :=
    ContinuousOn.log (by fun_prop) (fun r hr => by simp only [mem_Ioi] at hr; linarith)
  have hlogd : ∀ p : ℝ, 0 < p → HasDerivAt (fun p : ℝ => Real.log (p + l) - Real.log p)
      (1 / (p + l) - p⁻¹) p := by
    intro p hp
    have ha : HasDerivAt (fun p : ℝ => Real.log (p + l)) (1 / (p + l)) p := by
      simpa using ((hasDerivAt_id' p).add_const l).log (by linarith)
    exact ha.fun_sub (Real.hasDerivAt_log hp.ne')
  -- this function of `p` has the sign of the derivative in `p` of the objective
  have hSmono : StrictMonoOn (fun p : ℝ => p * (p + l) * (Real.log (p + l) - Real.log p) / l -
      p - η) (Ioi 0) := by
    have hc : ContinuousOn (fun p : ℝ => p * (p + l) * (Real.log (p + l) - Real.log p) / l -
        p - η) (Ioi 0) := by
      fun_prop
    have hd : ∀ p ∈ interior (Ioi (0 : ℝ)), HasDerivWithinAt (fun p : ℝ => p * (p + l) *
        (Real.log (p + l) - Real.log p) / l - p - η)
        ((2 * p + l) * (Real.log (p + l) - Real.log p) / l - 2) (interior (Ioi 0)) p := by
      intro p hp
      rw [interior_Ioi] at hp
      have hp0 : (0 : ℝ) < p := hp
      have hc := (((((hasDerivAt_id' p).fun_mul ((hasDerivAt_id' p).add_const l)).fun_mul
        (hlogd p hp0)).div_const l).fun_sub (hasDerivAt_id' p)).sub_const η
      have e : ((1 * (p + l) + p * 1) * (Real.log (p + l) - Real.log p) +
          p * (p + l) * (1 / (p + l) - p⁻¹)) / l - 1 =
          (2 * p + l) * (Real.log (p + l) - Real.log p) / l - 2 := by
        have : p + l ≠ 0 := by linarith
        field_simp
        ring
      rw [e] at hc
      exact hc.hasDerivWithinAt
    have hpos : ∀ p ∈ interior (Ioi (0 : ℝ)),
        0 < (2 * p + l) * (Real.log (p + l) - Real.log p) / l - 2 := by
      intro p hp
      rw [interior_Ioi] at hp
      have hp0 : (0 : ℝ) < p := hp
      have hu : 2 * (l / p) < (2 + l / p) * Real.log (1 + l / p) := by
        have h := Real.lt_log_one_add_of_pos (x := l / p) (by positivity)
        rw [div_lt_iff₀ (by positivity)] at h
        linarith
      have e1 : Real.log (p + l) - Real.log p = Real.log (1 + l / p) := by
        rw [← Real.log_div (by linarith) hp0.ne']
        congr 1
        field_simp
      rw [e1, sub_pos, lt_div_iff₀ hl0]
      calc 2 * l = p * (2 * (l / p)) := by field_simp
        _ < p * ((2 + l / p) * Real.log (1 + l / p)) := mul_lt_mul_of_pos_left hu hp0
        _ = (2 * p + l) * Real.log (1 + l / p) := by field_simp
    exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0) hc hd hpos
  have hlog1 : Real.log (ps + l) =
      Real.log (ps + η) + Real.log (1 - ps) - Real.log (1 - (ps + η)) := by
    have : ps + l = (ps + η) * (1 - ps) / (1 - (ps + η)) := by
      rw [hl]
      field_simp
      ring
    rw [this, Real.log_div (by nlinarith) hq1.ne', Real.log_mul (by linarith) (by linarith)]
  have hlog2 : Real.log (1 + l) = Real.log (1 - ps) - Real.log (1 - (ps + η)) := by
    have : 1 + l = (1 - ps) / (1 - (ps + η)) := by
      rw [hl]
      field_simp
      ring
    rw [this, Real.log_div (by linarith) hq1.ne']
  have hS0 : ps * (ps + l) * (Real.log (ps + l) - Real.log ps) / l - ps - η = 0 := by
    have hL : Real.log (ps + l) - Real.log ps = η / (ps * (1 - ps)) := by
      rw [hlog1]
      linarith
    rw [hL, hl]
    have : 1 - ps ≠ 0 := by linarith
    field_simp
    ring
  -- the objective is decreasing on `(0, ps]` and increasing on `[ps, ∞)`
  have hφc : ∀ s : Set ℝ, s ⊆ Ioi 0 → ContinuousOn (fun p : ℝ => (p + η) *
      (Real.log (p + l) - Real.log p) - Real.log (1 + l)) s := by
    intro s hs
    have h1 := hlogc.mono hs
    have h2 := hlogc'.mono hs
    fun_prop
  have hφd : ∀ p : ℝ, 0 < p → HasDerivAt (fun p : ℝ => (p + η) *
      (Real.log (p + l) - Real.log p) - Real.log (1 + l))
      (l / (p * (p + l)) * (p * (p + l) * (Real.log (p + l) - Real.log p) / l - p - η)) p := by
    intro p hp
    have hc := (((hasDerivAt_id' p).add_const η).fun_mul (hlogd p hp)).sub_const
      (Real.log (1 + l))
    have e : 1 * (Real.log (p + l) - Real.log p) + (p + η) * (1 / (p + l) - p⁻¹) =
        l / (p * (p + l)) * (p * (p + l) * (Real.log (p + l) - Real.log p) / l - p - η) := by
      have : p + l ≠ 0 := by linarith
      field_simp
      ring
    rwa [e] at hc
  have hanti : AntitoneOn (fun p : ℝ => (p + η) * (Real.log (p + l) - Real.log p) -
      Real.log (1 + l)) (Ioc 0 ps) := by
    have hd : ∀ p ∈ interior (Ioc 0 ps), HasDerivWithinAt (fun p : ℝ => (p + η) *
        (Real.log (p + l) - Real.log p) - Real.log (1 + l))
        (l / (p * (p + l)) * (p * (p + l) * (Real.log (p + l) - Real.log p) / l - p - η))
        (interior (Ioc 0 ps)) p := by
      intro p hp
      rw [interior_Ioc] at hp
      exact (hφd p hp.1).hasDerivWithinAt
    have hneg : ∀ p ∈ interior (Ioc 0 ps),
        l / (p * (p + l)) * (p * (p + l) * (Real.log (p + l) - Real.log p) / l - p - η) ≤ 0 := by
      intro p hp
      rw [interior_Ioc] at hp
      have h1 := hSmono (mem_Ioi.mpr hp.1) (mem_Ioi.mpr hps0) hp.2
      simp only at h1
      rw [hS0] at h1
      exact mul_nonpos_of_nonneg_of_nonpos (by have := hp.1; positivity) h1.le
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 ps)
      (hφc _ Ioc_subset_Ioi_self) hd hneg
  have hmono : MonotoneOn (fun p : ℝ => (p + η) * (Real.log (p + l) - Real.log p) -
      Real.log (1 + l)) (Ici ps) := by
    have hd : ∀ p ∈ interior (Ici ps), HasDerivWithinAt (fun p : ℝ => (p + η) *
        (Real.log (p + l) - Real.log p) - Real.log (1 + l))
        (l / (p * (p + l)) * (p * (p + l) * (Real.log (p + l) - Real.log p) / l - p - η))
        (interior (Ici ps)) p := by
      intro p hp
      rw [interior_Ici] at hp
      exact (hφd p (lt_trans hps0 hp)).hasDerivWithinAt
    have hnn : ∀ p ∈ interior (Ici ps),
        0 ≤ l / (p * (p + l)) * (p * (p + l) * (Real.log (p + l) - Real.log p) / l - p - η) := by
      intro p hp
      rw [interior_Ici] at hp
      have hp0 : 0 < p := lt_trans hps0 hp
      have h1 := hSmono (mem_Ioi.mpr hps0) (mem_Ioi.mpr hp0) hp
      simp only at h1
      rw [hS0] at h1
      exact mul_nonneg (by positivity) h1.le
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici ps)
      (hφc _ (fun r hr => lt_of_lt_of_le hps0 hr)) hd hnn
  have hmin : 2 * η ^ 2 ≤ (ps + η) * (Real.log (ps + l) - Real.log ps) - Real.log (1 + l) := by
    have h := MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc (u := ps + η)
      (v := ps) (by linarith) (by linarith) hps0 (by linarith)
    rw [Real.log_div (by linarith) hps0.ne', Real.log_div hq1.ne' (by linarith)] at h
    rw [hlog1, hlog2]
    have e : ps + η - ps = η := by ring
    rw [e] at h
    linarith
  refine ⟨l, hl0, fun p hp => ?_⟩
  have e : Real.log (1 + l / p) = Real.log (p + l) - Real.log p := by
    rw [← Real.log_div (by linarith) hp.ne']
    congr 1
    field_simp
  rw [e]
  rcases le_total p ps with h | h
  · exact hmin.trans (hanti ⟨hp, h⟩ ⟨hps0, le_rfl⟩ h)
  · exact hmin.trans (hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h)

/-! ### Reeve's reverse martingale -/

/-- A factor of Reeve's reverse martingale: `1 / (1 + l) + (l / ((1 + l) c)) 1{z ≤ t}`, each
coefficient read in `ℝ≥0∞` through `ENNReal.ofReal`. For `l ≥ 0` and `c > 0` this is
`(1 + (l / c) 1{z ≤ t}) / (1 + l)`; below, `c` is the value of the distribution function at `t`. -/
private noncomputable def reeveFactor (l c t z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (1 + l)) + ENNReal.ofReal (l / ((1 + l) * c)) * (Iic t).indicator 1 z

private lemma measurable_reeveFactor (l c t : ℝ) : Measurable (reeveFactor l c t) := by
  have : Measurable ((Iic t).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Iic
  unfold reeveFactor
  fun_prop

private lemma reeveFactor_max {l c t a z : ℝ} (hat : a ≤ t) :
    reeveFactor l c t (max z a) = reeveFactor l c t z := by
  simp only [reeveFactor, indicator, mem_Iic, max_le_iff, hat, and_true, Pi.one_apply]

private lemma reeveFactor_eq {l c t z : ℝ} (hl : 0 ≤ l) (hc : 0 < c) :
    reeveFactor l c t z =
      ENNReal.ofReal (1 / (1 + l)) * (if z ≤ t then ENNReal.ofReal (1 + l / c) else 1) := by
  unfold reeveFactor
  split_ifs with h
  · rw [indicator_of_mem (mem_Iic.mpr h), Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  · rw [indicator_of_notMem (by simpa using h), mul_zero, add_zero, mul_one]

/-- The one-observation identity behind the reverse martingale property, for measurable `Y` with
distribution function `F`, measurable `C` and `l ≥ 0`: over an event `{max Y a ∈ C}`, the factor at
any level `t ≤ a` with `F(t) > 0` has the integral
`P(max Y a ∈ C) / (1 + l) + (l / (1 + l)) 1{a ∈ C}`, which does not depend on `t`. -/
private lemma lintegral_indicator_reeveFactor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ Y : Ω → ℝ} (hY : Measurable Y) (hident : IdentDistrib Y X₀ P P)
    {l t a : ℝ} (hl : 0 ≤ l) (hta : t ≤ a) (ht : 0 < (P (X₀ ⁻¹' Iic t)).toReal) {C : Set ℝ}
    (hC : MeasurableSet C) :
    ∫⁻ ω, ((fun z => max z a) ⁻¹' C).indicator
        (reeveFactor l (P (X₀ ⁻¹' Iic t)).toReal t) (Y ω) ∂P =
      ENNReal.ofReal (1 / (1 + l)) * P (Y ⁻¹' ((fun z => max z a) ⁻¹' C)) +
        C.indicator (fun _ => ENNReal.ofReal (l / (1 + l))) a := by
  set c := (P (X₀ ⁻¹' Iic t)).toReal with hc
  have hCa : MeasurableSet ((fun z => max z a) ⁻¹' C) := (measurable_id.max measurable_const) hC
  have hA : MeasurableSet (Y ⁻¹' ((fun z => max z a) ⁻¹' C)) := hY hCa
  have h1 : (fun ω => ((fun z => max z a) ⁻¹' C).indicator (reeveFactor l c t) (Y ω)) =
      (Y ⁻¹' ((fun z => max z a) ⁻¹' C)).indicator (fun ω => reeveFactor l c t (Y ω)) := by
    funext ω
    exact (indicator_comp_right Y).symm
  have hind : Measurable fun ω => (Iic t).indicator (1 : ℝ → ℝ≥0∞) (Y ω) :=
    (measurable_one.indicator measurableSet_Iic).comp hY
  rw [h1, lintegral_indicator hA]
  simp only [reeveFactor]
  rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ hind]
  have h2 : ∫⁻ ω in Y ⁻¹' ((fun z => max z a) ⁻¹' C), (Iic t).indicator 1 (Y ω) ∂P =
      P (Y ⁻¹' Iic t ∩ Y ⁻¹' ((fun z => max z a) ⁻¹' C)) := by
    have : (fun ω => (Iic t).indicator (1 : ℝ → ℝ≥0∞) (Y ω)) = (Y ⁻¹' Iic t).indicator 1 := by
      funext ω
      exact (indicator_comp_right Y).symm
    rw [this, lintegral_indicator_one (hY measurableSet_Iic),
      Measure.restrict_apply (hY measurableSet_Iic)]
  have hPY : P (Y ⁻¹' Iic t) = ENNReal.ofReal c := by
    rw [hident.measure_mem_eq measurableSet_Iic, hc, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hc' : ENNReal.ofReal (l / ((1 + l) * c)) * ENNReal.ofReal c =
      ENNReal.ofReal (l / (1 + l)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [h2]
  congr 1
  by_cases haC : a ∈ C
  · have h3 : Y ⁻¹' Iic t ∩ Y ⁻¹' ((fun z => max z a) ⁻¹' C) = Y ⁻¹' Iic t := by
      refine inter_eq_left.mpr (fun ω hω => ?_)
      simp only [mem_preimage, mem_Iic] at hω ⊢
      rwa [max_eq_right (hω.trans hta)]
    rw [h3, hPY, hc', indicator_of_mem haC]
  · have h3 : Y ⁻¹' Iic t ∩ Y ⁻¹' ((fun z => max z a) ⁻¹' C) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr (fun ω hω => ?_)
      simp only [mem_inter_iff, mem_preimage, mem_Iic] at hω
      rw [max_eq_right (hω.1.trans hta)] at hω
      exact haC hω.2
    rw [h3, measure_empty, mul_zero, indicator_of_notMem haC]

private lemma lintegral_prod_reeveFactor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n))
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {l t : ℝ}
    (hl : 0 ≤ l) (ht : 0 < (P (X 0 ⁻¹' Iic t)).toReal) :
    ∫⁻ ω, ∏ i ∈ Finset.range (n + 1),
      reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω) ∂P = 1 := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _
    (fun i ω => reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω))
    (hIndep.comp _ (fun _ => measurable_reeveFactor _ _ _))
    (fun i => (measurable_reeveFactor _ _ _).comp (hMeas i))]
  refine Finset.prod_eq_one (fun i _ => ?_)
  have h := lintegral_indicator_reeveFactor (a := t) (hMeas i) (hIdent i) hl le_rfl ht
    MeasurableSet.univ
  simp only [preimage_univ, indicator_univ, measure_univ, mul_one] at h
  rw [h, ← ENNReal.ofReal_add (by positivity) (by positivity),
    show 1 / (1 + l) + l / (1 + l) = 1 by field_simp, ENNReal.ofReal_one]

private lemma setLIntegral_prod_reeveFactor_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n))
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {l t a : ℝ}
    (hl : 0 ≤ l) (hta : t ≤ a) (ht : 0 < (P (X 0 ⁻¹' Iic t)).toReal)
    (C : Fin (n + 1) → Set ℝ) (hC : ∀ i, MeasurableSet (C i)) :
    ∫⁻ ω in (fun ω (i : Fin (n + 1)) => max (X i ω) a) ⁻¹' univ.pi C,
        ∏ i ∈ Finset.range (n + 1), reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω) ∂P =
      ∏ i : Fin (n + 1), (ENNReal.ofReal (1 / (1 + l)) *
        P (X i ⁻¹' ((fun z => max z a) ⁻¹' C i)) +
          (C i).indicator (fun _ => ENNReal.ofReal (l / (1 + l))) a) := by
  set c := (P (X 0 ⁻¹' Iic t)).toReal
  have hVm : Measurable (fun ω (i : Fin (n + 1)) => max (X i ω) a) :=
    measurable_pi_iff.mpr (fun i => (hMeas i).max measurable_const)
  have hS := hVm (MeasurableSet.univ_pi hC)
  rw [← lintegral_indicator hS]
  have hpt : ∀ ω, ((fun ω (i : Fin (n + 1)) => max (X i ω) a) ⁻¹' univ.pi C).indicator
      (fun ω => ∏ i ∈ Finset.range (n + 1), reeveFactor l c t (X i ω)) ω =
      ∏ i : Fin (n + 1), ((fun z => max z a) ⁻¹' C i).indicator (reeveFactor l c t) (X i ω) := by
    intro ω
    by_cases hω : ω ∈ (fun ω (i : Fin (n + 1)) => max (X i ω) a) ⁻¹' univ.pi C
    · rw [indicator_of_mem hω,
        ← Fin.prod_univ_eq_prod_range (fun i => reeveFactor l c t (X i ω))]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [mem_preimage, mem_univ_pi] at hω
      rw [indicator_of_mem (show X i ω ∈ (fun z => max z a) ⁻¹' C i from hω i)]
    · rw [indicator_of_notMem hω]
      simp only [mem_preimage, mem_univ_pi, not_forall] at hω
      obtain ⟨i, hi⟩ := hω
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (indicator_of_notMem (show X i ω ∉ (fun z => max z a) ⁻¹' C i from hi) _)).symm
  rw [lintegral_congr hpt]
  have hgm : ∀ i : Fin (n + 1),
      Measurable (((fun z => max z a) ⁻¹' C i).indicator (reeveFactor l c t)) :=
    fun i => (measurable_reeveFactor l c t).indicator ((measurable_id.max measurable_const) (hC i))
  have hind : iIndepFun (fun (i : Fin (n + 1)) ω =>
      ((fun z => max z a) ⁻¹' C i).indicator (reeveFactor l c t) (X i ω)) P :=
    (hIndep.precomp Fin.val_injective).comp _ hgm
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind (fun i => (hgm i).comp (hMeas i))]
  exact Finset.prod_congr rfl
    (fun i _ => lintegral_indicator_reeveFactor (hMeas i) (hIdent i) hl hta ht (hC i))

/-- The reverse martingale property: in the iid setting, for `l ≥ 0`, `s ≤ a` and `F(s) > 0`,
the products at levels `s` and `a` have the same integral over every event determined by the
variables `max (X i) a`. -/
private lemma setLIntegral_prod_reeveFactor_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n))
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {l s a : ℝ}
    (hl : 0 ≤ l) (hsa : s ≤ a) (hs : 0 < (P (X 0 ⁻¹' Iic s)).toReal)
    {B : Set (Fin (n + 1) → ℝ)} (hB : MeasurableSet B) :
    ∫⁻ ω in (fun ω (i : Fin (n + 1)) => max (X i ω) a) ⁻¹' B,
        ∏ i ∈ Finset.range (n + 1), reeveFactor l (P (X 0 ⁻¹' Iic s)).toReal s (X i ω) ∂P =
      ∫⁻ ω in (fun ω (i : Fin (n + 1)) => max (X i ω) a) ⁻¹' B,
        ∏ i ∈ Finset.range (n + 1), reeveFactor l (P (X 0 ⁻¹' Iic a)).toReal a (X i ω) ∂P := by
  have ha : 0 < (P (X 0 ⁻¹' Iic a)).toReal := hs.trans_le (ENNReal.toReal_mono
    (measure_ne_top _ _) (measure_mono (preimage_mono (Iic_subset_Iic.mpr hsa))))
  have hVm : Measurable (fun ω (i : Fin (n + 1)) => max (X i ω) a) :=
    measurable_pi_iff.mpr (fun i => (hMeas i).max measurable_const)
  set V := fun ω (i : Fin (n + 1)) => max (X i ω) a
  set Ms := fun ω => ∏ i ∈ Finset.range (n + 1),
    reeveFactor l (P (X 0 ⁻¹' Iic s)).toReal s (X i ω)
  set Ma := fun ω => ∏ i ∈ Finset.range (n + 1),
    reeveFactor l (P (X 0 ⁻¹' Iic a)).toReal a (X i ω)
  have hbox : ∀ C : Fin (n + 1) → Set ℝ, (∀ i, MeasurableSet (C i)) →
      (P.withDensity Ms).map V (univ.pi C) = (P.withDensity Ma).map V (univ.pi C) := by
    intro C hC
    rw [Measure.map_apply hVm (MeasurableSet.univ_pi hC),
      Measure.map_apply hVm (MeasurableSet.univ_pi hC),
      withDensity_apply _ (hVm (MeasurableSet.univ_pi hC)),
      withDensity_apply _ (hVm (MeasurableSet.univ_pi hC)),
      setLIntegral_prod_reeveFactor_pi X hMeas hIndep hIdent n hl hsa hs C hC,
      setLIntegral_prod_reeveFactor_pi X hMeas hIndep hIdent n hl le_rfl ha C hC]
  have : IsFiniteMeasure (P.withDensity Ms) := isFiniteMeasure_withDensity (by
    rw [lintegral_prod_reeveFactor X hMeas hIndep hIdent n hl hs]
    exact ENNReal.one_ne_top)
  have heq : (P.withDensity Ms).map V = (P.withDensity Ma).map V := by
    refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨C, hC, rfl⟩
      exact hbox C (fun i => hC i (mem_univ i))
    · rw [← pi_univ univ]
      exact hbox _ (fun _ => MeasurableSet.univ)
  have := congrArg (fun μ : Measure (Fin (n + 1) → ℝ) => μ B) heq
  simp only [Measure.map_apply hVm hB, withDensity_apply _ (hVm hB)] at this
  exact this

private lemma measurableSet_exists_le_prod_reeveFactor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n)) (n : ℕ) (l : ℝ)
    (c : ℝ≥0∞) (T : Finset ℝ) : MeasurableSet {ω | ∃ t ∈ T,
      c ≤ ∏ i ∈ Finset.range (n + 1), reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω)} := by
  have : {ω | ∃ t ∈ T,
      c ≤ ∏ i ∈ Finset.range (n + 1), reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω)} =
      ⋃ t ∈ T, {ω | c ≤ ∏ i ∈ Finset.range (n + 1),
        reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω)} := by
    ext ω
    simp
  rw [this]
  exact Finset.measurableSet_biUnion T (fun t _ => measurableSet_le measurable_const
    (Finset.measurable_prod _ (fun i _ => (measurable_reeveFactor _ _ _).comp (hMeas i))))

/-- Doob's maximal inequality for Reeve's reverse martingale on a finite grid, in the form proved
by induction on the grid, adding a new smallest point at each step. -/
private lemma mul_measure_le_setLIntegral_prod_reeveFactor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n))
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {l : ℝ}
    (hl : 0 ≤ l) (c : ℝ≥0∞) (T : Finset ℝ) (hT : ∀ t ∈ T, 0 < (P (X 0 ⁻¹' Iic t)).toReal)
    (s : ℝ) (hs : 0 < (P (X 0 ⁻¹' Iic s)).toReal) (hsT : ∀ t ∈ T, s ≤ t) :
    c * P {ω | ∃ t ∈ T,
        c ≤ ∏ i ∈ Finset.range (n + 1), reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω)} ≤
      ∫⁻ ω in {ω | ∃ t ∈ T,
          c ≤ ∏ i ∈ Finset.range (n + 1), reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω)},
        ∏ i ∈ Finset.range (n + 1), reeveFactor l (P (X 0 ⁻¹' Iic s)).toReal s (X i ω) ∂P := by
  classical
  induction T using Finset.induction_on_min generalizing s with
  | empty => simp
  | insert a T haT ih =>
    have hFa : 0 < (P (X 0 ⁻¹' Iic a)).toReal := hT a (Finset.mem_insert_self a T)
    have hsa : s ≤ a := hsT a (Finset.mem_insert_self a T)
    have ih' := ih (fun t ht => hT t (Finset.mem_insert_of_mem ht)) a hFa
      (fun t ht => (haT t ht).le)
    set E := {ω | ∃ t ∈ T, c ≤ ∏ i ∈ Finset.range (n + 1),
      reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω)} with hE
    set E' := {ω | ∃ t ∈ insert a T, c ≤ ∏ i ∈ Finset.range (n + 1),
      reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω)} with hE'
    set D := {ω | c ≤ ∏ i ∈ Finset.range (n + 1),
      reeveFactor l (P (X 0 ⁻¹' Iic a)).toReal a (X i ω)} \ E with hD
    have hMa : Measurable fun ω =>
        ∏ i ∈ Finset.range (n + 1), reeveFactor l (P (X 0 ⁻¹' Iic a)).toReal a (X i ω) :=
      Finset.measurable_prod _ (fun i _ => (measurable_reeveFactor _ _ _).comp (hMeas i))
    have hEm : MeasurableSet E := measurableSet_exists_le_prod_reeveFactor X hMeas n l c T
    have hDm : MeasurableSet D := (measurableSet_le measurable_const hMa).diff hEm
    have hdisj : Disjoint E D := disjoint_sdiff_right
    have hE'D : E' = E ∪ D := by
      ext ω
      simp only [hE', hE, hD, mem_ofPred_eq, mem_union, Set.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨t, ht | ht, htc⟩
        · subst ht
          by_cases hω : ∃ t ∈ T, c ≤ ∏ i ∈ Finset.range (n + 1),
              reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω)
          · exact Or.inl hω
          · exact Or.inr ⟨htc, hω⟩
        · exact Or.inl ⟨t, ht, htc⟩
      · rintro (⟨t, ht, htc⟩ | ⟨htc, -⟩)
        · exact ⟨t, Or.inr ht, htc⟩
        · exact ⟨a, Or.inl rfl, htc⟩
    have hDle : c * P D ≤ ∫⁻ ω in D, ∏ i ∈ Finset.range (n + 1),
        reeveFactor l (P (X 0 ⁻¹' Iic a)).toReal a (X i ω) ∂P := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono hMa (fun ω hω => hω.1)
    -- the event `E'` is determined by the variables `max (X i) a`
    set B : Set (Fin (n + 1) → ℝ) := {x | ∃ t ∈ insert a T,
      c ≤ ∏ i : Fin (n + 1), reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (x i)} with hB
    have hBm : MeasurableSet B := by
      have : B = ⋃ t ∈ insert a T, {x : Fin (n + 1) → ℝ |
          c ≤ ∏ i : Fin (n + 1), reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (x i)} := by
        ext x
        simp [hB]
      rw [this]
      exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_le measurable_const
        (Finset.measurable_prod _
          (fun i _ => (measurable_reeveFactor _ _ _).comp (measurable_pi_apply i))))
    have hVB : (fun ω (i : Fin (n + 1)) => max (X i ω) a) ⁻¹' B = E' := by
      ext ω
      simp only [hB, hE', mem_preimage, mem_ofPred_eq]
      refine exists_congr (fun t => and_congr_right (fun ht => ?_))
      have hat : a ≤ t := by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact le_rfl
        · exact (haT t ht).le
      rw [← Fin.prod_univ_eq_prod_range
        (fun i => reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω))]
      simp only [reeveFactor_max hat]
    calc c * P E' = c * P E + c * P D := by rw [hE'D, measure_union hdisj hDm, mul_add]
      _ ≤ (∫⁻ ω in E, ∏ i ∈ Finset.range (n + 1),
            reeveFactor l (P (X 0 ⁻¹' Iic a)).toReal a (X i ω) ∂P) +
          ∫⁻ ω in D, ∏ i ∈ Finset.range (n + 1),
            reeveFactor l (P (X 0 ⁻¹' Iic a)).toReal a (X i ω) ∂P := add_le_add ih' hDle
      _ = ∫⁻ ω in E', ∏ i ∈ Finset.range (n + 1),
            reeveFactor l (P (X 0 ⁻¹' Iic a)).toReal a (X i ω) ∂P := by
          rw [hE'D, lintegral_union hDm hdisj]
      _ = ∫⁻ ω in E', ∏ i ∈ Finset.range (n + 1),
            reeveFactor l (P (X 0 ⁻¹' Iic s)).toReal s (X i ω) ∂P := by
          rw [← hVB]
          exact (setLIntegral_prod_reeveFactor_eq X hMeas hIndep hIdent n hl hsa hs hBm).symm

/-- Doob's maximal inequality for Reeve's reverse martingale on a finite grid. -/
private lemma mul_measure_exists_le_prod_reeveFactor_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n))
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {l : ℝ}
    (hl : 0 ≤ l) (c : ℝ≥0∞) (T : Finset ℝ) (hT : ∀ t ∈ T, 0 < (P (X 0 ⁻¹' Iic t)).toReal) :
    c * P {ω | ∃ t ∈ T, c ≤ ∏ i ∈ Finset.range (n + 1),
      reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω)} ≤ 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · calc _ ≤ _ := mul_measure_le_setLIntegral_prod_reeveFactor X hMeas hIndep hIdent n hl c T hT
          (T.min' hne) (hT _ (T.min'_mem hne)) (fun t ht => T.min'_le t ht)
      _ ≤ _ := setLIntegral_le_lintegral _ _
      _ = 1 := lintegral_prod_reeveFactor X hMeas hIndep hIdent n hl (hT _ (T.min'_mem hne))

/-! ### The one-sided bound -/

private lemma empiricalCount_eq_card {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (x : ℝ) :
    empiricalCount X n ω x = ((Finset.range (n + 1)).filter (fun i => X i ω ≤ x)).card := rfl

private lemma empiricalCount_mono {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {x y : ℝ}
    (hxy : x ≤ y) : empiricalCount X n ω x ≤ empiricalCount X n ω y := by
  rw [empiricalCount_eq_card, empiricalCount_eq_card]
  exact Finset.card_le_card (Finset.monotone_filter_right _ (fun i _ hi => le_trans hi hxy))

private lemma prod_reeveFactor_eq {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {l c t : ℝ}
    (hl : 0 ≤ l) (hc : 0 < c) :
    ∏ i ∈ Finset.range (n + 1), reeveFactor l c t (X i ω) =
      ENNReal.ofReal (1 / (1 + l)) ^ (n + 1) *
        ENNReal.ofReal (1 + l / c) ^ empiricalCount X n ω t := by
  simp only [reeveFactor_eq hl hc]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Finset.prod_filter,
    Finset.prod_const, empiricalCount_eq_card]

private lemma ofReal_exp_le_pow_mul_pow {l p η : ℝ} {N K : ℕ} (hl : 0 < l) (hp : 0 < p)
    (hN : 0 < N) (hK : η < (K : ℝ) / N - p)
    (hlam : 2 * η ^ 2 ≤ (p + η) * Real.log (1 + l / p) - Real.log (1 + l)) :
    ENNReal.ofReal (Real.exp (2 * N * η ^ 2)) ≤
      ENNReal.ofReal (1 / (1 + l)) ^ N * ENNReal.ofReal (1 + l / p) ^ K := by
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hKN : (N : ℝ) * (p + η) < K := by
    have h := hK
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hNpos] at h
    linarith
  have hlp : 0 < l / p := by positivity
  have hlog : 0 < Real.log (1 + l / p) := Real.log_pos (by linarith)
  have h1 : (N : ℝ) * (p + η) * Real.log (1 + l / p) ≤ K * Real.log (1 + l / p) :=
    mul_le_mul_of_nonneg_right hKN.le hlog.le
  have h2 := mul_le_mul_of_nonneg_left hlam hNpos.le
  have e : (1 / (1 + l)) ^ N * (1 + l / p) ^ K =
      Real.exp (K * Real.log (1 + l / p) - N * Real.log (1 + l)) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by positivity),
      Real.exp_log (by positivity), one_div, inv_pow]
    ring
  rw [e]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- The one-sided bound on a finite grid of points. -/
private lemma measure_exists_mem_empiricalCDF_sub_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n))
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {η : ℝ}
    (hη : 0 < η) (T : Finset ℝ) :
    P {ω | ∃ t ∈ T, η < (empiricalCount X n ω t : ℝ) / ((n + 1 : ℕ) : ℝ) -
        (P (X 0 ⁻¹' Iic t)).toReal} ≤
      ENNReal.ofReal (Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * η ^ 2)) := by
  classical
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hcount : ∀ ω t, (empiricalCount X n ω t : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
    intro ω t
    rw [div_le_one hNpos]
    have : empiricalCount X n ω t ≤ n + 1 := by
      rw [empiricalCount_eq_card]
      exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    exact_mod_cast this
  have hF0 : ∀ t, 0 ≤ (P (X 0 ⁻¹' Iic t)).toReal := fun t => ENNReal.toReal_nonneg
  rcases le_or_gt 1 η with h1 | h1
  · have : {ω | ∃ t ∈ T, η < (empiricalCount X n ω t : ℝ) / ((n + 1 : ℕ) : ℝ) -
        (P (X 0 ⁻¹' Iic t)).toReal} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr (fun ω ⟨t, _, ht⟩ => ?_)
      linarith [hcount ω t, hF0 t]
    rw [this, measure_empty]
    exact zero_le
  obtain ⟨l, hl0, hl⟩ := exists_pos_forall_two_mul_sq_le hη h1
  set c := ENNReal.ofReal (Real.exp (2 * ((n + 1 : ℕ) : ℝ) * η ^ 2)) with hc
  set Tp := T.filter (fun t => 0 < (P (X 0 ⁻¹' Iic t)).toReal)
  set Tz := T.filter (fun t => (P (X 0 ⁻¹' Iic t)).toReal = 0)
  have hsub : {ω | ∃ t ∈ T, η < (empiricalCount X n ω t : ℝ) / ((n + 1 : ℕ) : ℝ) -
      (P (X 0 ⁻¹' Iic t)).toReal} ⊆ {ω | ∃ t ∈ Tp, c ≤ ∏ i ∈ Finset.range (n + 1),
        reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω)} ∪
      ⋃ t ∈ Tz, ⋃ i ∈ Finset.range (n + 1), X i ⁻¹' Iic t := by
    rintro ω ⟨t, ht, hlt⟩
    by_cases hpos : 0 < (P (X 0 ⁻¹' Iic t)).toReal
    · left
      refine ⟨t, Finset.mem_filter.mpr ⟨ht, hpos⟩, ?_⟩
      rw [prod_reeveFactor_eq X n ω hl0.le hpos]
      exact ofReal_exp_le_pow_mul_pow hl0 hpos (Nat.succ_pos n) hlt (hl _ hpos)
    · right
      have h0 : (P (X 0 ⁻¹' Iic t)).toReal = 0 := le_antisymm (not_lt.mp hpos) (hF0 t)
      have hK : 0 < empiricalCount X n ω t := by
        refine Nat.pos_of_ne_zero (fun hK0 => ?_)
        rw [hK0, h0] at hlt
        simp only [Nat.cast_zero, zero_div, sub_zero] at hlt
        linarith
      rw [empiricalCount_eq_card] at hK
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hK
      rw [Finset.mem_filter, Finset.mem_range] at hi
      exact mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, h0⟩,
        mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi.1, hi.2⟩⟩
  have hnull : P (⋃ t ∈ Tz, ⋃ i ∈ Finset.range (n + 1), X i ⁻¹' Iic t) = 0 := by
    refine (measure_biUnion_null_iff Tz.countable_toSet).mpr (fun t ht => ?_)
    refine (measure_biUnion_null_iff (Finset.range (n + 1)).countable_toSet).mpr (fun i _ => ?_)
    have h0 : (P (X 0 ⁻¹' Iic t)).toReal = 0 := (Finset.mem_filter.mp ht).2
    rw [(hIdent i).measure_mem_eq measurableSet_Iic]
    exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)
  have hdoob := mul_measure_exists_le_prod_reeveFactor_le_one X hMeas hIndep hIdent n hl0.le c
    Tp (fun t ht => (Finset.mem_filter.mp ht).2)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ = P {ω | ∃ t ∈ Tp, c ≤ ∏ i ∈ Finset.range (n + 1),
          reeveFactor l (P (X 0 ⁻¹' Iic t)).toReal t (X i ω)} := by
        rw [hnull, add_zero]
    _ ≤ c⁻¹ := by
        rw [ENNReal.le_inv_iff_mul_le, mul_comm]
        exact hdoob
    _ = ENNReal.ofReal (Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * η ^ 2)) := by
        rw [hc, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
        congr 2
        ring

/-- A lower deviation of the sample `X` is an upper deviation of the sample `-X` (compare left
limits). -/
private lemma setOf_exists_sub_empiricalCDF_gt_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hMeas0 : Measurable (X 0))
    (n : ℕ) {η : ℝ} (hη : 0 < η) :
    {ω | ∃ x : ℝ, η < (P (X 0 ⁻¹' Iic x)).toReal -
        (empiricalCount X n ω x : ℝ) / ((n + 1 : ℕ) : ℝ)} ⊆
      {ω | ∃ y : ℝ, η < (empiricalCount (fun i ω => -X i ω) n ω y : ℝ) / ((n + 1 : ℕ) : ℝ) -
        (P ((fun ω => -X 0 ω) ⁻¹' Iic y)).toReal} := by
  classical
  rintro ω ⟨x, hx⟩
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set S := (Finset.range (n + 1)).filter (fun i => x < X i ω) with hS
  have hcard : empiricalCount X n ω x + S.card = n + 1 := by
    rw [empiricalCount_eq_card, hS]
    have := Finset.card_filter_add_card_filter_not (s := Finset.range (n + 1))
      (fun i => X i ω ≤ x)
    simpa only [not_le, Finset.card_range] using this
  have hF1 : (P (X 0 ⁻¹' Iic x)).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    rw [h0, add_zero] at hcard
    rw [hcard, div_self hNpos.ne'] at hx
    linarith
  set z := (S.image (fun i => X i ω)).min' (hSne.image _)
  have hzmem : z ∈ S.image (fun i => X i ω) := Finset.min'_mem _ _
  have hxz : x < z := by
    obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp hzmem
    rw [← hiz]
    exact (Finset.mem_filter.mp hi).2
  have hiff : ∀ i ∈ Finset.range (n + 1), (-X i ω ≤ -z ↔ x < X i ω) := by
    intro i hi
    rw [neg_le_neg_iff]
    refine ⟨fun h => hxz.trans_le h, fun h => ?_⟩
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩, rfl⟩)
  have hKY : empiricalCount (fun i ω => -X i ω) n ω (-z) = S.card := by
    rw [empiricalCount_eq_card, hS]
    exact congrArg Finset.card (Finset.filter_congr hiff)
  have hFY : (P ((fun ω => -X 0 ω) ⁻¹' Iic (-z))).toReal ≤ 1 - (P (X 0 ⁻¹' Iic x)).toReal := by
    have h1 : (fun ω => -X 0 ω) ⁻¹' Iic (-z) ⊆ (X 0 ⁻¹' Iic x)ᶜ := by
      intro ω' hω'
      simp only [mem_preimage, mem_Iic, neg_le_neg_iff, mem_compl_iff, not_le] at hω' ⊢
      exact hxz.trans_le hω'
    calc (P ((fun ω => -X 0 ω) ⁻¹' Iic (-z))).toReal ≤ (P (X 0 ⁻¹' Iic x)ᶜ).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h1)
      _ = 1 - (P (X 0 ⁻¹' Iic x)).toReal := by
          rw [prob_compl_eq_one_sub (hMeas0 measurableSet_Iic),
            ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  refine ⟨-z, ?_⟩
  rw [hKY]
  have : (S.card : ℝ) = ((n + 1 : ℕ) : ℝ) - empiricalCount X n ω x := by
    rw [← hcard]
    push_cast
    ring
  rw [this, sub_div, div_self hNpos.ne']
  linarith

/-- The one-sided bound. For iid real observations on a probability space and every `η > 0`, the
empirical distribution function `F_{n+1}` of `X₀, …, Xₙ` satisfies
`P(∃ x, F_{n+1}(x) - F(x) > η) ≤ exp(-2 (n + 1) η²)`, where `F(x) = P(X₀ ≤ x)`. This is the weaker
form `exp(-2 ξ²)` of Reeve's Corollary 2. -/
private theorem measure_exists_empiricalCDF_sub_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n))
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {η : ℝ}
    (hη : 0 < η) :
    P {ω | ∃ x : ℝ, η < (empiricalCount X n ω x : ℝ) / ((n + 1 : ℕ) : ℝ) -
        (P (X 0 ⁻¹' Set.Iic x)).toReal} ≤
      ENNReal.ofReal (Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * η ^ 2)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  set G : ℕ → Set Ω := fun k => {ω | ∃ t ∈ (Finset.range k).image (fun j => ((e j : ℚ) : ℝ)),
    η < (empiricalCount X n ω t : ℝ) / ((n + 1 : ℕ) : ℝ) - (P (X 0 ⁻¹' Iic t)).toReal}
  have hGmono : Monotone G := by
    intro k k' hkk' ω ⟨t, ht, h⟩
    exact ⟨t, Finset.image_subset_image (Finset.range_subset_range.mpr hkk') ht, h⟩
  have hrc : ∀ x, ContinuousWithinAt (fun y => (P (X 0 ⁻¹' Iic y)).toReal) (Ici x) x := by
    have : (fun y => (P (X 0 ⁻¹' Iic y)).toReal) = cdf (P.map (X 0)) := by
      funext y
      rw [cdf_eq_real, measureReal_def, Measure.map_apply (hMeas 0) measurableSet_Iic]
    rw [this]
    exact fun x => (cdf (P.map (X 0))).right_continuous x
  have hsub : {ω | ∃ x : ℝ, η < (empiricalCount X n ω x : ℝ) / ((n + 1 : ℕ) : ℝ) -
      (P (X 0 ⁻¹' Iic x)).toReal} ⊆ ⋃ k, G k := by
    rintro ω ⟨x, hx⟩
    have hgap : 0 < (empiricalCount X n ω x : ℝ) / ((n + 1 : ℕ) : ℝ) - η -
        (P (X 0 ⁻¹' Iic x)).toReal := by linarith
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp (hrc x) _ hgap
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + δ by linarith)
    have hFq := hδ' (show (q : ℝ) ∈ Ici x from hq1.le)
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hFq
    obtain ⟨j, rfl⟩ := he q
    refine mem_iUnion.mpr ⟨j + 1, ((e j : ℚ) : ℝ),
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), rfl⟩, ?_⟩
    have hK : (empiricalCount X n ω x : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        (empiricalCount X n ω (e j) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      gcongr
      exact empiricalCount_mono X n ω hq1.le
    linarith [hFq.2]
  calc _ ≤ P (⋃ k, G k) := measure_mono hsub
    _ = ⨆ k, P (G k) := hGmono.measure_iUnion
    _ ≤ _ := iSup_le fun k =>
      measure_exists_mem_empiricalCDF_sub_gt_le X hMeas hIndep hIdent n hη _

end OneSided

/-- **Dvoretzky–Kiefer–Wolfowitz inequality with Massart's constant.** Let `X₀, X₁, …` be
independent real random variables on a probability space, each with the law of `X₀`, and let
`F(x) = P(X₀ ≤ x)`. For every `n` and every `ε > 0`, the empirical distribution function
`F_{n+1}(x) = #{i ≤ n : X_i ≤ x} / (n + 1)` of the first `n + 1` observations satisfies
`P(∃ x, |F_{n+1}(x) - F(x)| > ε) ≤ 2 exp(-2 (n + 1) ε²)`. This is the two-sided form of
P. Massart, *The tight constant in the Dvoretzky–Kiefer–Wolfowitz inequality*, Ann. Probab. 18
(1990) 1269–1283, Theorem 1 (a one-sided bound, as stated in H. W. J. Reeve, arXiv:2403.16651v1,
p. 3), obtained by a union bound over the two deviations. Reeve's Corollary 2 gives the one-sided
bound for an arbitrary distribution function `F` and every level. The constant is unspecified in
A. Dvoretzky, J. Kiefer and J. Wolfowitz, Ann. Math. Statist. 27 (1956) 642–669. -/
public theorem measure_exists_abs_empiricalCDF_sub_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n))
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    P {ω | ∃ x : ℝ, ε < |(empiricalCount X n ω x : ℝ) / ((n + 1 : ℕ) : ℝ) -
        (P (X 0 ⁻¹' Set.Iic x)).toReal|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * ε ^ 2)) := by
  have hsub : {ω | ∃ x : ℝ, ε < |(empiricalCount X n ω x : ℝ) / ((n + 1 : ℕ) : ℝ) -
      (P (X 0 ⁻¹' Set.Iic x)).toReal|} ⊆
      {ω | ∃ x : ℝ, ε < (empiricalCount X n ω x : ℝ) / ((n + 1 : ℕ) : ℝ) -
        (P (X 0 ⁻¹' Set.Iic x)).toReal} ∪
      {ω | ∃ y : ℝ, ε < (empiricalCount (fun i ω => -X i ω) n ω y : ℝ) / ((n + 1 : ℕ) : ℝ) -
        (P ((fun ω => -X 0 ω) ⁻¹' Set.Iic y)).toReal} := by
    rintro ω ⟨x, hx⟩
    rcases lt_abs.mp hx with h | h
    · exact Or.inl ⟨x, h⟩
    · exact Or.inr (setOf_exists_sub_empiricalCDF_gt_subset X (hMeas 0) n hε ⟨x, by linarith⟩)
  have hY := measure_exists_empiricalCDF_sub_gt_le (fun i ω => -X i ω) (fun i => (hMeas i).neg)
    (hIndep.comp (fun _ => Neg.neg) (fun _ => measurable_neg))
    (fun i => (hIdent i).comp measurable_neg) n hε
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * ε ^ 2)) +
        ENNReal.ofReal (Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * ε ^ 2)) :=
      add_le_add (measure_exists_empiricalCDF_sub_gt_le X hMeas hIndep hIdent n hε) hY
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

end MathlibExt.Probability.Statistics.DKWInequalityWanted
