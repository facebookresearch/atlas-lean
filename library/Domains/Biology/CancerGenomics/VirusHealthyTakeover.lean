/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold
public import Domains.Biology.CancerGenomics.VirusLyticAggressiveness

import Domains.Biology.Dynamics.StochasticCRNRegeneration
import MathlibExt.Probability.BranchingProcess.GaltonWatson
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Healthy-population extinction in the lysis–lysogeny model

* `healthyExtinctionProbability_iff` characterizes almost-sure healthy-population extinction.
-/

@[expose] public section

namespace WantedExt.Biology.VirusHealthyTakeoverWanted

open MeasureTheory
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped ENNReal NNReal

/-- Healthy-population extinction probability for the jump-and-hold process with event kernel
`P` and event rate $x + (1 + \lambda) y$, started from `s₀`. The rate at `(0, 0)` is padded to `1`
for fictitious self-loops. Extinction is observed at integer times: zero healthy cells is
absorbing for the virus model, so for the non-explosive model with finite offspring means this
is the event $T_X < \infty$ where $T_X = \inf\{t \ge 0 : X(t) = 0\}$. -/
noncomputable def healthyExtinctionProbability (lambda : ℝ≥0)
    (P : (ℕ × ℕ) → PMF (ℕ × ℕ)) (s₀ : ℕ × ℕ) : ℝ :=
  (JumpHold.inputMeasure P).real {ω | ∃ n : ℕ,
    (JumpHold.path (fun s : ℕ × ℕ =>
      max 1 ((s.1 : ℝ) + (1 + (lambda : ℝ)) * (s.2 : ℝ))) s₀ ω (n : ℝ)).1 = 0}

/-- The Malthusian parameter $\alpha = E(\xi) - 1$ of the healthy population in the absence of
virus, where $\xi \sim p$ is the offspring law. Under the finite-mean hypothesis this is the
expected offspring count minus one. -/
noncomputable def malthusianAlpha (p : PMF ℕ) : ℝ :=
  (∑' k : ℕ, (k : ℝ≥0∞) * p k).toReal - 1

section Helpers

open Filter Topology ProbabilityTheory VirusLyticAggressivenessWanted
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration

private noncomputable def totalRate (lambda : ℝ≥0) (s : ℕ × ℕ) : ℝ≥0∞ :=
  (s.1 : ℝ≥0∞) + (1 + (lambda : ℝ≥0∞)) * (s.2 : ℝ≥0∞)

private noncomputable def holdRate (lambda : ℝ≥0) (s : ℕ × ℕ) : ℝ :=
  max 1 ((s.1 : ℝ) + (1 + (lambda : ℝ)) * (s.2 : ℝ))

private lemma holdRate_pos (lambda : ℝ≥0) (s : ℕ × ℕ) :
    0 < holdRate lambda s :=
  zero_lt_one.trans_le (le_max_left _ _)

private lemma ofReal_holdRate {lambda : ℝ≥0} {s : ℕ × ℕ} (hs : s ≠ (0, 0)) :
    ENNReal.ofReal (holdRate lambda s) = totalRate lambda s := by
  have hl : 0 ≤ (lambda : ℝ) := lambda.coe_nonneg
  have h : 1 ≤ (s.1 : ℝ) + (1 + (lambda : ℝ)) * (s.2 : ℝ) := by
    obtain ⟨x, y⟩ := s
    have hxy : 1 ≤ x + y := by
      by_contra! h
      apply hs
      congr <;> omega
    have hxy' : (1 : ℝ) ≤ (x : ℝ) + y := by exact_mod_cast hxy
    simpa using hxy'.trans (show (x : ℝ) + y ≤ x + (1 + (lambda : ℝ)) * y by
      nlinarith [mul_nonneg hl (Nat.cast_nonneg y)])
  rw [holdRate, max_eq_right h, totalRate,
    ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one hl]
  simp

private lemma totalRate_ne_top (lambda : ℝ≥0) (s : ℕ × ℕ) :
    totalRate lambda s ≠ ⊤ := by
  unfold totalRate
  finiteness

private lemma tsum_destination {α : Type*} [DecidableEq α] (d : ℕ → α)
    (w : ℕ → ℝ≥0∞) (f : α → ℝ≥0∞) :
    (∑' z, (∑' k, if z = d k then w k else 0) * f z) =
      ∑' k, w k * f (d k) := by
  classical
  simp only [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun k => ?_
  rw [tsum_eq_single (d k)]
  · simp
  · intro z hz
    simp [hz]

private lemma tsum_eventRate (p γ : PMF ℕ) (lambda : ℝ≥0) (s : ℕ × ℕ)
    (f : (ℕ × ℕ) → ℝ≥0∞) :
    (∑' z, eventRate p γ lambda s z * f z) =
      (∑' k, (s.1 : ℝ≥0∞) * p k * f (s.1 + k - 1, s.2)) +
      (∑' k, (if 1 ≤ k then (s.2 : ℝ≥0∞) * p k else 0) *
        f (s.1, s.2 + k - 1)) +
      ∑' k, (s.2 : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * γ k *
        f (s.1 - min s.1 k, s.2 - 1 + min s.1 k) := by
  have h (z : ℕ × ℕ) (k : ℕ) :
      (if 1 ≤ k ∧ z = (s.1, s.2 + k - 1) then (s.2 : ℝ≥0∞) * p k else 0) =
      if z = (s.1, s.2 + k - 1) then
        (if 1 ≤ k then (s.2 : ℝ≥0∞) * p k else 0) else 0 := by
    by_cases hk : 1 ≤ k <;> simp [hk]
  simp only [eventRate, h, add_mul, tsum_add]
  rw [tsum_destination, tsum_destination, tsum_destination]

private lemma totalRate_mul_tsum {p γ : PMF ℕ} {lambda : ℝ≥0} {P : (ℕ × ℕ) → PMF (ℕ × ℕ)}
    (hP : IsVirusKernel p γ lambda P) {s : ℕ × ℕ} (hs : s ≠ (0, 0))
    (f : (ℕ × ℕ) → ℝ≥0∞) :
    totalRate lambda s * (∑' z, P s z * f z) = ∑' z, eventRate p γ lambda s z * f z := by
  have h := hP s
  rw [ite_eq_right hs] at h
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [← mul_assoc, h z, ← totalRate, mul_comm (totalRate lambda s), ENNReal.div_mul_cancel]
  · rw [← ofReal_holdRate hs]
    exact (ENNReal.ofReal_pos.mpr (holdRate_pos lambda s)).ne'
  · exact totalRate_ne_top lambda s

private lemma tsum_eventRate_one {p γ : PMF ℕ} {lambda : ℝ≥0} {P : (ℕ × ℕ) → PMF (ℕ × ℕ)}
    (hP : IsVirusKernel p γ lambda P) {s : ℕ × ℕ} (hs : s ≠ (0, 0)) :
    (∑' z, eventRate p γ lambda s z) = totalRate lambda s := by
  simpa [PMF.tsum_coe] using (totalRate_mul_tsum hP hs fun _ => 1).symm

private lemma support_fst_eq_zero {p γ : PMF ℕ} {lambda : ℝ≥0} {P : (ℕ × ℕ) → PMF (ℕ × ℕ)}
    (hP : IsVirusKernel p γ lambda P) {s z : ℕ × ℕ}
    (hs : s.1 = 0) (hz : z ∈ (P s).support) : z.1 = 0 := by
  have h := hP s
  by_cases hzero : s = (0, 0)
  · rw [ite_eq_left hzero] at h
    have hz' : z = s := by simpa [h] using hz
    exact hz'.symm ▸ hs
  · rw [ite_eq_right hzero] at h
    by_contra hn
    have hne₂ (k : ℕ) : z ≠ (s.1, s.2 + k - 1) := fun he => hn ((congrArg Prod.fst he).trans hs)
    have hne₃ (k : ℕ) : z ≠ (s.1 - min s.1 k, s.2 - 1 + min s.1 k) := fun he =>
      hn (by simpa [hs] using congrArg Prod.fst he)
    exact (PMF.mem_support_iff _ _).mp hz (by
      rw [h z]
      simp only [eventRate, hne₂, hne₃, and_false, ite_false, tsum_zero, add_zero]
      simp [hs])

private lemma path_extinction_iff_chain_hit {p γ : PMF ℕ} {lambda : ℝ≥0}
    {P : (ℕ × ℕ) → PMF (ℕ × ℕ)} (hP : IsVirusKernel p γ lambda P) (s : ℕ × ℕ)
    (hT : ∀ᵐ ω ∂JumpHold.inputMeasure P, Tendsto (JumpHold.jumpTime (holdRate lambda) s ω)
      atTop atTop) :
    ∀ᵐ ω ∂JumpHold.inputMeasure P,
      (∃ t : ℕ, (JumpHold.path (holdRate lambda) s ω (t : ℝ)).1 = 0) ↔
      ∃ n : ℕ, (ctmcJumpChain s ω n).1 = 0 := by
  filter_upwards [hT, JumpHold.ae_clock_nonneg P, JumpHold.ae_step_mem_support P]
    with ω hTω hE hω
  have hq := holdRate_pos lambda
  have hmono : Monotone (JumpHold.jumpTime (holdRate lambda) s ω) :=
    monotone_nat_of_le_succ fun n => by
      simp only [JumpHold.jumpTime, Finset.sum_range_succ]
      exact le_add_of_nonneg_right (div_nonneg (hE n) (hq _).le)
  have hfind (t : ℕ) : ∃ k, JumpHold.jumpTime (holdRate lambda) s ω k ≤ (t : ℝ) ∧
      (t : ℝ) < JumpHold.jumpTime (holdRate lambda) s ω (k + 1) := by
    obtain ⟨m, hm⟩ := (hTω.eventually_gt_atTop (t : ℝ)).exists
    let h : ∃ k, (t : ℝ) < JumpHold.jumpTime (holdRate lambda) s ω k := ⟨m, hm⟩
    rcases he : Nat.find h with _ | k
    · have := Nat.find_spec h
      rw [he] at this
      exfalso
      exact (not_lt_of_ge (Nat.cast_nonneg t)) (by simpa [JumpHold.jumpTime] using this)
    · exact ⟨k, le_of_not_gt (Nat.find_min h (by omega)), he ▸ Nat.find_spec h⟩
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨k, hk, hk'⟩ := hfind t
    exact ⟨k, JumpHold.path_eq_ctmcJumpChain hq hE hk hk' ▸ ht⟩
  · rintro ⟨n, hn⟩
    have habs (j : ℕ) : (ctmcJumpChain s ω (n + j)).1 = 0 := by
      induction j with
      | zero => exact hn
      | succ j ih => exact support_fst_eq_zero hP ih (hω (n + j) _)
    let t := ⌈JumpHold.jumpTime (holdRate lambda) s ω n⌉₊
    have hnt : JumpHold.jumpTime (holdRate lambda) s ω n ≤ (t : ℝ) := Nat.le_ceil _
    obtain ⟨k, hk, hk'⟩ := hfind t
    have hnk : n ≤ k := by
      by_contra! hkn
      exact (not_lt_of_ge ((hmono hkn).trans hnt)) hk'
    refine ⟨t, ?_⟩
    rw [JumpHold.path_eq_ctmcJumpChain hq hE hk hk']
    simpa [Nat.add_sub_of_le hnk] using habs (k - n)

private def population (s : ℕ × ℕ) : ℕ := s.1 + s.2

private lemma tsum_eventRate_population_add_one (p γ : PMF ℕ) (lambda : ℝ≥0) (s : ℕ × ℕ) :
    (∑' z, eventRate p γ lambda s z * ((population z : ℝ≥0∞) + 1)) =
      totalRate lambda s * (population s : ℝ≥0∞) +
        (population s : ℝ≥0∞) * (∑' k : ℕ, (k : ℝ≥0∞) * p k) := by
  obtain ⟨x, y⟩ := s
  rw [tsum_eventRate]
  let v : ℝ≥0∞ := population (x, y)
  have h₁ (k : ℕ) :
      (x : ℝ≥0∞) * p k * ((population (x + k - 1, y) : ℝ≥0∞) + 1) =
      (x : ℝ≥0∞) * p k * (v + k) := by
    by_cases hx : x = 0
    · simp [hx]
    · have ht : population (x + k - 1, y) + 1 = population (x, y) + k := by
        simp only [population]
        omega
      exact congrArg ((x : ℝ≥0∞) * p k * ·) (by dsimp only [v]; exact_mod_cast ht)
  have h₂ (k : ℕ) :
      (if 1 ≤ k then (y : ℝ≥0∞) * p k else 0) *
          ((population (x, y + k - 1) : ℝ≥0∞) + 1) +
        (if k = 0 then (y : ℝ≥0∞) * p k * v else 0) =
      (y : ℝ≥0∞) * p k * (v + k) := by
    rcases k with _ | k
    · simp
    · have ht : population (x, y + (k + 1) - 1) + 1 = population (x, y) + (k + 1) := by
        simp only [population]
        omega
      simp only [Nat.le_add_left, ite_true, Nat.succ_ne_zero, ite_false, add_zero]
      exact congrArg ((y : ℝ≥0∞) * p (k + 1) * ·) (by dsimp only [v]; exact_mod_cast ht)
  have h₃ (k : ℕ) :
      (y : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * γ k *
          ((population (x - min x k, y - 1 + min x k) : ℝ≥0∞) + 1) =
      (y : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * γ k * v := by
    by_cases hy : y = 0
    · simp [hy]
    · have ht : population (x - min x k, y - 1 + min x k) + 1 = population (x, y) := by
        have := min_le_left x k
        simp only [population]
        omega
      exact congrArg ((y : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * γ k * ·)
        (by dsimp only [v]; exact_mod_cast ht)
  have hsum (a : ℝ≥0∞) :
      (∑' k : ℕ, a * p k * (v + k)) = a * (v + ∑' k : ℕ, (k : ℝ≥0∞) * p k) := by
    have hk : (∑' k : ℕ, p k * (k : ℝ≥0∞)) = ∑' k : ℕ, (k : ℝ≥0∞) * p k :=
      tsum_congr fun _ => mul_comm _ _
    simp only [mul_assoc a, ENNReal.tsum_mul_left, mul_add, tsum_add, ENNReal.tsum_mul_right,
      PMF.tsum_coe, one_mul, hk]
  have hlysis :
      (∑' k, (y : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * γ k * v) =
      (y : ℝ≥0∞) * p 0 * v + (y : ℝ≥0∞) * (lambda : ℝ≥0∞) * v := by
    calc _ = ∑' k, ((y : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * v) * γ k :=
          tsum_congr fun _ => by ring
      _ = _ := by rw [ENNReal.tsum_mul_left, γ.tsum_coe, mul_one, mul_add, add_mul]
  have hz : (∑' k : ℕ, if k = 0 then (y : ℝ≥0∞) * p k * v else 0) =
      (y : ℝ≥0∞) * p 0 * v := by simp
  simp only [h₁, h₃, hlysis]
  rw [← add_assoc, add_assoc (∑' k : ℕ, (x : ℝ≥0∞) * p k * (v + k)),
    ← hz, ← tsum_add]
  simp only [h₂, hsum]
  simp only [totalRate, population, Nat.cast_add]
  unfold v
  simp only [population, Nat.cast_add]
  ring

private lemma lintegral_population (P : (ℕ × ℕ) → PMF (ℕ × ℕ)) (s : ℕ × ℕ) :
    ∫⁻ z, (population z : ℝ≥0∞) ∂(P s).toMeasure = ∑' z, P s z * (population z : ℝ≥0∞) := by
  rw [lintegral_countable']
  exact tsum_congr fun z => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), mul_comm]

private lemma totalRate_mul_mean_population_add_one {p γ : PMF ℕ} {lambda : ℝ≥0}
    {P : (ℕ × ℕ) → PMF (ℕ × ℕ)} (hP : IsVirusKernel p γ lambda P)
    {s : ℕ × ℕ} (hs : s ≠ (0, 0)) :
    totalRate lambda s * (1 + ∫⁻ z, (population z : ℝ≥0∞) ∂(P s).toMeasure) =
      totalRate lambda s * (population s : ℝ≥0∞) +
        (population s : ℝ≥0∞) * (∑' k : ℕ, (k : ℝ≥0∞) * p k) := by
  rw [lintegral_population, ← tsum_eventRate_population_add_one p γ]
  rw [← totalRate_mul_tsum hP hs]
  congr 1
  conv_rhs => simp only [mul_add, mul_one, tsum_add, PMF.tsum_coe, add_comm]

private lemma drift_population {p γ : PMF ℕ} {lambda : ℝ≥0} {P : (ℕ × ℕ) → PMF (ℕ × ℕ)}
    (hP : IsVirusKernel p γ lambda P) (c : ℝ) (hc : 0 ≤ c)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * p k) ≤ 1 + ENNReal.ofReal c)
    (s : ℕ × ℕ) :
    ENNReal.ofReal (holdRate lambda s) * (∫⁻ z, (population z : ℝ≥0∞) ∂(P s).toMeasure) ≤
      ENNReal.ofReal (holdRate lambda s + c) * (population s : ℝ≥0∞) := by
  by_cases hs : s = (0, 0)
  · subst s
    have h := hP (0, 0)
    simp only [↓reduceIte] at h
    rw [h, PMF.toMeasure_pure, lintegral_dirac']
    · simp [population]
    · exact measurable_of_countable _
  · have hpop : (population s : ℝ≥0∞) ≤ totalRate lambda s := by
      simp only [population, Nat.cast_add, totalRate, add_mul, one_mul]
      rw [← add_assoc]
      exact self_le_add_right _ _
    have h := totalRate_mul_mean_population_add_one hP hs
    rw [ENNReal.ofReal_add (holdRate_pos lambda s).le hc, ofReal_holdRate hs]
    rw [mul_add, mul_one] at h
    apply (ENNReal.add_le_add_iff_left (totalRate_ne_top lambda s)).mp
    rw [h]
    calc _ ≤ totalRate lambda s * (population s : ℝ≥0∞) +
          (population s : ℝ≥0∞) * (1 + ENNReal.ofReal c) := by gcongr
      _ = (totalRate lambda s + ENNReal.ofReal c) * (population s : ℝ≥0∞) +
          (population s : ℝ≥0∞) := by ring
      _ ≤ (totalRate lambda s + ENNReal.ofReal c) * (population s : ℝ≥0∞) +
          totalRate lambda s := add_le_add le_rfl hpop
      _ = _ := add_comm _ _

private lemma nonexplosion {p γ : PMF ℕ} {lambda : ℝ≥0} {P : (ℕ × ℕ) → PMF (ℕ × ℕ)}
    (hP : IsVirusKernel p γ lambda P)
    (hp_mean : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤)
    (hγ_mean : (∑' k : ℕ, (k : ℝ≥0∞) * γ k) < ⊤) (s : ℕ × ℕ) :
    ∀ᵐ ω ∂JumpHold.inputMeasure P, Tendsto (JumpHold.jumpTime (holdRate lambda) s ω)
      atTop atTop := by
  let m := (∑' k : ℕ, (k : ℝ≥0∞) * p k) + ∑' k : ℕ, (k : ℝ≥0∞) * γ k
  let c := m.toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hm : (∑' k : ℕ, (k : ℝ≥0∞) * p k) ≤ 1 + ENNReal.ofReal c := by
    have ht : m ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hp_mean.ne, hγ_mean.ne⟩
    rw [show c = m.toReal from rfl, ENNReal.ofReal_toReal ht]
    exact le_self_add.trans le_add_self
  refine JumpHold.ae_tendsto_jumpTime_atTop (V := fun z => (population z : ℝ≥0))
    (holdRate_pos lambda) hc ?_ ?_ s
  · simpa only [ENNReal.coe_natCast] using drift_population hP c hc hm
  · intro m
    refine ⟨max 1 ((1 + (lambda : ℝ)) * (m : ℝ)), fun z hz => max_le_max le_rfl ?_⟩
    have hz' : (population z : ℝ) < (m : ℝ) := by exact_mod_cast hz
    simp only [population, Nat.cast_add] at hz'
    nlinarith [lambda.coe_nonneg, mul_nonneg lambda.coe_nonneg (Nat.cast_nonneg z.1),
      mul_nonneg lambda.coe_nonneg (sub_nonneg.mpr hz'.le)]

private abbrev State := ℕ × ℕ

private abbrev Steps := ℕ → (State → State) × ℝ

private def hitEvent (s : State) (I : Set ℕ) : Set Steps :=
  {ω | ∃ n ∈ I, (ctmcJumpChain s ω n).1 = 0}

private lemma measurableSet_hitEvent (s : State) (I : Set ℕ) :
    MeasurableSet (hitEvent s I) := by
  have h : hitEvent s I =
      ⋃ n ∈ I, (fun ω => (ctmcJumpChain s ω n).1) ⁻¹' {0} := by
    ext ω
    simp [hitEvent]
  rw [h]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    (measurable_jumpChain s n).fst (measurableSet_singleton _)

private noncomputable def hitProbability (P : State → PMF State) (I : Set ℕ) (s : State) : ℝ≥0∞ :=
  JumpHold.inputMeasure P (hitEvent s I)

private lemma hitProbability_le_one (P : State → PMF State) (I : Set ℕ) (s : State) :
    hitProbability P I s ≤ 1 := prob_le_one

private lemma hitProbability_univ_eq_iSup (P : State → PMF State) (s : State) :
    hitProbability P Set.univ s = ⨆ n : ℕ, hitProbability P (Set.Iic n) s := by
  have hu : hitEvent s Set.univ = ⋃ n : ℕ, hitEvent s (Set.Iic n) := by
    ext ω
    simp only [hitEvent, Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_iUnion, Set.mem_Iic]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
  have hm : Monotone fun n : ℕ => hitEvent s (Set.Iic n) :=
    fun _ _ h _ ⟨k, hk, hk'⟩ => ⟨k, hk.trans h, hk'⟩
  simp only [hitProbability, hu, hm.measure_iUnion]

private lemma hitProbability_step (P : State → PMF State) {s : State} (hs : s.1 ≠ 0)
    {I J : Set ℕ} (hIJ : ∀ n : ℕ, n + 1 ∈ I ↔ n ∈ J) :
    hitProbability P I s = ∑' z, P s z * hitProbability P J z := by
  have h := lintegral_comp_first P s
    (F := fun z => (hitEvent z J).indicator 1)
    (fun z => measurable_one.indicator (measurableSet_hitEvent z J))
  simp only [lintegral_indicator_one (measurableSet_hitEvent _ _)] at h
  change _ = (∑' z, P s z * hitProbability P J z) at h
  rw [← h, hitProbability, ← lintegral_indicator_one (measurableSet_hitEvent s I)]
  refine lintegral_congr fun ω => ?_
  have hmem : ω ∈ hitEvent s I ↔ ctmcShift 1 ω ∈ hitEvent ((ω 0).1 s) J := by
    constructor
    · rintro ⟨n, hn, hz⟩
      cases n with
      | zero => exact (hs hz).elim
      | succ n => exact ⟨n, (hIJ n).mp hn, by rwa [← JumpHold.ctmcJumpChain_succ_eq]⟩
    · rintro ⟨n, hn, hz⟩
      exact ⟨n + 1, (hIJ n).mpr hn, by rwa [JumpHold.ctmcJumpChain_succ_eq]⟩
  by_cases hω : ω ∈ hitEvent s I <;> simp [hω, ← hmem]

private lemma extinction_eq_hitProbability {p γ : PMF ℕ} {lambda : ℝ≥0}
    {P : State → PMF State} (hP : IsVirusKernel p γ lambda P)
    (hp_mean : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤)
    (hγ_mean : (∑' k : ℕ, (k : ℝ≥0∞) * γ k) < ⊤) (s : State) :
    healthyExtinctionProbability lambda P s = (hitProbability P Set.univ s).toReal := by
  change (JumpHold.inputMeasure P).real
      {ω | ∃ n : ℕ, (JumpHold.path (holdRate lambda) s ω (n : ℝ)).1 = 0} =
    (JumpHold.inputMeasure P).real (hitEvent s Set.univ)
  exact measureReal_congr ((path_extinction_iff_chain_hit hP s
    (nonexplosion hP hp_mean hγ_mean s)).mono fun _ h => by simpa [hitEvent] using h)

private lemma hitProbability_eq_one_of_probability_eq_one {p γ : PMF ℕ} {lambda : ℝ≥0}
    {P : State → PMF State} (hP : IsVirusKernel p γ lambda P)
    (hp_mean : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤)
    (hγ_mean : (∑' k : ℕ, (k : ℝ≥0∞) * γ k) < ⊤) {s : State}
    (h : healthyExtinctionProbability lambda P s = 1) : hitProbability P Set.univ s = 1 := by
  rw [extinction_eq_hitProbability hP hp_mean hγ_mean] at h
  have ht : hitProbability P Set.univ s ≠ ⊤ :=
    (hitProbability_le_one P _ s).trans_lt ENNReal.one_lt_top |>.ne
  rw [← ENNReal.ofReal_toReal ht, h, ENNReal.ofReal_one]

private lemma hitProbability_le_of_superharmonic (P : State → PMF State) (f : State → ℝ≥0∞)
    (hzero : ∀ z, z.1 = 0 → 1 ≤ f z)
    (hstep : ∀ z, z.1 ≠ 0 → (∑' w, P z w * f w) ≤ f z) (s : State) :
    hitProbability P Set.univ s ≤ f s := by
  rw [hitProbability_univ_eq_iSup]
  apply iSup_le
  intro n
  induction n generalizing s with
  | zero =>
    by_cases hs : s.1 = 0
    · exact (hitProbability_le_one P _ s).trans (hzero s hs)
    · have he : hitEvent s (Set.Iic 0) = ∅ := by
        ext ω
        simp [hitEvent, hs, ctmcJumpChain]
      simp [hitProbability, he]
  | succ n ih =>
    by_cases hs : s.1 = 0
    · exact (hitProbability_le_one P _ s).trans (hzero s hs)
    · rw [hitProbability_step P hs (I := Set.Iic (n + 1)) (J := Set.Iic n)
        (fun k => Nat.add_le_add_iff_right)]
      exact (tsum_le_tsum fun w => mul_le_mul_right (ih w) _).trans (hstep s hs)

private lemma hitProbability_eq_one_of_step_pos (P : State → PMF State) {s z : State}
    (hs : s.1 ≠ 0) (hz : 0 < P s z) (h : hitProbability P Set.univ s = 1) :
    hitProbability P Set.univ z = 1 := by
  by_contra hn
  rw [hitProbability_step P hs (I := Set.univ) (J := Set.univ) (fun _ => Iff.rfl)] at h
  have hlt := (hitProbability_le_one P Set.univ z).lt_of_ne hn
  have hsum : (∑' w, P s w * hitProbability P Set.univ w) < ∑' w, P s w := by
    refine ENNReal.tsum_lt_tsum (i := z) (by rw [h]; exact ENNReal.one_ne_top) (fun w => ?_) ?_
    · exact mul_le_of_le_one_right bot_le (hitProbability_le_one P _ w)
    · simpa only [mul_comm, one_mul, mul_one] using
        ENNReal.mul_lt_mul_left (ne_of_gt hz) ((P s).apply_ne_top z) hlt
  rw [(P s).tsum_coe, h] at hsum
  exact (lt_irrefl _ hsum).elim

private lemma fixedPoint_of_pos_alpha (p : PMF ℕ)
    (hp_one : p 1 ≠ 1) (hα : 0 < malthusianAlpha p) :
    ∃ a : ℝ≥0∞, a < 1 ∧ (∑' k, p k * a ^ k) = a := by
  open MathlibExt.Probability in
  let a := GaltonWatson.extinctionProb p.toMeasure
  have h₁ : p.toMeasure {1} ≠ 1 := by
    rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (1 : ℕ))]
  have hm : GaltonWatson.mean p.toMeasure = ∑' k : ℕ, (k : ℝ≥0∞) * p k := by
    rw [GaltonWatson.mean, lintegral_countable']
    exact tsum_congr fun k => by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
  have hne : a ≠ 1 := by
    intro he
    have hle := (GaltonWatson.extinctionProb_eq_one_iff p.toMeasure h₁).mp he
    rw [hm] at hle
    have hle' := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [ENNReal.toReal_one] at hle'
    exact (not_lt_of_ge hle') (sub_pos.mp hα)
  obtain ⟨ha, ha'⟩ := (GaltonWatson.isLeast_extinctionProb p.toMeasure).1
  have ha₀ : 0 ≤ a := ha.1
  have ha₁ : a ≤ 1 := ha.2
  have hf : (∑' k, p k * ENNReal.ofReal a ^ k) ≤ 1 := by
    rw [← p.tsum_coe]
    exact tsum_le_tsum fun k =>
      mul_le_of_le_one_right bot_le (pow_le_one₀ zero_le (ENNReal.ofReal_le_one.mpr ha₁))
  refine ⟨ENNReal.ofReal a, ENNReal.ofReal_lt_one.mpr (lt_of_le_of_ne ha₁ hne), ?_⟩
  rw [← ENNReal.ofReal_toReal (hf.trans_lt ENNReal.one_lt_top).ne]
  congr 1
  change pgf id p.toMeasure a = a at ha'
  calc
    _ = pgf id p.toMeasure a := by
      rw [pgf_eq_tsum id p.toMeasure measurable_id (by rwa [abs_of_nonneg ha₀])]
      rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (p.apply_ne_top k)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
      exact tsum_congr fun k => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha₀, mul_comm]
        change a ^ k * (p k).toReal = a ^ k * (p.toMeasure {k}).toReal
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
    _ = a := ha'

private lemma hitProbability_le_pow_at_zero_infected {p γ : PMF ℕ} {lambda : ℝ≥0}
    {P : State → PMF State} (hP : IsVirusKernel p γ lambda P) {a : ℝ≥0∞}
    (ha : a ≤ 1) (hfix : (∑' k, p k * a ^ k) = a) (x : ℕ) :
    hitProbability P Set.univ (x, 0) ≤ a ^ x := by
  let f : State → ℝ≥0∞ := fun s => if s.2 = 0 then a ^ s.1 else 1
  have hf (s : State) : f s ≤ 1 := by
    simp only [f]
    split
    · exact pow_le_one₀ zero_le ha
    · rfl
  have h := hitProbability_le_of_superharmonic P f ?_ ?_ (x, 0)
  · simpa [f] using h
  · intro z hz
    simp [f, hz]
  · rintro ⟨x, y⟩ hx
    by_cases hy : y = 0
    · subst y
      have hs : (x, 0) ≠ (0, 0) := fun e => hx (congrArg Prod.fst e)
      have hr : totalRate lambda (x, 0) = (x : ℝ≥0∞) := by simp [totalRate]
      have hr₀ : totalRate lambda (x, 0) ≠ 0 := by
        rw [hr]
        exact_mod_cast hx
      apply (ENNReal.mul_le_mul_iff_right hr₀ (totalRate_ne_top lambda _)).mp
      rw [totalRate_mul_tsum hP hs, tsum_eventRate, hr]
      simp only [f, Nat.cast_zero, zero_mul, ite_self, tsum_zero, add_zero, ↓reduceIte]
      have he (k : ℕ) : x + k - 1 = (x - 1) + k := by
        change x ≠ 0 at hx
        omega
      simp only [he, pow_add]
      calc _ = ((x : ℝ≥0∞) * a ^ (x - 1)) * ∑' k, p k * a ^ k := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun k => by ring
        _ = (x : ℝ≥0∞) * a ^ x := by
          rw [hfix, mul_assoc, ← pow_succ]
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hx)]
        _ ≤ _ := le_rfl
    · calc _ ≤ ∑' z, P (x, y) z := tsum_le_tsum fun z => mul_le_of_le_one_right bot_le (hf z)
        _ = f (x, y) := by simp [f, hy, PMF.tsum_coe]

private lemma positive_lysis_step {p γ : PMF ℕ} {lambda : ℝ≥0} {P : State → PMF State}
    (hP : IsVirusKernel p γ lambda P) (hlytic : 0 < p 0 ∨ 0 < lambda) (hγ : 0 < γ 0)
    (x y : ℕ) : 0 < P (x, y + 1) (x, y) := by
  have hlysis : 0 < p 0 + (lambda : ℝ≥0∞) := by
    rcases hlytic with hp | hl
    · exact hp.trans_le (le_self_add)
    · exact (show 0 < (lambda : ℝ≥0∞) by exact_mod_cast hl).trans_le le_add_self
  have h := hP (x, y + 1)
  have hs : (x, y + 1) ≠ (0, 0) := by simp
  rw [ite_eq_right hs] at h
  rw [h (x, y), ← totalRate]
  refine ENNReal.div_pos (ne_of_gt ?_) (totalRate_ne_top lambda _)
  have hle : ((y + 1 : ℕ) : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * γ 0 ≤
      eventRate p γ lambda (x, y + 1) (x, y) := by
    unfold eventRate
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (le_tsum _ 0)
    simp
  exact (ENNReal.mul_pos (ENNReal.mul_pos (by positivity) hlysis.ne').ne' hγ.ne').trans_le hle

private lemma necessity {p γ : PMF ℕ} {lambda : ℝ≥0} {P : State → PMF State}
    (hP : IsVirusKernel p γ lambda P) (hp_mean : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤)
    (hγ_mean : (∑' k : ℕ, (k : ℝ≥0∞) * γ k) < ⊤)
    (hp_one : p 1 ≠ 1) (hlytic : 0 < p 0 ∨ 0 < lambda) {x y : ℕ} (hx : 1 ≤ x)
    (h : healthyExtinctionProbability lambda P (x, y) = 1) :
    malthusianAlpha p ≤ 0 ∨ γ 0 = 0 := by
  by_contra! hn
  obtain ⟨a, ha, hfix⟩ := fixedPoint_of_pos_alpha p hp_one hn.1
  have hγ : 0 < γ 0 := pos_of_ne_zero hn.2
  have hp := hitProbability_eq_one_of_probability_eq_one hP hp_mean hγ_mean h
  clear h
  have hz : hitProbability P Set.univ (x, 0) = 1 := by
    induction y with
    | zero => exact hp
    | succ y ih =>
      exact ih (hitProbability_eq_one_of_step_pos P (s := (x, y + 1)) (Nat.ne_of_gt hx)
        (positive_lysis_step hP hlytic hγ x y) hp)
  have hlt : a ^ x < 1 := by
    obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
    rw [pow_succ]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le ha.le)).trans_lt ha
  exact (not_le.mpr hlt) (hz ▸ hitProbability_le_pow_at_zero_infected hP ha.le hfix x)

private lemma p_zero_pos_of_mean_le_one (p : PMF ℕ) (hp_one : p 1 ≠ 1)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * p k) ≤ 1) : 0 < p 0 := by
  by_contra! hp_zero
  have hp₀ : p 0 = 0 := bot_unique hp_zero
  have hsome : ∃ k : ℕ, 2 ≤ k ∧ 0 < p k := by
    by_contra! hn
    have h := p.tsum_coe
    rw [tsum_eq_single 1] at h
    · exact hp_one h
    · intro k hk
      by_cases hk₀ : k = 0
      · simpa [hk₀] using hp₀
      · exact bot_unique (hn k (by omega))
  obtain ⟨k, hk, hp⟩ := hsome
  have hlt : (∑' j, p j) < ∑' j : ℕ, (j : ℝ≥0∞) * p j := by
    refine ENNReal.tsum_lt_tsum (i := k) p.tsum_coe_ne_top (fun j => ?_) ?_
    · cases j with
      | zero => simp [hp₀]
      | succ j =>
        have hj : (1 : ℝ≥0∞) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
        simpa only [one_mul] using mul_le_mul_left hj (p (j + 1))
    · have hk' : (1 : ℝ≥0∞) < (k : ℝ≥0∞) := by exact_mod_cast (show 1 < k by omega)
      simpa only [one_mul] using ENNReal.mul_lt_mul_left hp.ne' (p.apply_ne_top k) hk'
  rw [p.tsum_coe] at hlt
  exact (not_lt_of_ge hm) hlt

private lemma positive_healthy_death {p γ : PMF ℕ} {lambda : ℝ≥0} {P : State → PMF State}
    (hP : IsVirusKernel p γ lambda P) (hp : 0 < p 0)
    (x y : ℕ) : 0 < P (x + 1, y) (x, y) := by
  have h := hP (x + 1, y)
  have hs : (x + 1, y) ≠ (0, 0) := by simp
  rw [ite_eq_right hs] at h
  rw [h (x, y), ← totalRate]
  refine ENNReal.div_pos (ne_of_gt ?_) (totalRate_ne_top lambda _)
  have hle : ((x + 1 : ℕ) : ℝ≥0∞) * p 0 ≤ eventRate p γ lambda (x + 1, y) (x, y) := by
    unfold eventRate
    refine le_trans ?_ (le_trans (self_le_add_right _ _) (self_le_add_right _ _))
    refine le_trans ?_ (le_tsum _ 0)
    simp
  exact (ENNReal.mul_pos (by positivity) hp.ne').trans_le hle

private lemma hitProbability_at_zero (P : State → PMF State) {s : State} (hs : s.1 = 0) :
    hitProbability P Set.univ s = 1 := by
  have he : hitEvent s Set.univ = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨0, Set.mem_univ _, hs⟩
  simp [hitProbability, he]

private lemma hitProbability_eq_one_of_mean_le_one {p γ : PMF ℕ} {lambda : ℝ≥0}
    {P : State → PMF State} (hP : IsVirusKernel p γ lambda P) (hp_one : p 1 ≠ 1)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * p k) ≤ 1) (s : State) :
    hitProbability P Set.univ s = 1 := by
  let H := hitProbability P Set.univ
  have hdrift (z : State) :
      (∑' w, P z w * (population w : ℝ≥0∞)) ≤ (population z : ℝ≥0∞) := by
    have hq := (ENNReal.ofReal_pos.mpr (holdRate_pos lambda z)).ne'
    apply (ENNReal.mul_le_mul_iff_right hq ENNReal.ofReal_ne_top).mp
    rw [← lintegral_population]
    simpa only [add_zero] using drift_population hP 0 le_rfl (by simpa using hm) z
  have hperturb (ε : ℝ≥0∞) (hε : 0 < ε) (hεtop : ε ≠ ⊤) :
      1 ≤ H s + ε * (population s : ℝ≥0∞) := by
    let f (z : State) := H z + ε * (population z : ℝ≥0∞)
    have hstep (z : State) (hz : z.1 ≠ 0) :
        (∑' w, P z w * f w) ≤ f z := by
      have hg : (∑' w, P z w * (ε * (population w : ℝ≥0∞))) =
          ε * ∑' w, P z w * (population w : ℝ≥0∞) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun _ => by ring
      simp only [f, mul_add, tsum_add, hg]
      rw [← hitProbability_step P hz (I := Set.univ) (J := Set.univ) (fun _ => Iff.rfl)]
      exact add_le_add le_rfl (mul_le_mul_right (hdrift z) _)
    by_contra! hs
    change f s < 1 at hs
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hε.ne')
    let C := (Finset.range (n + 1)).product (Finset.range (n + 1))
    have hsmall (z : State) (hz : f z < 1) : z ∈ C := by
      have hv : population z ≤ n := by
        by_contra! h
        have hval : ε⁻¹ ≤ (population z : ℝ≥0∞) :=
          hn.le.trans (by exact_mod_cast h.le)
        have hbound : 1 ≤ f z := by
          calc 1 = ε * ε⁻¹ := (ENNReal.mul_inv_cancel hε.ne' hεtop).symm
            _ ≤ ε * (population z : ℝ≥0∞) := mul_le_mul_right hval _
            _ ≤ f z := le_add_self
        exact (not_le_of_gt hz) hbound
      simp only [population] at hv
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    obtain ⟨z, _, hmin⟩ := Finset.exists_min_image C f ⟨s, hsmall s hs⟩
    have hz : f z < 1 := (hmin s (hsmall s hs)).trans_lt hs
    have hmin' (w : State) : f z ≤ f w := by
      by_cases hw : f w < 1
      · exact hmin w (hsmall w hw)
      · exact hz.le.trans (not_lt.mp hw)
    have hprop {u v : State} (hu : u.1 ≠ 0) (hu' : f u = f z) (hv : 0 < P u v) :
        f v = f z := by
      by_contra hne
      have hbase : (∑' w, P u w * f z) = f z := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      have hlower : (∑' w, P u w * f z) < ∑' w, P u w * f w := by
        refine ENNReal.tsum_lt_tsum (i := v)
          (by rw [hbase]; exact (hz.trans ENNReal.one_lt_top).ne)
          (fun w => mul_le_mul_right (hmin' w) _) ?_
        simpa only [mul_comm] using
          ENNReal.mul_lt_mul_left hv.ne' ((P u).apply_ne_top v) ((hmin' v).lt_of_ne (Ne.symm hne))
      rw [hbase] at hlower
      exact (not_lt_of_ge ((hstep u hu).trans_eq hu')) hlower
    have hno (x y : ℕ) : f (x, y) ≠ f z := by
      induction x with
      | zero =>
        have h := hitProbability_at_zero P (s := (0, y)) rfl
        have hf : 1 ≤ f (0, y) := by
          change 1 ≤ hitProbability P Set.univ (0, y) + _
          rw [h]
          exact self_le_add_right _ _
        exact fun he => (not_le_of_gt hz) (he ▸ hf)
      | succ x ih =>
        exact fun he => ih (hprop (u := (x + 1, y)) (by simp) he
          (positive_healthy_death hP (p_zero_pos_of_mean_le_one p hp_one hm) x y))
    exact hno z.1 z.2 rfl
  have ht := ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero
    (b := (population s : ℝ≥0∞)) (Or.inr (ENNReal.natCast_ne_top _))
  have hlim : Tendsto (fun n : ℕ => H s + (n : ℝ≥0∞)⁻¹ * (population s : ℝ≥0∞))
      atTop (𝓝 (H s)) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add ht
  refine le_antisymm (hitProbability_le_one P _ s) (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  exact hperturb (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.mpr hn')

private lemma sufficiency_nonpos {p γ : PMF ℕ} {lambda : ℝ≥0} {P : State → PMF State}
    (hP : IsVirusKernel p γ lambda P) (hp_mean : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤)
    (hγ_mean : (∑' k : ℕ, (k : ℝ≥0∞) * γ k) < ⊤)
    (hp_one : p 1 ≠ 1) (hα : malthusianAlpha p ≤ 0) (s : State) :
    healthyExtinctionProbability lambda P s = 1 := by
  have h := ENNReal.ofReal_le_ofReal (sub_nonpos.mp hα)
  rw [ENNReal.ofReal_toReal hp_mean.ne, ENNReal.ofReal_one] at h
  rw [extinction_eq_hitProbability hP hp_mean hγ_mean,
    hitProbability_eq_one_of_mean_le_one hP hp_one h, ENNReal.toReal_one]

private noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc 0 1)

private noncomputable def unitCoordinate (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 t)

private lemma measurable_unitCoordinate : Measurable unitCoordinate :=
  ENNReal.measurable_ofReal.comp (measurable_const.min measurable_id)

private lemma unitCoordinate_le_one (t : ℝ) : unitCoordinate t ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (min_le_left _ _)

private lemma lintegral_unitCoordinate_pow (n : ℕ) :
    ∫⁻ t, unitCoordinate t ^ n ∂unitIntervalMeasure = ((n : ℝ≥0∞) + 1)⁻¹ := by
  have hI : Integrable (fun t : ℝ => t ^ n) unitIntervalMeasure :=
    (continuous_pow n).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmem : ∀ᵐ t ∂unitIntervalMeasure, t ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have hnonneg : 0 ≤ᵐ[unitIntervalMeasure] fun t : ℝ => t ^ n :=
    hmem.mono fun t ht => pow_nonneg ht.1.le n
  calc
    _ = ∫⁻ t, ENNReal.ofReal (t ^ n) ∂unitIntervalMeasure := by
      apply lintegral_congr_ae
      filter_upwards [hmem] with t ht
      rw [unitCoordinate, min_eq_right ht.2, ENNReal.ofReal_pow ht.1.le]
    _ = ENNReal.ofReal (∫ t, t ^ n ∂unitIntervalMeasure) :=
      (ofReal_integral_eq_lintegral_ofReal hI hnonneg).symm
    _ = _ := by
      unfold unitIntervalMeasure
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      simp only [one_pow, pow_succ, mul_zero, sub_zero, one_mul, one_div]
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add
        (Nat.cast_nonneg _) zero_le_one]
      simp

-- Each birth of size `k` contributes the geometric sum of length `k - 1`.
private noncomputable def growthKernel (p : PMF ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑' k, p k * ∑ i ∈ Finset.range (k - 1), unitCoordinate t ^ i

private lemma measurable_growthKernel (p : PMF ℕ) : Measurable (growthKernel p) :=
  Measurable.tsum fun _ => measurable_const.mul
    (Finset.measurable_sum _ fun i _ => measurable_unitCoordinate.pow_const i)

private lemma growthKernel_le_mean (p : PMF ℕ) (t : ℝ) :
    growthKernel p t ≤ ∑' k : ℕ, (k : ℝ≥0∞) * p k := by
  unfold growthKernel
  refine tsum_le_tsum fun k => ?_
  rw [mul_comm (k : ℝ≥0∞)]
  apply mul_le_mul_right
  calc
    _ ≤ ∑ _ ∈ Finset.range (k - 1), (1 : ℝ≥0∞) :=
      Finset.sum_le_sum fun _ _ => pow_le_one₀ zero_le (unitCoordinate_le_one t)
    _ ≤ _ := by simp

private lemma mass_pos_above_one (p : PMF ℕ) (hα : 0 < malthusianAlpha p) :
    ∃ k : ℕ, 2 ≤ k ∧ 0 < p k := by
  by_contra! h
  have hm : (∑' k : ℕ, (k : ℝ≥0∞) * p k) ≤ 1 := by
    calc
      _ ≤ ∑' k, p k := by
        refine tsum_le_tsum fun k => ?_
        rcases k with _ | _ | k
        · simp
        · simp
        · rw [bot_unique (h _ (by omega))]
          simp
      _ = _ := p.tsum_coe
  have hh := ENNReal.toReal_mono ENNReal.one_ne_top hm
  rw [ENNReal.toReal_one] at hh
  exact (not_lt_of_ge hh) (sub_pos.mp hα)

private lemma le_growthKernel_of_mass {p : PMF ℕ} {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    p k ≤ growthKernel p t := by
  refine le_trans ?_ (le_tsum _ k)
  have h : 1 ≤ ∑ i ∈ Finset.range (k - 1), unitCoordinate t ^ i := by
    simpa only [pow_zero] using
      (Finset.single_le_sum (f := fun i => unitCoordinate t ^ i) (fun _ _ => zero_le)
        (Finset.mem_range.mpr (show 0 < k - 1 by omega)) :
        unitCoordinate t ^ 0 ≤ ∑ i ∈ Finset.range (k - 1), unitCoordinate t ^ i)
  simpa only [mul_one] using mul_le_mul_right h (p k)

private noncomputable def growthIncrement (p : PMF ℕ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ t, unitCoordinate t ^ n / growthKernel p t ∂unitIntervalMeasure

private lemma growthIncrement_ne_top {p : PMF ℕ} {k : ℕ} (hk : 2 ≤ k) (hp : 0 < p k)
    (n : ℕ) : growthIncrement p n ≠ ⊤ := by
  have hle : growthIncrement p n ≤ (p k)⁻¹ := by
    calc
      _ ≤ ∫⁻ _ : ℝ, (p k)⁻¹ ∂unitIntervalMeasure := by
        refine lintegral_mono fun t => ?_
        rw [div_eq_mul_inv, ← one_mul ((p k)⁻¹)]
        exact mul_le_mul' (pow_le_one₀ zero_le (unitCoordinate_le_one t))
          (ENNReal.inv_le_inv.mpr (le_growthKernel_of_mass hk t))
      _ = _ := by simp [unitIntervalMeasure]
  exact ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr hp.ne') hle

private lemma growthIncrement_lower {p : PMF ℕ} (n : ℕ) :
    ((n : ℝ≥0∞) + 1)⁻¹ * (∑' k : ℕ, (k : ℝ≥0∞) * p k)⁻¹ ≤ growthIncrement p n := by
  rw [← lintegral_unitCoordinate_pow,
    ← lintegral_mul_const _ (measurable_unitCoordinate.pow_const n)]
  refine lintegral_mono fun t => ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_right (ENNReal.inv_le_inv.mpr (growthKernel_le_mean p t)) _

-- Dividing by the geometric sums makes the total birth contribution at population `n + 1`
-- exactly one after multiplication by the population.
private lemma tsum_growthIncrement {p : PMF ℕ} {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hp₀ : 0 < p k₀)
    (hp_mean : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤) (n : ℕ) :
    (∑' k, p k * ∑ i ∈ Finset.range (k - 1), growthIncrement p (n + i)) =
      ((n : ℝ≥0∞) + 1)⁻¹ := by
  have hm (j : ℕ) :
      Measurable fun t => unitCoordinate t ^ j / growthKernel p t :=
    (measurable_unitCoordinate.pow_const j).div (measurable_growthKernel p)
  simp only [growthIncrement]
  simp_rw [← lintegral_finsetSum _ (fun i _ => hm (n + i)),
    ← lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm (n + i))]
  rw [← lintegral_tsum (f := fun k t => p k *
    ∑ i ∈ Finset.range (k - 1), unitCoordinate t ^ (n + i) / growthKernel p t)
    (fun k => (measurable_const.mul (Finset.measurable_sum _ fun i _ => hm (n + i))).aemeasurable)]
  rw [← lintegral_unitCoordinate_pow]
  refine lintegral_congr fun t => ?_
  calc
    _ = ∑' k, (p k * ∑ i ∈ Finset.range (k - 1), unitCoordinate t ^ i) *
        (unitCoordinate t ^ n * (growthKernel p t)⁻¹) := by
      refine tsum_congr fun k => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [pow_add, div_eq_mul_inv]; ring
    _ = unitCoordinate t ^ n := by
      rw [ENNReal.tsum_mul_right, ← growthKernel, mul_left_comm, ENNReal.mul_inv_cancel
        (ne_of_gt (hp₀.trans_le (le_growthKernel_of_mass hk₀ t)))
        (ne_top_of_le_ne_top hp_mean.ne (growthKernel_le_mean p t)), mul_one]

private noncomputable def growthSum (p : PMF ℕ) (n : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (n - 1), growthIncrement p i

private noncomputable def growthDifference (p : PMF ℕ) (n d : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range d, growthIncrement p (n - 1 + i)

private lemma growthSum_add {p : PMF ℕ} {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    growthSum p (n + d) = growthSum p n + growthDifference p n d := by
  rw [growthSum, show n + d - 1 = (n - 1) + d by omega, Finset.sum_range_add]
  rfl

private lemma growthSum_mono (p : PMF ℕ) : Monotone (growthSum p) := by
  intro a b h
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le_sub_right h 1)) fun _ _ _ => zero_le

private lemma growthSum_ne_top {p : PMF ℕ} {k : ℕ} (hk : 2 ≤ k) (hp : 0 < p k)
    (n : ℕ) : growthSum p n ≠ ⊤ := by
  unfold growthSum
  exact ENNReal.sum_ne_top.mpr fun i _ => growthIncrement_ne_top hk hp i

-- Subtracting the infected contribution cancels the common birth drift.
private noncomputable def growthPotential (p : PMF ℕ) (s : State) : ℝ≥0∞ :=
  growthSum p (population s) - growthSum p s.2

private lemma growthPotential_add (p : PMF ℕ)
    (s : State) : growthPotential p s + growthSum p s.2 = growthSum p (population s) := by
  exact tsub_add_cancel_of_le (growthSum_mono p (Nat.le_add_left _ _))

private lemma growthPotential_ne_top {p : PMF ℕ} {k : ℕ} (hk : 2 ≤ k) (hp : 0 < p k)
    (s : State) : growthPotential p s ≠ ⊤ :=
  ne_top_of_le_ne_top (growthSum_ne_top hk hp _) tsub_le_self

private lemma growthPotential_healthy_step {p : PMF ℕ} {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hp₀ : 0 < p k₀)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    growthPotential p (x + k - 1, y) ≤
      growthPotential p (x, y) + growthDifference p (x + y) (k - 1) := by
  apply (ENNReal.add_le_add_iff_right (growthSum_ne_top hk₀ hp₀ y)).mp
  rw [growthPotential_add p (x + k - 1, y), add_right_comm, growthPotential_add p (x, y)]
  change _ ≤ growthSum p (x + y) + growthDifference p (x + y) (k - 1)
  rw [← growthSum_add (by omega)]
  apply growthSum_mono
  simp only [population]
  omega

private lemma growthPotential_infected_step {p : PMF ℕ} {k₀ : ℕ}
    (hk₀ : 2 ≤ k₀) (hp₀ : 0 < p k₀) {x y k : ℕ} (hy : 0 < y) (hk : 1 ≤ k) :
    growthPotential p (x, y + k - 1) + growthDifference p y (k - 1) =
      growthPotential p (x, y) + growthDifference p (x + y) (k - 1) := by
  have h₁ : y + (k - 1) = y + k - 1 := by omega
  have h₂ : population (x, y + k - 1) = (x + y) + (k - 1) := by
    simp only [population]
    omega
  apply (ENNReal.add_right_inj (growthSum_ne_top hk₀ hp₀ y)).mp
  calc
    _ = growthPotential p (x, y + k - 1) + (growthSum p y + growthDifference p y (k - 1)) :=
      by ac_rfl
    _ = growthSum p (population (x, y + k - 1)) := by
      rw [← growthSum_add hy, h₁, growthPotential_add p (x, y + k - 1)]
    _ = growthSum p (population (x, y)) + growthDifference p (x + y) (k - 1) := by
      rw [h₂, growthSum_add (by omega)]
      rfl
    _ = _ := by rw [← growthPotential_add p (x, y)]; ac_rfl

private lemma growthPotential_lysis_step {p : PMF ℕ} {k₀ : ℕ}
    (hk₀ : 2 ≤ k₀) (hp₀ : 0 < p k₀) {x y k : ℕ} (hx : 0 < x) (hy : 0 < y) (hk : 1 ≤ k) :
    growthPotential p (x - min x k, y - 1 + min x k) + growthIncrement p (x + y - 2) ≤
      growthPotential p (x, y) := by
  let z := (x - min x k, y - 1 + min x k)
  have hzy : y ≤ z.2 := by
    change y ≤ y - 1 + min x k
    omega
  have hpop : population z = x + y - 1 := by
    have := min_le_left x k
    unfold z population
    omega
  change growthPotential p z + _ ≤ _
  apply (ENNReal.add_le_add_iff_right (growthSum_ne_top hk₀ hp₀ y)).mp
  rw [growthPotential_add p (x, y), add_right_comm]
  calc
    _ ≤ (growthPotential p z + growthSum p z.2) + growthIncrement p (x + y - 2) :=
      add_le_add (add_le_add le_rfl (growthSum_mono p hzy)) le_rfl
    _ = growthSum p (population (x, y)) := by
      rw [growthPotential_add p z, hpop]
      have h := growthSum_add (p := p) (n := x + y - 1) (by omega) 1
      simp only [growthDifference, Finset.sum_range_one, add_zero] at h
      rw [show x + y - 1 + 1 = x + y by omega, show x + y - 1 - 1 = x + y - 2 by omega] at h
      exact h.symm

private lemma tsum_growthDifference {p : PMF ℕ} {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hp₀ : 0 < p k₀)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤) {n : ℕ} (hn : 0 < n) :
    (n : ℝ≥0∞) * ∑' k, p k * growthDifference p n (k - 1) = 1 := by
  simp only [growthDifference]
  rw [tsum_growthIncrement hk₀ hp₀ hm]
  have he : ((n - 1 : ℕ) : ℝ≥0∞) + 1 = (n : ℝ≥0∞) := by
    exact_mod_cast Nat.sub_add_cancel hn
  rw [he]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Nat.ne_of_gt hn) (ENNReal.natCast_ne_top _)

private lemma lysis_drift {p γ : PMF ℕ} {lambda : ℝ≥0} {P : State → PMF State}
    (hP : IsVirusKernel p γ lambda P) (hγ : γ 0 = 0)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤) {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hp₀ : 0 < p k₀)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    totalRate lambda (x, y) * (∑' z, P (x, y) z * growthPotential p z) +
        (y : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * growthIncrement p (x + y - 2) ≤
      totalRate lambda (x, y) * growthPotential p (x, y) := by
  let v := growthPotential p
  let H (k : ℕ) := (x : ℝ≥0∞) * p k
  let I (k : ℕ) := if 1 ≤ k then (y : ℝ≥0∞) * p k else 0
  let L (k : ℕ) := (y : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * γ k
  let d₁ (k : ℕ) := (x + k - 1, y)
  let d₂ (k : ℕ) := (x, y + k - 1)
  let d₃ (k : ℕ) := (x - min x k, y - 1 + min x k)
  let D := growthDifference p (x + y)
  let E := growthDifference p y
  let a := growthIncrement p (x + y - 2)
  let b := ∑' k, p k * E (k - 1)
  let c := ∑' k, p k * D (k - 1)
  let W := v (x, y)
  have hs : (x, y) ≠ (0, 0) := fun h => (Nat.ne_of_gt hx) (congrArg Prod.fst h)
  have hrate : totalRate lambda (x, y) = (∑' k, H k) + (∑' k, I k) + ∑' k, L k := by
    have h := tsum_eventRate p γ lambda (x, y) fun _ => 1
    simp only [mul_one] at h
    exact (tsum_eventRate_one hP hs).symm.trans h
  have hl : (∑' k, L k) = (y : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) := by
    simp only [L, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hH k : H k * v (d₁ k) ≤ H k * W + (x : ℝ≥0∞) * (p k * D (k - 1)) := by
    simpa only [mul_add, H, mul_assoc] using
      mul_le_mul_right (growthPotential_healthy_step hk₀ hp₀ hx hy k) (H k)
  have hI k : I k * v (d₂ k) + (y : ℝ≥0∞) * (p k * E (k - 1)) =
      I k * W + (y : ℝ≥0∞) * (p k * D (k - 1)) := by
    by_cases hk : 1 ≤ k
    · simpa [I, hk, d₂, v, E, D, W, mul_add, mul_assoc] using congrArg
        ((y : ℝ≥0∞) * p k * ·) (growthPotential_infected_step (x := x) hk₀ hp₀ hy hk)
    · have hk₀' : k = 0 := by omega
      subst k
      simp [I, E, D, growthDifference]
  have hL k : L k * v (d₃ k) + L k * a ≤ L k * W := by
    by_cases hk : 1 ≤ k
    · simpa only [mul_add] using
        mul_le_mul_right (growthPotential_lysis_step hk₀ hp₀ hx hy hk) (L k)
    · have hk₀' : k = 0 := by omega
      subst k
      simp [L, hγ]
  have hHsum : (∑' k, H k * v (d₁ k)) ≤ (∑' k, H k) * W + (x : ℝ≥0∞) * c := by
    simpa only [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left] using tsum_le_tsum hH
  have hIsum : (∑' k, I k * v (d₂ k)) + (y : ℝ≥0∞) * b =
      (∑' k, I k) * W + (y : ℝ≥0∞) * c := by
    have he :
        (∑' k, (I k * v (d₂ k) + (y : ℝ≥0∞) * (p k * E (k - 1)))) =
          ∑' k, (I k * W + (y : ℝ≥0∞) * (p k * D (k - 1))) := tsum_congr hI
    simpa only [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left] using he
  have hLsum : (∑' k, L k * v (d₃ k)) + (∑' k, L k) * a ≤ (∑' k, L k) * W := by
    simpa only [tsum_add, ENNReal.tsum_mul_right] using tsum_le_tsum hL
  have hb : (y : ℝ≥0∞) * b = 1 := tsum_growthDifference hk₀ hp₀ hm hy
  have hc : ((x : ℝ≥0∞) + y) * c = 1 := by
    rw [← Nat.cast_add]
    exact tsum_growthDifference hk₀ hp₀ hm (by omega)
  rw [totalRate_mul_tsum hP hs, tsum_eventRate]
  change (∑' k, H k * v (d₁ k)) + (∑' k, I k * v (d₂ k)) + (∑' k, L k * v (d₃ k)) +
    ((y : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞))) * a ≤ totalRate lambda (x, y) * W
  apply (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp
  rw [← hb, ← hl]
  calc
    _ = (∑' k, H k * v (d₁ k)) + ((∑' k, I k * v (d₂ k)) + (y : ℝ≥0∞) * b) +
        ((∑' k, L k * v (d₃ k)) + (∑' k, L k) * a) := by ac_rfl
    _ ≤ ((∑' k, H k) * W + (x : ℝ≥0∞) * c) + ((∑' k, I k) * W + (y : ℝ≥0∞) * c) +
        (∑' k, L k) * W := add_le_add (add_le_add hHsum hIsum.le) hLsum
    _ = _ := by rw [hb, ← hc, hrate]; ring

open scoped Classical in
private noncomputable def stoppedCost (q : State → ℝ) (δ : ℝ≥0∞) (V : State → ℝ≥0∞)
    (A : Set State) : ℕ → State → Steps → ℝ≥0∞
  | 0, s, _ => V s
  | n + 1, s, ω =>
    if s ∈ A then V s
    else δ * ENNReal.ofReal ((ω 0).2 / q s) + stoppedCost q δ V A n ((ω 0).1 s) (ctmcShift 1 ω)

private lemma measurable_stoppedCost (q : State → ℝ) (δ : ℝ≥0∞) (V : State → ℝ≥0∞)
    (A : Set State) (n : ℕ) (s : State) : Measurable (stoppedCost q δ V A n s) := by
  induction n generalizing s with
  | zero => exact measurable_const
  | succ n ih =>
    classical
    simp only [stoppedCost]
    split
    · exact measurable_const
    · have hf : Measurable
          (fun pair : State × Steps => stoppedCost q δ V A n pair.1 pair.2) :=
        measurable_from_prod_countable_right ih
      have hc : Measurable (fun ω : Steps => (ω 0).2) := (measurable_pi_apply 0).snd
      have ht := (hc.div_const (q s)).ennreal_ofReal.const_mul δ
      have hj : Measurable fun ω : Steps => ((ω 0).1 s, ctmcShift 1 ω) :=
        ((measurable_pi_apply s).comp (measurable_pi_apply 0).fst).prodMk
          (measurable_ctmcShift_pi 1)
      exact ht.add (hf.comp hj)

private lemma lintegral_first_hold (P : State → PMF State) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω : Steps, ENNReal.ofReal ((ω 0).2 / q) ∂JumpHold.inputMeasure P =
      (ENNReal.ofReal q)⁻¹ := by
  have hf : Measurable (fun t : ℝ => ENNReal.ofReal (t / q)) :=
    (measurable_id.div_const q).ennreal_ofReal
  rw [← lintegral_map hf (measurable_pi_apply 0).snd, JumpHold.inputMeasure_map_clock]
  have hi : Integrable (fun t : ℝ => t / q) (expMeasure 1) :=
    (integrable_id_expMeasure (r := 1) one_pos).div_const q
  have hnonneg : 0 ≤ᵐ[expMeasure 1] fun t : ℝ => t / q :=
    (ae_nonneg_gammaMeasure 1 1).mono fun _ ht => div_nonneg ht hq.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg, integral_div,
    integral_id_expMeasure one_pos, inv_one, one_div, ENNReal.ofReal_inv_of_pos hq]

private lemma lintegral_stoppedCost_le (P : State → PMF State)
    {q : State → ℝ} (hq : ∀ z, 0 < q z) {δ : ℝ≥0∞} {V : State → ℝ≥0∞} {A : Set State}
    (hdrift : ∀ z ∉ A, ENNReal.ofReal (q z) * (∑' w, P z w * V w) + δ ≤
      ENNReal.ofReal (q z) * V z) (n : ℕ) (s : State) :
    ∫⁻ ω, stoppedCost q δ V A n s ω ∂JumpHold.inputMeasure P ≤ V s := by
  induction n generalizing s with
  | zero => simp [stoppedCost]
  | succ n ih =>
    classical
    by_cases hs : s ∈ A
    · simp [stoppedCost, hs]
    · simp only [stoppedCost, hs, ite_false]
      have ht : Measurable fun ω : Steps => ENNReal.ofReal ((ω 0).2 / q s) :=
        ((measurable_pi_apply 0).snd.div_const (q s)).ennreal_ofReal
      rw [lintegral_add_left (ht.const_mul δ), lintegral_const_mul _ ht,
        lintegral_first_hold P (hq s), lintegral_comp_first P s (measurable_stoppedCost q δ V A n)]
      refine (add_le_add le_rfl (tsum_le_tsum fun w => mul_le_mul_right (ih w) _)).trans ?_
      let r := ENNReal.ofReal (q s)
      have hr : r ≠ 0 := (ENNReal.ofReal_pos.mpr (hq s)).ne'
      apply (ENNReal.mul_le_mul_iff_right hr ENNReal.ofReal_ne_top).mp
      change r * (δ * r⁻¹ + ∑' w, P s w * V w) ≤ r * V s
      rw [mul_add, mul_left_comm r, ENNReal.mul_inv_cancel hr ENNReal.ofReal_ne_top, mul_one,
        add_comm δ]
      exact hdrift s hs

private lemma stoppedCost_eq_at {q : State → ℝ} (hq : ∀ z, 0 < q z)
    {δ : ℝ≥0∞} {V : State → ℝ≥0∞} {A : Set State}
    (k : ℕ) (n : ℕ) (s : State) (ω : Steps) (hE : ∀ j, 0 ≤ (ω j).2) (hkn : k ≤ n)
    (hbefore : ∀ j < k, ctmcJumpChain s ω j ∉ A)
    (hend : k = n ∨ ctmcJumpChain s ω k ∈ A) :
    stoppedCost q δ V A n s ω = V (ctmcJumpChain s ω k) +
      δ * ENNReal.ofReal (JumpHold.jumpTime q s ω k) := by
  classical
  induction k generalizing n s ω with
  | zero =>
    rcases hend with rfl | hs
    · simp [stoppedCost, ctmcJumpChain, JumpHold.jumpTime]
    · cases n <;> simp [stoppedCost, ctmcJumpChain, JumpHold.jumpTime, show s ∈ A from hs]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hs : s ∉ A := hbefore 0 (by omega)
      have hE' : ∀ j, 0 ≤ (ctmcShift 1 ω j).2 := fun j => hE (1 + j)
      have hend' : k = n ∨ ctmcJumpChain ((ω 0).1 s) (ctmcShift 1 ω) k ∈ A := by
        rw [← JumpHold.ctmcJumpChain_succ_eq]
        exact hend.imp Nat.succ.inj id
      have hbefore' (j : ℕ) (hj : j < k) :
          ctmcJumpChain ((ω 0).1 s) (ctmcShift 1 ω) j ∉ A := by
        rw [← JumpHold.ctmcJumpChain_succ_eq]
        exact hbefore (j + 1) (by omega)
      rw [stoppedCost, ite_eq_right hs, ih n _ _ hE' (by omega) hbefore' hend',
        JumpHold.ctmcJumpChain_succ_eq, JumpHold.jumpTime_succ_eq,
        ENNReal.ofReal_add (div_nonneg (hE 0) (hq s).le) (JumpHold.jumpTime_nonneg hq hE' _ _)]
      ring

private lemma measure_le_of_eventually_le_cost {F : ℕ → Steps → ℝ≥0∞}
    {μ : Measure Steps} {A : Set Steps} {M C : ℝ≥0∞} (hM : M ≠ 0) (hMt : M ≠ ⊤)
    (hF : ∀ n, Measurable (F n)) (hI : ∀ n, ∫⁻ ω, F n ω ∂μ ≤ C)
    (hA : ∀ᵐ ω ∂μ, ω ∈ A → ∃ n, ∀ k ≥ n, M ≤ F k ω) :
    μ A ≤ C / M := by
  let S n := {ω : Steps | ∀ k ≥ n, M ≤ F k ω}
  have hmono : Monotone S := fun _ _ hab _ hf k hk => hf k (hab.trans hk)
  refine (measure_mono_ae (t := ⋃ n, S n) ?_).trans ?_
  · filter_upwards [hA] with ω hω ha
    exact Set.mem_iUnion.mpr (hω ha)
  · rw [hmono.measure_iUnion]
    refine iSup_le fun n => ?_
    calc
      μ (S n) ≤ μ {ω | M ≤ F n ω} := measure_mono fun _ h => h n le_rfl
      _ ≤ (∫⁻ ω, F n ω ∂μ) / M := meas_ge_le_lintegral_div (hF n).aemeasurable hM hMt
      _ ≤ C / M := ENNReal.div_le_div_right (hI n) _

private noncomputable def offspringMean (p : PMF ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, (k : ℝ≥0∞) * p k

-- Each doubling contributes a fixed positive amount to the potential.
private lemma growthSum_double_le {p : PMF ℕ} {n : ℕ} (hn : 0 < n) :
    growthSum p n + (2 : ℝ≥0∞)⁻¹ * (offspringMean p)⁻¹ ≤ growthSum p (2 * n) := by
  have he : 2 * n = n + n := by omega
  rw [he, growthSum_add hn]
  apply add_le_add le_rfl
  have hbound (i : ℕ) (hi : i ∈ Finset.range n) :
      ((2 : ℝ≥0∞) * n)⁻¹ * (offspringMean p)⁻¹ ≤ growthIncrement p (n - 1 + i) := by
    refine le_trans ?_ (growthIncrement_lower (n - 1 + i))
    apply mul_le_mul_left
    apply ENNReal.inv_le_inv.mpr
    rw [← Nat.cast_two, ← Nat.cast_mul]
    have hu : ((n - 1 + i : ℕ) : ℝ≥0∞) + 1 = ((n - 1 + i + 1 : ℕ) : ℝ≥0∞) := by simp
    rw [hu]
    exact_mod_cast (show n - 1 + i + 1 ≤ 2 * n by
      have := Finset.mem_range.mp hi
      omega)
  have hN : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  calc
    _ = (n : ℝ≥0∞) * (((2 : ℝ≥0∞) * n)⁻¹ * (offspringMean p)⁻¹) := by
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr hN), ← mul_assoc,
        mul_left_comm (n : ℝ≥0∞) ((2 : ℝ≥0∞)⁻¹), ENNReal.mul_inv_cancel hN
          (ENNReal.natCast_ne_top n), mul_one]
    _ = ∑ _ ∈ Finset.range n, (((2 : ℝ≥0∞) * n)⁻¹ * (offspringMean p)⁻¹) := by simp
    _ ≤ _ := Finset.sum_le_sum hbound

private lemma growthPotential_ge_of_ratio {p : PMF ℕ} {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hp₀ : 0 < p k₀)
    {s : State} (hy : 0 < s.2) (n : ℕ) (hs : 2 ^ n * s.2 ≤ population s) :
    (n : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ * (offspringMean p)⁻¹) ≤ growthPotential p s := by
  let c := (2 : ℝ≥0∞)⁻¹ * (offspringMean p)⁻¹
  have h (m : ℕ) : growthSum p s.2 + (m : ℝ≥0∞) * c ≤ growthSum p (2 ^ m * s.2) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : 0 < 2 ^ m * s.2 := Nat.mul_pos (by positivity) hy
      have he : (2 : ℕ) ^ (m + 1) * s.2 = 2 * (2 ^ m * s.2) := by ring
      rw [he, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (add_le_add ih le_rfl).trans (growthSum_double_le hm)
  apply (ENNReal.add_le_add_iff_right (growthSum_ne_top hk₀ hp₀ s.2)).mp
  rw [growthPotential_add p s, add_comm ((n : ℝ≥0∞) * c)]
  exact (h n).trans (growthSum_mono p hs)

private lemma support_infected_pos {p γ : PMF ℕ} {lambda : ℝ≥0} {P : State → PMF State}
    (hP : IsVirusKernel p γ lambda P) (hγ : γ 0 = 0) {s z : State} (hx : 0 < s.1)
    (hy : 0 < s.2) (hz : z ∈ (P s).support) : 0 < z.2 := by
  by_contra! hn
  have hz₀ : z.2 = 0 := Nat.eq_zero_of_le_zero hn
  have hs : s ≠ (0, 0) := fun h => (Nat.ne_of_gt hy) (congrArg Prod.snd h)
  have h := hP s
  rw [ite_eq_right hs] at h
  have h₁ (k : ℕ) : z ≠ (s.1 + k - 1, s.2) := fun he =>
    (Nat.ne_of_gt hy) ((congrArg Prod.snd he).symm.trans hz₀)
  have h₂ (k : ℕ) : ¬(1 ≤ k ∧ z = (s.1, s.2 + k - 1)) := by
    rintro ⟨hk, he⟩
    have hze := (congrArg Prod.snd he).symm.trans hz₀
    change s.2 + k - 1 = 0 at hze
    omega
  have h₃ (k : ℕ) : (if z = (s.1 - min s.1 k, s.2 - 1 + min s.1 k)
      then (s.2 : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * γ k else 0) = 0 := by
    split
    · rename_i he
      have hze := (congrArg Prod.snd he).symm.trans hz₀
      change s.2 - 1 + min s.1 k = 0 at hze
      have hk : k = 0 := by omega
      simp [hk, hγ]
    · rfl
  exact (PMF.mem_support_iff _ _).mp hz (by simp [h z, eventRate, h₁, h₂, h₃])

private lemma sufficiency_lysis {p γ : PMF ℕ} {lambda : ℝ≥0} {P : State → PMF State}
    (hP : IsVirusKernel p γ lambda P) (hp_mean : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤)
    (hγ_mean : (∑' k : ℕ, (k : ℝ≥0∞) * γ k) < ⊤)
    (hα : 0 < malthusianAlpha p) (hlytic : 0 < p 0 ∨ 0 < lambda) (hγ : γ 0 = 0)
    (s : State) (hy : 0 < s.2) : healthyExtinctionProbability lambda P s = 1 := by
  obtain ⟨k₀, hk₀, hp₀⟩ := mass_pos_above_one p hα
  let μ := JumpHold.inputMeasure P
  let V := growthPotential p
  let B := (hitEvent s Set.univ)ᶜ
  let b := offspringMean p
  let c := (2 : ℝ≥0∞)⁻¹ * b⁻¹
  let d := p 0 + (lambda : ℝ≥0∞)
  have hb : b ≠ 0 :=
    (hp₀.trans_le ((le_growthKernel_of_mass hk₀ (0 : ℝ)).trans (growthKernel_le_mean p 0))).ne'
  have hbt : b ≠ ⊤ := hp_mean.ne
  have hc : c ≠ 0 := (ENNReal.mul_pos (by norm_num) (ENNReal.inv_pos.mpr hbt).ne').ne'
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr hb)
  have hd : d ≠ 0 := by
    apply ne_of_gt
    rcases hlytic with hp | hl
    · exact hp.trans_le le_self_add
    · exact (show 0 < (lambda : ℝ≥0∞) by exact_mod_cast hl).trans_le le_add_self
  -- Below the ratio cutoff the lysis drift bounds the expected time to exit.
  have hbound (n : ℕ) (hn : 1 ≤ n) : μ B ≤ V s / ((n : ℝ≥0∞) * c) := by
    let M := (n : ℝ≥0∞) * c
    let r := (2 : ℝ≥0∞) ^ n
    let δ := d * r⁻¹ * b⁻¹
    let A : Set State := {z | z.1 = 0 ∨ z.2 = 0 ∨ 2 ^ n * z.2 ≤ population z}
    have hr : r ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrt : r ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have hδ : δ ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero hd (ENNReal.inv_pos.mpr hrt).ne')
        (ENNReal.inv_pos.mpr hbt).ne'
    have hM : M ≠ 0 := mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hn)) hc
    have hMt : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hct
    have hdrift (z : State) (hz : z ∉ A) :
        ENNReal.ofReal (holdRate lambda z) * (∑' w, P z w * V w) + δ ≤
        ENNReal.ofReal (holdRate lambda z) * V z := by
      obtain ⟨x, y⟩ := z
      have hx : 0 < x := Nat.pos_of_ne_zero fun h => hz (Or.inl h)
      have hy' : 0 < y := Nat.pos_of_ne_zero fun h => hz (Or.inr (Or.inl h))
      have hxy : x + y < 2 ^ n * y := lt_of_not_ge fun h => hz (Or.inr (Or.inr h))
      have hs : (x, y) ≠ (0, 0) := fun h => hx.ne' (congrArg Prod.fst h)
      have hy₀ : (y : ℝ≥0∞) ≠ 0 := by exact_mod_cast hy'.ne'
      let v : ℝ≥0∞ := ((x + y - 2 : ℕ) : ℝ≥0∞) + 1
      have hv : v ≤ r * (y : ℝ≥0∞) := by
        have h : x + y - 2 + 1 ≤ 2 ^ n * y := by omega
        dsimp only [v, r]
        exact_mod_cast h
      have hsmall : r⁻¹ ≤ (y : ℝ≥0∞) * v⁻¹ := by
        calc
          _ = (y : ℝ≥0∞) * (r * y)⁻¹ := by
            rw [ENNReal.mul_inv (Or.inl hr) (Or.inr hy₀)]
            calc
              _ = r⁻¹ * ((y : ℝ≥0∞) * (y : ℝ≥0∞)⁻¹) := by
                rw [ENNReal.mul_inv_cancel hy₀ (ENNReal.natCast_ne_top _), mul_one]
              _ = _ := by ac_rfl
          _ ≤ _ := mul_le_mul_right (ENNReal.inv_le_inv.mpr hv) _
      have hstep : δ ≤ (y : ℝ≥0∞) * d * growthIncrement p (x + y - 2) := by
        calc
          _ ≤ d * ((y : ℝ≥0∞) * v⁻¹) * b⁻¹ :=
            mul_le_mul_left (mul_le_mul_right hsmall _) _
          _ = (y : ℝ≥0∞) * d * (v⁻¹ * b⁻¹) := by ac_rfl
          _ ≤ _ := mul_le_mul_right (growthIncrement_lower (x + y - 2)) _
      rw [ofReal_holdRate hs]
      exact (add_le_add le_rfl hstep).trans (lysis_drift hP hγ hp_mean hk₀ hp₀ hx hy')
    have ht : M / δ ≠ ⊤ := ENNReal.div_ne_top hMt hδ
    apply measure_le_of_eventually_le_cost hM hMt
      (measurable_stoppedCost (holdRate lambda) δ V A · s)
      (lintegral_stoppedCost_le P (holdRate_pos lambda) hdrift · s)
    filter_upwards [JumpHold.ae_clock_nonneg P, JumpHold.ae_step_mem_support P,
      nonexplosion hP hp_mean hγ_mean s] with ω hE hω hT hB
    have hX (j : ℕ) : 0 < (ctmcJumpChain s ω j).1 := by
      apply Nat.pos_of_ne_zero
      intro h
      exact hB ⟨j, Set.mem_univ _, h⟩
    have hY (j : ℕ) : 0 < (ctmcJumpChain s ω j).2 := by
      induction j with
      | zero => exact hy
      | succ j ih => exact support_infected_pos hP hγ (hX j) ih (hω j _)
    by_cases he : ∃ j, ctmcJumpChain s ω j ∈ A
    · classical
      let j := Nat.find he
      have hj : 2 ^ n * (ctmcJumpChain s ω j).2 ≤ population (ctmcJumpChain s ω j) := by
        rcases Nat.find_spec he with h | h | h
        · exact (hX j).ne' h |>.elim
        · exact (hY j).ne' h |>.elim
        · exact h
      refine ⟨j, fun k hk => ?_⟩
      rw [stoppedCost_eq_at (holdRate_pos lambda) j k s ω hE hk
        (fun i hi => Nat.find_min he hi) (Or.inr (Nat.find_spec he))]
      exact (growthPotential_ge_of_ratio hk₀ hp₀ (hY j) n hj).trans le_self_add
    · obtain ⟨j, hj⟩ := (eventually_atTop.mp
        (hT.eventually_ge_atTop ((M / δ).toReal)))
      refine ⟨j, fun k hk => ?_⟩
      rw [stoppedCost_eq_at (holdRate_pos lambda) k k s ω hE le_rfl
        (fun i _ hi => he ⟨i, hi⟩) (Or.inl rfl)]
      refine le_trans ?_ le_add_self
      have hle := ENNReal.ofReal_le_ofReal (hj k hk)
      rw [ENNReal.ofReal_toReal ht] at hle
      have hmul := mul_le_mul_left hle δ
      rwa [ENNReal.div_mul_cancel hδ (by
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
          ⟨p.apply_ne_top 0, ENNReal.coe_ne_top⟩) (ENNReal.inv_ne_top.mpr hr))
          (ENNReal.inv_ne_top.mpr hb)), mul_comm] at hmul
  have hzero : μ B = 0 := by
    apply bot_unique
    have hf := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (a := V s * c⁻¹) (Or.inr (ENNReal.mul_ne_top (growthPotential_ne_top hk₀ hp₀ s)
        (ENNReal.inv_ne_top.mpr hc)))
    simp only [mul_zero] at hf
    apply ge_of_tendsto hf
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simpa only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hn') (Or.inr hc),
      mul_left_comm, mul_assoc, mul_comm] using hbound n hn
  rw [extinction_eq_hitProbability hP hp_mean hγ_mean]
  have hsum : μ (hitEvent s Set.univ) + μ B = 1 := by
    dsimp only [B]
    rw [measure_add_measure_compl (measurableSet_hitEvent s Set.univ), measure_univ]
  rw [hzero, add_zero] at hsum
  have hh : hitProbability P Set.univ s = 1 := hsum
  rw [hh, ENNReal.toReal_one]

end Helpers

/-- **Takeover of healthy cells by a lytic–lysogenic virus.** In the healthy/infected cell
process of the lysis–lysogeny branching model, with reproduction law `p`, burst law `γ` and
lytic aggressiveness `lambda`, suppose that `p 0 > 0` or `lambda > 0`, and that the process
starts from `x₀ ≥ 1` healthy and `y₀ ≥ 1` infected cells. Then the healthy population vanishes
in finite time almost surely if and only if the healthy branching is at most critical
(`α ≤ 0`) or every lysis infects at least one healthy cell (`γ 0 = 0`).

The kernel is specified by the transition rates of Section 2.1 (reused from
`VirusLyticAggressivenessWanted.IsVirusKernel`); finite offspring means ensure non-explosion,
and absorption of the healthy population at zero makes integer-time extinction the event
`T_X < ∞`. The finite-mean and `p 1 ≠ 1` hypotheses are the source's standing assumptions
from Section 2.1.

Source: J. E. Björnberg, T. Britton, E. I. Broman and E. Natan,
"A stochastic model for virus growth in a cell population", arXiv:1112.4694 (2011),
Proposition 3.2 and the Malthusian parameters in Section 3,
https://doi.org/10.48550/arXiv.1112.4694. -/
public theorem healthyExtinctionProbability_iff
    (p γ : PMF ℕ)
    (hp_mean : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤)
    (hγ_mean : (∑' k : ℕ, (k : ℝ≥0∞) * γ k) < ⊤)
    (hp_one : p 1 ≠ 1)
    (x₀ y₀ : ℕ) (hx₀ : 1 ≤ x₀) (hy₀ : 1 ≤ y₀)
    (lambda : ℝ≥0)
    (hlytic : 0 < p 0 ∨ 0 < lambda)
    (P : (ℕ × ℕ) → PMF (ℕ × ℕ))
    (hP : VirusLyticAggressivenessWanted.IsVirusKernel p γ lambda P) :
    healthyExtinctionProbability lambda P (x₀, y₀) = 1 ↔
      malthusianAlpha p ≤ 0 ∨ γ 0 = 0
    := by
  constructor
  · exact necessity hP hp_mean hγ_mean hp_one hlytic hx₀
  · rintro (hα | hγ)
    · exact sufficiency_nonpos hP hp_mean hγ_mean hp_one hα (x₀, y₀)
    · by_cases hα : malthusianAlpha p ≤ 0
      · exact sufficiency_nonpos hP hp_mean hγ_mean hp_one hα (x₀, y₀)
      · exact sufficiency_lysis hP hp_mean hγ_mean (lt_of_not_ge hα) hlytic hγ (x₀, y₀) hy₀

end WantedExt.Biology.VirusHealthyTakeoverWanted
