/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold
public import Domains.Biology.CancerGenomics.VirusLyticAggressiveness

import Domains.Biology.Dynamics.StochasticCRNNonExplosion
import MathlibExt.Probability.ProbabilityMassFunction.Marginal
import MathlibExt.Probability.StochasticOrder.StrassenFiniteCoupling

/-!
# Extinction probability and lytic aggressiveness

* `WantedExt.Biology.VirusLyticAggressivenessWanted.extinctionProbability_mono`
-/

@[expose] public section

namespace WantedExt.Biology.VirusLyticAggressivenessWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped ENNReal NNReal

/-- Infected-population extinction probability for the jump-and-hold process with event kernel
`P` and event rate `x + (1 + lambda) y`, started from `s₀`. The rate at `(0, 0)` is padded to `1`
for fictitious self-loops. Extinction is observed at integer times: zero infected cells is
absorbing, so this is equivalent to `Y(t) → 0` for the non-explosive virus model with finite
offspring means. -/
noncomputable def extinctionProbability (lambda : ℝ≥0) (P : (ℕ × ℕ) → PMF (ℕ × ℕ))
    (s₀ : ℕ × ℕ) : ℝ :=
  (JumpHold.inputMeasure P).real {ω | ∃ n : ℕ,
    (JumpHold.path (fun s : ℕ × ℕ =>
      max 1 ((s.1 : ℝ) + (1 + (lambda : ℝ)) * (s.2 : ℝ))) s₀ ω (n : ℝ)).2 = 0}

section Helpers

private abbrev Population := ℕ × ℕ

private def populationSize (s : Population) : ℕ := s.1 + s.2

private def healthyEvent (s : Population) (k : ℕ) : Population :=
  (s.1 + k - 1, s.2)

private def infectedEvent (s : Population) (k : ℕ) : Population :=
  (s.1, s.2 + k - 1)

private def lysisEvent (s : Population) (k : ℕ) : Population :=
  (s.1 - min s.1 k, s.2 - 1 + min s.1 k)

private lemma eventRate_ne_zero {p γ : PMF ℕ} {lambda : ℝ≥0} {s z : Population}
    (h : eventRate p γ lambda s z ≠ 0) :
    (∃ k, z = healthyEvent s k ∧ s.1 ≠ 0) ∨
      (∃ k, z = infectedEvent s k ∧ 1 ≤ k ∧ s.2 ≠ 0) ∨
      (∃ k, z = lysisEvent s k ∧ γ k ≠ 0 ∧ s.2 ≠ 0) := by
  classical
  by_contra! hn
  obtain ⟨hH, hI, hL⟩ := hn
  apply h
  unfold eventRate
  have hh (k : ℕ) :
      (if z = (s.1 + k - 1, s.2) then (s.1 : ℝ≥0∞) * p k else 0) = 0 := by
    split
    next hz => simp [hH k hz]
    next => rfl
  have hi (k : ℕ) :
      (if 1 ≤ k ∧ z = (s.1, s.2 + k - 1) then (s.2 : ℝ≥0∞) * p k else 0) = 0 := by
    split
    next hz => simp [hI k hz.2 hz.1]
    next => rfl
  have hl (k : ℕ) :
      (if z = (s.1 - min s.1 k, s.2 - 1 + min s.1 k)
        then (s.2 : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * γ k else 0) = 0 := by
    split
    next hz =>
      by_cases hg : γ k = 0
      · simp [hg]
      · simp [hL k hz hg]
    next => rfl
  simp [hh, hi, hl]

private lemma virusKernel_support {p γ : PMF ℕ} {lambda : ℝ≥0} {P : Population → PMF Population}
    (hP : IsVirusKernel p γ lambda P) {s z : Population} (hz : z ∈ (P s).support) :
    (s = (0, 0) ∧ z = s) ∨
      (∃ k, z = healthyEvent s k ∧ s.1 ≠ 0) ∨
      (∃ k, z = infectedEvent s k ∧ 1 ≤ k ∧ s.2 ≠ 0) ∨
      (∃ k, z = lysisEvent s k ∧ γ k ≠ 0 ∧ s.2 ≠ 0) := by
  by_cases hs : s = (0, 0)
  · left
    have h := hP s
    rw [ite_eq_left hs] at h
    exact ⟨hs, by simpa [h] using hz⟩
  · right
    have h := hP s
    rw [ite_eq_right hs] at h
    apply eventRate_ne_zero (p := p) (lambda := lambda)
    rw [PMF.mem_support_iff, h z] at hz
    exact fun he => hz (by simp [he])

private lemma infected_zero_of_support {p γ : PMF ℕ} {lambda : ℝ≥0}
    {P : Population → PMF Population} (hP : IsVirusKernel p γ lambda P)
    {s z : Population} (hz : z ∈ (P s).support) (hs : s.2 = 0) : z.2 = 0 := by
  rcases virusKernel_support hP hz with ⟨_, rfl⟩ | ⟨k, rfl, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · exact hs
  · exact hs
  · exact (h hs).elim
  · exact (h hs).elim

private lemma empty_of_first_infected_zero {p γ : PMF ℕ} {lambda : ℝ≥0}
    {P : Population → PMF Population} (hP : IsVirusKernel p γ lambda P) (hγ : γ 0 = 0)
    {s z : Population} (hz : z ∈ (P s).support) (hs : s.2 ≠ 0) (hy : z.2 = 0) :
    z = (0, 0) := by
  rcases virusKernel_support hP hz with ⟨_, rfl⟩ | ⟨k, rfl, _⟩ | ⟨k, rfl, hk, _⟩ |
    ⟨k, rfl, hk, _⟩
  · exact (hs hy).elim
  · exact (hs hy).elim
  · simp only [infectedEvent] at hy
    omega
  · have hk' : k ≠ 0 := fun he => hk (he ▸ hγ)
    simp only [lysisEvent] at hy ⊢
    congr 1
    · omega

private lemma jumpChain_hits_empty_iff {p γ : PMF ℕ} {lambda : ℝ≥0}
    {P : Population → PMF Population} (hP : IsVirusKernel p γ lambda P) (hγ : γ 0 = 0)
    {s : Population} (hs : s.2 ≠ 0) {ω : ℕ → (Population → Population) × ℝ}
    (hω : ∀ n a, (ω n).1 a ∈ (P a).support) :
    (∃ n, (ctmcJumpChain s ω n).2 = 0) ↔ ∃ n, ctmcJumpChain s ω n = (0, 0) := by
  classical
  refine ⟨fun hex => ?_, fun ⟨n, hn⟩ => ⟨n, by simp [hn]⟩⟩
  have hfirst := Nat.find_spec hex
  cases hn : Nat.find hex with
  | zero => exact (hs (by simpa [hn, ctmcJumpChain] using hfirst)).elim
  | succ n =>
    have hprev : (ctmcJumpChain s ω n).2 ≠ 0 :=
      fun h => by have := Nat.find_min' hex h; omega
    refine ⟨n + 1, empty_of_first_infected_zero hP hγ ?_ hprev ?_⟩
    · simpa only [ctmcJumpChain] using hω n (ctmcJumpChain s ω n)
    · simpa only [hn] using hfirst

private lemma path_hits_infected_zero_iff {q : Population → ℝ} (hq : ∀ s, 0 < q s)
    {s : Population} {ω : ℕ → (Population → Population) × ℝ}
    (hE : ∀ n, 0 ≤ (ω n).2)
    (hT : Filter.Tendsto (JumpHold.jumpTime q s ω) Filter.atTop Filter.atTop)
    (habsorb : ∀ n, (ctmcJumpChain s ω n).2 = 0 → (ctmcJumpChain s ω (n + 1)).2 = 0) :
    (∃ n : ℕ, (JumpHold.path q s ω n).2 = 0) ↔
      ∃ k, (ctmcJumpChain s ω k).2 = 0 := by
  classical
  have hrepr (t : ℝ) (ht : 0 ≤ t) :
      ∃ k, JumpHold.jumpTime q s ω k ≤ t ∧ t < JumpHold.jumpTime q s ω (k + 1) := by
    have hex := (hT.eventually_gt_atTop t).exists
    have hfind := Nat.find_spec hex
    cases h : Nat.find hex with
    | zero =>
      rw [h] at hfind
      simp [JumpHold.jumpTime, not_lt.mpr ht] at hfind
    | succ k =>
      refine ⟨k, le_of_not_gt fun hk => ?_, h ▸ hfind⟩
      have := Nat.find_min' hex hk
      omega
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk₁, hk₂⟩ := hrepr n (Nat.cast_nonneg n)
    exact ⟨k, by simpa only [JumpHold.path_eq_ctmcJumpChain hq hE hk₁ hk₂] using hn⟩
  · rintro ⟨k, hk⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (JumpHold.jumpTime q s ω k)
    obtain ⟨j, hj₁, hj₂⟩ := hrepr n (Nat.cast_nonneg n)
    have hmono : Monotone (JumpHold.jumpTime q s ω) :=
      monotone_nat_of_le_succ fun i => by
        rw [JumpHold.jumpTime, JumpHold.jumpTime, Finset.sum_range_succ]
        exact le_add_of_nonneg_right (div_nonneg (hE i) (hq _).le)
    have hkj : k ≤ j := by
      by_contra! hjk
      exact (not_lt_of_ge ((hmono (Nat.succ_le_of_lt hjk)).trans hn.le)) hj₂
    refine ⟨n, ?_⟩
    rw [JumpHold.path_eq_ctmcJumpChain hq hE hj₁ hj₂]
    exact Nat.le_induction hk (fun i _ hi => habsorb i hi) j hkj

private def observationRate (lambda : ℝ≥0) (s : Population) : ℝ :=
  max 1 ((s.1 : ℝ) + (1 + (lambda : ℝ)) * (s.2 : ℝ))

private lemma observationRate_pos (lambda : ℝ≥0) (s : Population) :
    0 < observationRate lambda s :=
  one_pos.trans_le (le_max_left _ _)

private lemma ofReal_observationRate {lambda : ℝ≥0} {s : Population} (hs : s ≠ (0, 0)) :
    ENNReal.ofReal (observationRate lambda s) =
      (s.1 : ℝ≥0∞) + (1 + (lambda : ℝ≥0∞)) * (s.2 : ℝ≥0∞) := by
  have hnat : 1 ≤ s.1 + s.2 := by
    rcases s with ⟨x, y⟩
    simp only [ne_eq, Prod.mk.injEq] at hs
    change 1 ≤ x + y
    omega
  have hle : (1 : ℝ) ≤ (s.1 : ℝ) + (1 + (lambda : ℝ)) * (s.2 : ℝ) := by
    have hcast : (1 : ℝ) ≤ (s.1 : ℝ) + s.2 := by exact_mod_cast hnat
    nlinarith [NNReal.coe_nonneg lambda, Nat.cast_nonneg (α := ℝ) s.2]
  rw [observationRate, max_eq_right hle]
  simp only [← NNReal.coe_natCast, ← NNReal.coe_add,
    ← NNReal.coe_one, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, ENNReal.coe_add,
    ENNReal.coe_one, ENNReal.coe_mul, ENNReal.coe_natCast]

private lemma tsum_event_component {α β : Type*} [DecidableEq β]
    {f : α → β} {w : α → ℝ≥0∞} (d : β → ℝ≥0∞) :
    (∑' z, (∑' k, if z = f k then w k else 0) * d z) =
      ∑' k, w k * d (f k) := by
  simp_rw [← ENNReal.tsum_mul_right, ite_mul, zero_mul]
  rw [tsum_comm]
  exact tsum_congr fun k => tsum_ite_eq _ _

private lemma virus_drift {p γ : PMF ℕ} {lambda : ℝ≥0} {P : Population → PMF Population}
    (hP : IsVirusKernel p γ lambda P) (hp : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤)
    (s : Population) :
    ENNReal.ofReal (observationRate lambda s) *
        (∫⁻ z, ((populationSize z : ℝ≥0) : ℝ≥0∞) ∂(P s).toMeasure) ≤
      ENNReal.ofReal (observationRate lambda s + (∑' k : ℕ, (k : ℝ≥0∞) * p k).toReal) *
        (populationSize s : ℝ≥0∞) := by
  let m := ∑' k : ℕ, (k : ℝ≥0∞) * p k
  let q := ENNReal.ofReal (observationRate lambda s)
  let d (z : Population) : ℝ≥0∞ := ((populationSize z - populationSize s : ℕ) : ℝ≥0∞)
  have hq₀ : q ≠ 0 := (ENNReal.ofReal_pos.mpr (observationRate_pos lambda s)).ne'
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ENNReal.coe_natCast]
  simp_rw [mul_comm (↑(populationSize _) : ℝ≥0∞)]
  change q * (∑' z : Population, P s z * (populationSize z : ℝ≥0∞)) ≤ _
  have hsize (z : Population) : (populationSize z : ℝ≥0∞) ≤ (populationSize s : ℝ≥0∞) + d z := by
    dsimp [d]
    rw [← Nat.cast_add, Nat.cast_le]
    omega
  have hmean : q * (∑' z : Population, P s z * d z) ≤
      (populationSize s : ℝ≥0∞) * m := by
    by_cases hs : s = (0, 0)
    · have h := hP s
      rw [ite_eq_left hs] at h
      simp [h, PMF.pure_apply, d]
    · have h := hP s
      rw [ite_eq_right hs] at h
      have hqP (z : Population) : q * P s z = eventRate p γ lambda s z := by
        rw [h, ← ofReal_observationRate hs, ← mul_comm, ENNReal.div_mul_cancel hq₀ hqtop]
      rw [← ENNReal.tsum_mul_left]
      simp_rw [← mul_assoc, hqP, eventRate, add_mul, tsum_add]
      calc
        _ = (∑' k : ℕ, (s.1 : ℝ≥0∞) * p k * d (healthyEvent s k)) +
            (∑' k : ℕ, (if 1 ≤ k then (s.2 : ℝ≥0∞) * p k else 0) *
              d (infectedEvent s k)) +
            (∑' k : ℕ, (s.2 : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * γ k *
              d (lysisEvent s k)) := by
          have hif (z : Population) (k : ℕ) :
              (if 1 ≤ k ∧ z = infectedEvent s k then (s.2 : ℝ≥0∞) * p k else 0) =
                if z = infectedEvent s k then (if 1 ≤ k then (s.2 : ℝ≥0∞) * p k else 0)
                else 0 := by
            split_ifs <;> simp_all
          change (∑' z : Population, (∑' k : ℕ, if z = healthyEvent s k then _ else 0) * d z) +
            (∑' z : Population, (∑' k : ℕ, if 1 ≤ k ∧ z = infectedEvent s k then _
              else 0) * d z) +
            (∑' z : Population, (∑' k : ℕ, if z = lysisEvent s k then _ else 0) * d z) = _
          simp_rw [hif, tsum_event_component]
        _ ≤ (∑' k : ℕ, (s.1 : ℝ≥0∞) * ((k : ℝ≥0∞) * p k)) +
            (∑' k : ℕ, (s.2 : ℝ≥0∞) * ((k : ℝ≥0∞) * p k)) + 0 := by
          have hh (k : ℕ) : d (healthyEvent s k) ≤ k := by
            dsimp [d, healthyEvent, populationSize]
            exact Nat.cast_le.mpr (by omega)
          have hi (k : ℕ) : d (infectedEvent s k) ≤ k := by
            dsimp [d, infectedEvent, populationSize]
            exact Nat.cast_le.mpr (by omega)
          have hl (k : ℕ) : d (lysisEvent s k) = 0 := by
            dsimp [d, lysisEvent, populationSize]
            exact_mod_cast (show s.1 - min s.1 k + (s.2 - 1 + min s.1 k) -
              (s.1 + s.2) = 0 by omega)
          simp only [hl, mul_zero, tsum_zero, add_zero]
          apply add_le_add
          · exact tsum_le_tsum fun k => by
              simpa only [mul_assoc, mul_comm (p k)] using
                mul_le_mul_right (hh k) ((s.1 : ℝ≥0∞) * p k)
          · exact tsum_le_tsum fun k => by
              by_cases hk : 1 ≤ k
              · rw [ite_eq_left hk]
                simpa only [mul_assoc, mul_comm (p k)] using
                  mul_le_mul_right (hi k) ((s.2 : ℝ≥0∞) * p k)
              · simp [hk]
        _ = (populationSize s : ℝ≥0∞) * m := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, add_zero, ← add_mul]
          simp [m, populationSize]
  calc
    q * (∑' z : Population, P s z * (populationSize z : ℝ≥0∞)) ≤
        q * (∑' z : Population, P s z * ((populationSize s : ℝ≥0∞) + d z)) :=
      mul_le_mul_right (tsum_le_tsum fun z => mul_le_mul_right (hsize z) _) q
    _ = q * (populationSize s : ℝ≥0∞) + q * (∑' z : Population, P s z * d z) := by
      simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [mul_add]
    _ ≤ ENNReal.ofReal (observationRate lambda s + m.toReal) * (populationSize s : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add (observationRate_pos lambda s).le ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hp.ne, add_mul, mul_comm m]
      exact add_le_add_right hmean _

private lemma extinctionProbability_eq_hit_empty {p γ : PMF ℕ} {lambda : ℝ≥0}
    {P : Population → PMF Population} (hP : IsVirusKernel p γ lambda P)
    (hp : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤) (hγ : γ 0 = 0)
    {s : Population} (hs : s.2 ≠ 0) :
    extinctionProbability lambda P s =
      (JumpHold.inputMeasure P).real {ω | ∃ n, ctmcJumpChain s ω n = (0, 0)} := by
  have hT := JumpHold.ae_tendsto_jumpTime_atTop (V := fun z => (populationSize z : ℝ≥0))
    (observationRate_pos lambda) ENNReal.toReal_nonneg (virus_drift hP hp) (fun m => by
      refine ⟨max 1 ((1 + (lambda : ℝ)) * m), fun z hz => ?_⟩
      have hz' : (z.1 : ℝ) + (z.2 : ℝ) ≤ m := by
        exact_mod_cast hz.le
      unfold observationRate
      apply max_le_max_left
      nlinarith [NNReal.coe_nonneg lambda, Nat.cast_nonneg (α := ℝ) z.1,
        mul_nonneg (NNReal.coe_nonneg lambda) (sub_nonneg.mpr hz')]) s
  change (JumpHold.inputMeasure P).real {ω | ∃ n : ℕ,
     (JumpHold.path (observationRate lambda) s ω (n : ℝ)).2 = 0} = _
  unfold Measure.real
  congr 1
  apply measure_congr
  filter_upwards [JumpHold.ae_step_mem_support P, JumpHold.ae_clock_nonneg P, hT]
    with ω hω hE htimes
  exact (path_hits_infected_zero_iff (observationRate_pos lambda) hE htimes
    (fun n => infected_zero_of_support hP (hω n (ctmcJumpChain s ω n)))).trans
    (jumpChain_hits_empty_iff hP hγ hs hω)

-- Compare total counts throughout and compare both types while the second healthy count is
-- positive. Once it reaches zero, the second population consists entirely of infected cells.
private def populationOrder (a b : Population) : Prop :=
  populationSize b ≤ populationSize a ∧ (b.1 ≠ 0 → b.1 ≤ a.1 ∧ a.2 ≤ b.2)

-- Cells are indexed with the infected cells first. The same index selects the cells in both
-- populations, and an index outside a population leaves that population unchanged.
private def reproduction (s : Population) (i k burst : ℕ) : Population :=
  if i < s.2 then
    if k = 0 then lysisEvent s burst else infectedEvent s k
  else if i < populationSize s then healthyEvent s k else s

private def extraLysis (s : Population) (i burst : ℕ) : Population :=
  if i < s.2 then lysisEvent s burst else s

private lemma populationSize_reproduction (s : Population) (i k burst : ℕ) :
    populationSize (reproduction s i k burst) =
      if i < populationSize s then populationSize s + k - 1 else populationSize s := by
  by_cases hi : i < s.2 <;> by_cases ht : i < s.1 + s.2 <;> by_cases hk : k = 0 <;>
    simp only [reproduction, populationSize, hi, ht, hk, ↓reduceIte, lysisEvent, infectedEvent,
      healthyEvent] <;> omega

private lemma reproduction_preserves_order {a b : Population} (h : populationOrder a b)
    (i k r₁ r₂ : ℕ) (hr : r₁ ≤ r₂) (hr₂ : r₂ ≠ 0) :
    populationOrder (reproduction a i k r₁) (reproduction b i k r₂) := by
  obtain ⟨hsize, horder⟩ := h
  constructor
  · rw [populationSize_reproduction, populationSize_reproduction]
    split_ifs <;> omega
  · have hzero : b.1 = 0 → (reproduction b i k r₂).1 = 0 := by
      intro hb
      unfold reproduction
      by_cases hi : i < b.2
      · by_cases hk : k = 0 <;> simp [hi, hk, lysisEvent, infectedEvent, hb]
      · have htotal : ¬ i < populationSize b := by simp [populationSize, hb, hi]
        simp [hi, htotal, hb]
    intro hnew
    obtain ⟨hx, hy⟩ := horder (fun hb => hnew (hzero hb))
    have hr₂pos := Nat.pos_of_ne_zero hr₂
    unfold reproduction at hnew ⊢
    simp only [populationSize] at hsize hnew ⊢
    by_cases ha : i < a.2 <;> by_cases hb : i < b.2 <;>
      by_cases hta : i < a.1 + a.2 <;> by_cases htb : i < b.1 + b.2 <;>
      by_cases hk : k = 0 <;>
      simp only [ha, hb, hta, htb, hk, ↓reduceIte, healthyEvent, infectedEvent, lysisEvent]
        at hnew ⊢ <;> omega

private lemma extraLysis_preserves_order {a b : Population} (h : populationOrder a b)
    (i r₁ r₂ : ℕ) (hr : r₁ ≤ r₂) (hr₂ : r₂ ≠ 0) (shared : Bool) :
    populationOrder (if shared then extraLysis a i r₁ else a) (extraLysis b i r₂) := by
  obtain ⟨hsize, horder⟩ := h
  unfold extraLysis
  constructor
  · simp only [populationSize] at hsize ⊢
    split_ifs at * <;> (try simp only [lysisEvent] at *) <;> omega
  · have hzero : b.1 = 0 → ((if i < b.2 then lysisEvent b r₂ else b) : Population).1 = 0 := by
      intro hb
      split
      · simp [lysisEvent, hb]
      · exact hb
    intro hnew
    obtain ⟨hx, hy⟩ := horder (fun hb => hnew (hzero hb))
    split_ifs at * <;> (try simp only [lysisEvent] at *) <;> omega

private def cappedBurst (n k : ℕ) : Fin (n + 1) :=
  ⟨min n k, Nat.lt_succ_of_le (min_le_left _ _)⟩

private lemma cappedBurst_toOuterMeasure (γ : PMF ℕ) (n : ℕ) (j : Fin (n + 1)) :
    (γ.map (cappedBurst n)).toOuterMeasure (Set.Ici j) =
      ∑' k : ℕ, if j.val ≤ k then γ k else 0 := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun k => ?_
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have hk : j ≤ cappedBurst n k ↔ j.val ≤ k := by
    change j.val ≤ min n k ↔ j.val ≤ k
    exact ⟨fun h => h.trans (min_le_right _ _), fun h => le_min hj h⟩
  simp [Set.indicator, hk]

private lemma sum_mass_finset {α : Type*} (v : PMF α) (U : Finset α) :
    v.toOuterMeasure (U : Set α) = ∑ j ∈ U, v j := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := U) (fun j hj => by simp [hj])]
  exact Finset.sum_congr rfl fun j hj => by simp [hj]

private lemma cappedBurst_coupling (γ₁ γ₂ : PMF ℕ) (n : ℕ)
    (hγ : ∀ j : ℕ, (∑' k : ℕ, if j ≤ k then γ₁ k else 0) ≤
      ∑' k : ℕ, if j ≤ k then γ₂ k else 0) :
    ∃ π : PMF (Fin (n + 1) × Fin (n + 1)),
      π.map Prod.fst = γ₁.map (cappedBurst n) ∧
      π.map Prod.snd = γ₂.map (cappedBurst n) ∧
      ∀ j ∈ π.support, j.1 ≤ j.2 := by
  classical
  let μ₁ := γ₁.map (cappedBurst n)
  let μ₂ := γ₂.map (cappedBurst n)
  let w₁ (j : Fin (n + 1)) := (μ₁ j).toNNReal
  let w₂ (j : Fin (n + 1)) := (μ₂ j).toNNReal
  have hw₁ (j : Fin (n + 1)) : (w₁ j : ℝ≥0∞) = μ₁ j :=
    ENNReal.coe_toNNReal (μ₁.apply_ne_top j)
  have hw₂ (j : Fin (n + 1)) : (w₂ j : ℝ≥0∞) = μ₂ j :=
    ENNReal.coe_toNNReal (μ₂.apply_ne_top j)
  have htot₁ : ∑ j, w₁ j = 1 := by
    apply ENNReal.coe_injective
    simp only [ENNReal.ofNNReal_finsetSum, hw₁, ENNReal.coe_one]
    simpa only [tsum_fintype] using μ₁.tsum_coe
  have htot₂ : ∑ j, w₂ j = 1 := by
    apply ENNReal.coe_injective
    simp only [ENNReal.ofNNReal_finsetSum, hw₂, ENNReal.coe_one]
    simpa only [tsum_fintype] using μ₂.tsum_coe
  have hdom : StatMech.Probability.StochasticDom w₁ w₂ := by
    intro U hU
    by_cases hnon : U.Nonempty
    · let j := U.min' hnon
      have hset : (U : Set (Fin (n + 1))) = Set.Ici j := by
        ext k
        exact ⟨fun hk => U.min'_le k hk, fun hk => hU hk (U.min'_mem hnon)⟩
      apply ENNReal.coe_le_coe.mp
      rw [ENNReal.ofNNReal_finsetSum, ENNReal.ofNNReal_finsetSum]
      simp_rw [hw₁, hw₂, ← sum_mass_finset, hset]
      exact (cappedBurst_toOuterMeasure γ₁ n j).trans_le
        ((hγ j).trans_eq (cappedBurst_toOuterMeasure γ₂ n j).symm)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hnon]
  obtain ⟨f, hf⟩ := StatMech.Probability.exists_isMonotoneCoupling_of_stochasticDom
    (htot₁.trans htot₂.symm) hdom
  let π := PMF.ofFintype (fun j => (f j : ℝ≥0∞)) (by
    rw [Fintype.sum_prod_type]
    simp only [← ENNReal.ofNNReal_finsetSum, hf.fst_marginal, hw₁]
    simpa only [tsum_fintype] using μ₁.tsum_coe)
  refine ⟨π, PMF.ext fun j => ?_, PMF.ext fun j => ?_, fun j hj => ?_⟩
  · rw [PMF.map_fst_apply]
    simp only [π, PMF.ofFintype_apply, ← ENNReal.ofNNReal_finsetSum, hf.fst_marginal, hw₁, μ₁]
  · rw [PMF.map_snd_apply]
    simp only [π, PMF.ofFintype_apply, ← ENNReal.ofNNReal_finsetSum, hf.snd_marginal, hw₂, μ₂]
  · by_contra! h
    exact (PMF.mem_support_iff _ _).mp hj (by
      rw [show π j = (f j : ℝ≥0∞) from rfl, hf.supported _ _ (not_le.mpr h), ENNReal.coe_zero])

private noncomputable def pmfMean {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k, p k * f k

private lemma pmfMean_const {α : Type*} (p : PMF α) (c : ℝ≥0∞) :
    pmfMean p (fun _ => c) = c := by
  rw [pmfMean, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private lemma pmfMean_map {α β : Type*} (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) :
    pmfMean (p.map f) g = pmfMean p (fun k => g (f k)) := by
  classical
  simp only [pmfMean, PMF.map_apply]
  exact tsum_event_component g

private lemma pmfMean_mono {α : Type*} {p : PMF α} {f g : α → ℝ≥0∞}
    (h : ∀ k ∈ p.support, f k ≤ g k) : pmfMean p f ≤ pmfMean p g := by
  apply tsum_le_tsum
  intro k
  by_cases hk : p k = 0
  · simp [hk]
  · exact mul_le_mul_right (h k ((PMF.mem_support_iff _ _).mpr hk)) _

private lemma sum_range_cell_types (x y N : ℕ) (hN : x + y ≤ N) (A B C : ℝ≥0∞) :
    (∑ i ∈ Finset.range N, if i < y then A else if i < x + y then B else C) =
      (y : ℝ≥0∞) * A + (x : ℝ≥0∞) * B + (↑(N - (x + y)) : ℝ≥0∞) * C := by
  have h₁ : (∑ i ∈ Finset.range y, if i < y then A else if i < x + y then B else C) =
      (y : ℝ≥0∞) * A := by
    rw [show (∑ i ∈ Finset.range y, if i < y then A else if i < x + y then B else C) =
        ∑ _i ∈ Finset.range y, A by
      exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]]
    simp
  have h₂ : (∑ i ∈ Finset.range x, if y + i < y then A
        else if y + i < x + y then B else C) = (x : ℝ≥0∞) * B := by
    rw [show (∑ i ∈ Finset.range x, if y + i < y then A
          else if y + i < x + y then B else C) = ∑ _i ∈ Finset.range x, B by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]]
    simp
  have h₃ : (∑ i ∈ Finset.range (N - (x + y)), if x + y + i < y then A
        else if x + y + i < x + y then B else C) = (↑(N - (x + y)) : ℝ≥0∞) * C := by
    rw [show (∑ i ∈ Finset.range (N - (x + y)), if x + y + i < y then A
          else if x + y + i < x + y then B else C) = ∑ _i ∈ Finset.range (N - (x + y)), C by
      exact Finset.sum_congr rfl fun i _ => by
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]]
    simp
  let F (i : ℕ) := if i < y then A else if i < x + y then B else C
  change (∑ i ∈ Finset.range N, F i) = _
  calc (∑ i ∈ Finset.range N, F i) =
      (∑ i ∈ Finset.range (x + y), F i) +
        (∑ i ∈ Finset.range (N - (x + y)), F (x + y + i)) := by
          rw [← Finset.sum_range_add, Nat.add_sub_of_le hN]
    _ = _ := by
      have hf : (∑ i ∈ Finset.range (x + y), F i) =
          (∑ i ∈ Finset.range y, F i) + ∑ i ∈ Finset.range x, F (y + i) := by
        rw [← Finset.sum_range_add, add_comm y x]
      rw [hf]
      change _ + _ + _ = _
      rw [h₁, h₂, h₃]

private noncomputable def reproductionMean (p γ : PMF ℕ) (s : Population)
    (f : Population → ℝ≥0∞) (i : ℕ) : ℝ≥0∞ :=
  pmfMean p fun k => pmfMean γ fun r => f (reproduction s i k r)

private noncomputable def extraLysisMean (γ : PMF ℕ) (s : Population)
    (f : Population → ℝ≥0∞) (i : ℕ) : ℝ≥0∞ :=
  pmfMean γ fun r => f (extraLysis s i r)

private noncomputable def lysisMean (γ : PMF ℕ) (s : Population) (f : Population → ℝ≥0∞) :
    ℝ≥0∞ := pmfMean γ fun k => f (lysisEvent s k)

private noncomputable def infectedBirthMean (p : PMF ℕ) (s : Population)
    (f : Population → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ, if 1 ≤ k then p k * f (infectedEvent s k) else 0

private lemma reproductionMean_eq (p γ : PMF ℕ) (s : Population) (f : Population → ℝ≥0∞)
    (i : ℕ) :
    reproductionMean p γ s f i =
      if i < s.2 then p 0 * lysisMean γ s f + infectedBirthMean p s f
      else if i < populationSize s then pmfMean p (fun k => f (healthyEvent s k)) else f s := by
  unfold reproductionMean
  by_cases hi : i < s.2
  · rw [ite_eq_left hi]
    have hterm (k : ℕ) :
        p k * pmfMean γ (fun r => f (reproduction s i k r)) =
          (if k = 0 then p 0 * lysisMean γ s f else 0) +
            (if 1 ≤ k then p k * f (infectedEvent s k) else 0) := by
      rcases k with _ | k
      · simp [reproduction, hi, lysisMean]
      · simp [reproduction, hi, pmfMean_const]
    change (∑' k, p k * pmfMean γ (fun r => f (reproduction s i k r))) = _
    simp_rw [hterm]
    rw [tsum_add, tsum_ite_eq]
    rfl
  · by_cases ht : i < populationSize s
    · simp only [reproduction, hi, ht, ↓reduceIte, pmfMean_const]
    · simp only [reproduction, hi, ht, ↓reduceIte, pmfMean_const]

private lemma extraLysisMean_eq (γ : PMF ℕ) (s : Population) (f : Population → ℝ≥0∞) (i : ℕ) :
    extraLysisMean γ s f i = if i < s.2 then lysisMean γ s f else f s := by
  by_cases hi : i < s.2
  · simp only [extraLysisMean, extraLysis, hi, ↓reduceIte, lysisMean]
  · simp only [extraLysisMean, extraLysis, hi, ↓reduceIte, pmfMean_const]

private lemma virusRate_pmfMean {p γ : PMF ℕ} {lambda : ℝ≥0} {P : Population → PMF Population}
    (hP : IsVirusKernel p γ lambda P) {s : Population} (hs : s ≠ (0, 0))
    (f : Population → ℝ≥0∞) :
    ENNReal.ofReal (observationRate lambda s) * pmfMean (P s) f =
      (s.1 : ℝ≥0∞) * pmfMean p (fun k => f (healthyEvent s k)) +
      (s.2 : ℝ≥0∞) * infectedBirthMean p s f +
      (s.2 : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * lysisMean γ s f := by
  let q := ENNReal.ofReal (observationRate lambda s)
  have h := hP s
  rw [ite_eq_right hs] at h
  have hqP (z : Population) : q * P s z = eventRate p γ lambda s z := by
    rw [h, ← ofReal_observationRate hs, ← mul_comm, ENNReal.div_mul_cancel
      (ENNReal.ofReal_pos.mpr (observationRate_pos lambda s)).ne' ENNReal.ofReal_ne_top]
  have hif (z : Population) (k : ℕ) :
      (if 1 ≤ k ∧ z = infectedEvent s k then (s.2 : ℝ≥0∞) * p k else 0) =
        if z = infectedEvent s k then (if 1 ≤ k then (s.2 : ℝ≥0∞) * p k else 0) else 0 := by
    split_ifs <;> simp_all
  change q * pmfMean (P s) f = _
  rw [pmfMean, ← ENNReal.tsum_mul_left]
  simp_rw [← mul_assoc, hqP, eventRate, add_mul, tsum_add]
  change (∑' z : Population, (∑' k : ℕ, if z = healthyEvent s k then _ else 0) * f z) +
    (∑' z : Population, (∑' k : ℕ, if 1 ≤ k ∧ z = infectedEvent s k then _ else 0) * f z) +
    (∑' z : Population, (∑' k : ℕ, if z = lysisEvent s k then _ else 0) * f z) = _
  simp_rw [hif, tsum_event_component, infectedBirthMean, lysisMean, pmfMean,
    ← ENNReal.tsum_mul_left]
  congr 2
  · exact tsum_congr fun _ => by rw [mul_assoc]
  · refine tsum_congr fun k => ?_
    by_cases hk : 1 ≤ k <;> simp [hk, mul_assoc]
  · funext k
    exact mul_assoc _ _ _

private noncomputable def idleRate (s : Population) (N : ℕ) (lambda gap : ℝ≥0) : ℝ≥0∞ :=
  (↑(N - populationSize s) : ℝ≥0∞) +
    (lambda : ℝ≥0∞) * (↑(N - s.2) : ℝ≥0∞) + (gap : ℝ≥0∞) * (N : ℝ≥0∞)

-- Pad both sums of reaction rates to the same total by adding events that leave the state fixed.
private noncomputable def paddedMean (p γ : PMF ℕ) (s : Population) (N : ℕ)
    (lambda gap : ℝ≥0) (f : Population → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ i ∈ Finset.range N, reproductionMean p γ s f i) +
    (lambda : ℝ≥0∞) * (∑ i ∈ Finset.range N, extraLysisMean γ s f i) +
    (gap : ℝ≥0∞) * ((N : ℝ≥0∞) * f s)

private lemma paddedMean_eq {p γ : PMF ℕ} {lambda : ℝ≥0} {P : Population → PMF Population}
    (hP : IsVirusKernel p γ lambda P) {s : Population} (hs : s ≠ (0, 0))
    {N : ℕ} (hN : populationSize s ≤ N) (gap : ℝ≥0) (f : Population → ℝ≥0∞) :
    paddedMean p γ s N lambda gap f =
      ENNReal.ofReal (observationRate lambda s) * pmfMean (P s) f +
        idleRate s N lambda gap * f s := by
  have hy : s.2 ≤ N := (Nat.le_add_left _ _).trans hN
  have hsum := sum_range_cell_types s.1 s.2 N hN
    (p 0 * lysisMean γ s f + infectedBirthMean p s f)
    (pmfMean p fun k => f (healthyEvent s k)) (f s)
  have hsum' := sum_range_cell_types 0 s.2 N (by simpa using hy)
    (lysisMean γ s f) (f s) (f s)
  simp only [zero_add, ite_self, Nat.cast_zero, zero_mul, add_zero] at hsum'
  change (∑ i ∈ Finset.range N, if i < s.2 then p 0 * lysisMean γ s f + infectedBirthMean p s f
        else if i < populationSize s then pmfMean p (fun k => f (healthyEvent s k)) else f s) =
      (s.2 : ℝ≥0∞) * (p 0 * lysisMean γ s f + infectedBirthMean p s f) +
        (s.1 : ℝ≥0∞) * pmfMean p (fun k => f (healthyEvent s k)) +
        (↑(N - populationSize s) : ℝ≥0∞) * f s at hsum
  simp only [paddedMean, reproductionMean_eq, extraLysisMean_eq, idleRate]
  rw [hsum, hsum', virusRate_pmfMean hP hs]
  ring

private lemma rate_add_idle {s : Population} (hs : s ≠ (0, 0)) {N : ℕ}
    (hN : populationSize s ≤ N) (lambda gap : ℝ≥0) :
    ENNReal.ofReal (observationRate lambda s) + idleRate s N lambda gap =
      (1 + (lambda : ℝ≥0∞) + (gap : ℝ≥0∞)) * (N : ℝ≥0∞) := by
  have hx : (s.1 : ℝ≥0∞) + (s.2 : ℝ≥0∞) + (↑(N - populationSize s) : ℝ≥0∞) = N := by
    exact_mod_cast Nat.add_sub_of_le hN
  have hy : (s.2 : ℝ≥0∞) + (↑(N - s.2) : ℝ≥0∞) = N := by
    exact_mod_cast Nat.add_sub_of_le ((Nat.le_add_left s.2 s.1).trans hN)
  rw [ofReal_observationRate hs, idleRate]
  calc
    _ = ((s.1 : ℝ≥0∞) + (s.2 : ℝ≥0∞) + (↑(N - populationSize s) : ℝ≥0∞)) +
        (lambda : ℝ≥0∞) * ((s.2 : ℝ≥0∞) + (↑(N - s.2) : ℝ≥0∞)) +
        (gap : ℝ≥0∞) * (N : ℝ≥0∞) := by ring
    _ = _ := by rw [hx, hy]; ring

private lemma idleRate_ne_top (s : Population) (N : ℕ) (lambda gap : ℝ≥0) :
    idleRate s N lambda gap ≠ ⊤ := by
  unfold idleRate
  finiteness

private lemma lysisEvent_capped (s : Population) {N : ℕ} (hs : s.1 ≤ N) (k : ℕ) :
    lysisEvent s (cappedBurst N k).val = lysisEvent s k := by
  simp only [cappedBurst, lysisEvent, ← min_assoc, min_eq_left hs]

private lemma reproduction_capped (s : Population) {N : ℕ} (hs : s.1 ≤ N) (i k r : ℕ) :
    reproduction s i k (cappedBurst N r).val = reproduction s i k r := by
  simp only [reproduction, lysisEvent_capped s hs]

private lemma extraLysis_capped (s : Population) {N : ℕ} (hs : s.1 ≤ N) (i r : ℕ) :
    extraLysis s i (cappedBurst N r).val = extraLysis s i r := by
  simp only [extraLysis, lysisEvent_capped s hs]

private lemma paddedMean_le (p γ₁ γ₂ : PMF ℕ) {lambda₁ lambda₂ : ℝ≥0}
    (hlambda : lambda₁ ≤ lambda₂) (hγ₂_zero : γ₂ 0 = 0)
    (hγ : ∀ j : ℕ, (∑' k : ℕ, if j ≤ k then γ₁ k else 0) ≤
      ∑' k : ℕ, if j ≤ k then γ₂ k else 0)
    {a b : Population} (hab : populationOrder a b) (ha : a ≠ (0, 0))
    {f₁ f₂ : Population → ℝ≥0∞}
    (hf : ∀ a' b', populationOrder a' b' → f₁ a' ≤ f₂ b') :
    paddedMean p γ₁ a (populationSize a) lambda₁ (lambda₂ - lambda₁) f₁ ≤
      paddedMean p γ₂ b (populationSize a) lambda₂ 0 f₂ := by
  let N := populationSize a
  obtain ⟨π, hπ₁, hπ₂, hπ⟩ := cappedBurst_coupling γ₁ γ₂ N hγ
  have hN : 0 < N := by
    rcases a with ⟨x, y⟩
    simp [N, populationSize, Prod.mk.injEq] at ha ⊢
    omega
  have haN : a.1 ≤ N := Nat.le_add_right _ _
  have hbN : b.1 ≤ N := (Nat.le_add_right _ _).trans hab.1
  have hm₁ (f : ℕ → ℝ≥0∞) :
      pmfMean π (fun j => f j.1.val) = pmfMean γ₁ (fun k => f (cappedBurst N k).val) := by
    rw [← pmfMean_map π Prod.fst (fun j : Fin (N + 1) => f j.val), hπ₁, pmfMean_map]
  have hm₂ (f : ℕ → ℝ≥0∞) :
      pmfMean π (fun j => f j.2.val) = pmfMean γ₂ (fun k => f (cappedBurst N k).val) := by
    rw [← pmfMean_map π Prod.snd (fun j : Fin (N + 1) => f j.val), hπ₂, pmfMean_map]
  have hpositive (j) (hj : j ∈ π.support) : j.2.val ≠ 0 := by
    have hj' : j.2 ∈ (γ₂.map (cappedBurst N)).support := by
      rw [← hπ₂, PMF.mem_support_map_iff]
      exact ⟨j, hj, rfl⟩
    obtain ⟨k, hk, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hj'
    have hk' : k ≠ 0 := fun h => ((PMF.mem_support_iff _ _).mp hk) (h ▸ hγ₂_zero)
    rw [← he]
    change min N k ≠ 0
    omega
  have hbase (i : ℕ) : reproductionMean p γ₁ a f₁ i ≤ reproductionMean p γ₂ b f₂ i := by
    unfold reproductionMean
    apply pmfMean_mono
    intro k _
    have h₁ := hm₁ (fun r => f₁ (reproduction a i k r))
    have h₂ := hm₂ (fun r => f₂ (reproduction b i k r))
    simp only [reproduction_capped a haN] at h₁
    simp only [reproduction_capped b hbN] at h₂
    rw [← h₁, ← h₂]
    exact pmfMean_mono fun j hj =>
      hf _ _ (reproduction_preserves_order hab i _ _ _ (hπ j hj) (hpositive j hj))
  have hextra (i : ℕ) (shared : Bool) :
      (if shared then extraLysisMean γ₁ a f₁ i else f₁ a) ≤ extraLysisMean γ₂ b f₂ i := by
    have h₂ := hm₂ (fun r => f₂ (extraLysis b i r))
    simp only [extraLysis_capped b hbN] at h₂
    unfold extraLysisMean
    rw [← h₂]
    cases shared
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← pmfMean_const π (f₁ a)]
      exact pmfMean_mono fun j hj =>
        hf _ _ (extraLysis_preserves_order hab i _ _ (hπ j hj) (hpositive j hj) false)
    · simp only [↓reduceIte]
      have h₁ := hm₁ (fun r => f₁ (extraLysis a i r))
      simp only [extraLysis_capped a haN] at h₁
      rw [← h₁]
      exact pmfMean_mono fun j hj =>
        hf _ _ (extraLysis_preserves_order hab i _ _ (hπ j hj) (hpositive j hj) true)
  have ht : (N : ℝ≥0∞) * f₁ a ≤ ∑ i ∈ Finset.range N, extraLysisMean γ₂ b f₂ i := by
    calc
      _ = ∑ _i ∈ Finset.range N, f₁ a := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hextra i false
  have hlambda_gap : (lambda₁ : ℝ≥0∞) + ((lambda₂ - lambda₁ : ℝ≥0) : ℝ≥0∞) = lambda₂ := by
    exact_mod_cast (add_tsub_cancel_of_le hlambda)
  unfold paddedMean
  calc
    _ ≤ (∑ i ∈ Finset.range N, reproductionMean p γ₂ b f₂ i) +
        (lambda₁ : ℝ≥0∞) * (∑ i ∈ Finset.range N, extraLysisMean γ₂ b f₂ i) +
        ((lambda₂ - lambda₁ : ℝ≥0) : ℝ≥0∞) *
          (∑ i ∈ Finset.range N, extraLysisMean γ₂ b f₂ i) := by
      exact add_le_add (add_le_add (Finset.sum_le_sum fun i _ => hbase i)
        (mul_le_mul_right (Finset.sum_le_sum fun i _ => hextra i true) _))
        (mul_le_mul_right ht _)
    _ = _ := by
      simp only [ENNReal.coe_zero, zero_mul, add_zero]
      rw [add_assoc, ← add_mul, hlambda_gap]

private lemma measurable_jumpChain {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (start : S) (n : ℕ) :
    Measurable fun ω => ctmcJumpChain start ω n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable fun p : S × (ℕ → (S → S) × ℝ) => (p.2 n).1 p.1 :=
      measurable_from_prod_countable_right fun s =>
        (measurable_pi_apply s).comp (measurable_pi_apply n).fst
    exact h.comp (ih.prodMk measurable_id)

private lemma lintegral_comp_first {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (K : S → PMF S) (s : S)
    {F : S → (ℕ → (S → S) × ℝ) → ℝ≥0∞} (hF : ∀ z, Measurable (F z)) :
    ∫⁻ ω, F ((ω 0).1 s) (ctmcShift 1 ω) ∂JumpHold.inputMeasure K =
      ∑' z, K s z * ∫⁻ ω, F z ω ∂JumpHold.inputMeasure K := by
  let μ := JumpHold.inputMeasure K
  have hF' : Measurable fun p : S × (ℕ → (S → S) × ℝ) => F p.1 p.2 :=
    measurable_from_prod_countable_right hF
  have heval : Measurable fun a : (S → S) × ℝ => a.1 s :=
    (measurable_pi_apply s).comp measurable_fst
  have hg : Measurable fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) => F (p.1.1 s) p.2 :=
    hF'.comp ((heval.comp measurable_fst).prodMk measurable_snd)
  have hsplit : Measurable fun ω : ℕ → (S → S) × ℝ => (ω 0, ctmcShift 1 ω) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j => measurable_pi_apply (1 + j))
  let A (z : S) := ∫⁻ ω, F z ω ∂μ
  have hA : Measurable A := measurable_of_countable A
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  calc ∫⁻ ω, F ((ω 0).1 s) (ctmcShift 1 ω) ∂μ =
      ∫⁻ p, F (p.1.1 s) p.2 ∂(JumpHold.stepMeasure K).prod μ := by
        rw [← JumpHold.inputMeasure_map_first, lintegral_map hg hsplit]
    _ = ∫⁻ a, A (a.1 s) ∂JumpHold.stepMeasure K := lintegral_prod _ hg.aemeasurable
    _ = ∫⁻ ξ, A (ξ s) ∂Measure.infinitePi (fun z => (K z).toMeasure) := by
      have hmap := lintegral_map
        (μ := (Measure.infinitePi fun z => (K z).toMeasure).prod (expMeasure 1))
        (hA.comp (measurable_pi_apply s)) measurable_fst
      rw [Measure.map_fst_prod, measure_univ, one_smul] at hmap
      exact hmap.symm
    _ = ∑' z, K s z * A z := by
      rw [← lintegral_map hA (measurable_pi_apply s), Measure.infinitePi_map_eval,
        lintegral_countable']
      exact tsum_congr fun z => by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), mul_comm]

private noncomputable def hitProb {S : Type*} [MeasurableSpace S]
    (K : S → PMF S) (target start : S) : ℝ≥0∞ :=
  JumpHold.inputMeasure K {ω | ∃ n, ctmcJumpChain start ω n = target}

private lemma measurableSet_hit {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (target start : S) :
    MeasurableSet {ω | ∃ n, ctmcJumpChain start ω n = target} := by
  have h : {ω | ∃ n, ctmcJumpChain start ω n = target} =
      ⋃ n, (fun ω => ctmcJumpChain start ω n) ⁻¹' {target} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iUnion fun n => measurable_jumpChain start n (measurableSet_singleton target)

private lemma hitProb_eq {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (K : S → PMF S) {target start : S} (hs : start ≠ target) :
    hitProb K target start = ∑' z, K start z * hitProb K target z := by
  have h := lintegral_comp_first K start
    (F := fun z => {ω | ∃ n, ctmcJumpChain z ω n = target}.indicator 1)
    fun z => measurable_one.indicator (measurableSet_hit target z)
  simp only [lintegral_indicator_one (measurableSet_hit target _)] at h
  simp only [hitProb]
  rw [← lintegral_indicator_one (measurableSet_hit target start), ← h]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact (hs hn).elim
    | succ n => exact ⟨n, (JumpHold.ctmcJumpChain_succ_eq _ _ _).symm.trans hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, (JumpHold.ctmcJumpChain_succ_eq _ _ _).trans hn⟩

private def hitWithin {S : Type*}
    (target start : S) (n : ℕ) : Set (ℕ → (S → S) × ℝ) :=
  {ω | ∃ i ≤ n, ctmcJumpChain start ω i = target}

private lemma measurableSet_hitWithin {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (target start : S) (n : ℕ) :
    MeasurableSet (hitWithin target start n) := by
  have h : hitWithin target start n =
      ⋃ (i : ℕ) (_ : i ≤ n), (fun ω => ctmcJumpChain start ω i) ⁻¹' {target} := by
    ext ω
    simp [hitWithin]
  rw [h]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    measurable_jumpChain start i (measurableSet_singleton target)

private lemma hitProb_le_of_superharmonic {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (K : S → PMF S) (target : S) (u : S → ℝ≥0∞)
    (h₀ : 1 ≤ u target) (hu : ∀ s ≠ target, (∑' z, K s z * u z) ≤ u s) (start : S) :
    hitProb K target start ≤ u start := by
  let μ := JumpHold.inputMeasure K
  have hfinite (n : ℕ) : ∀ s, μ (hitWithin target s n) ≤ u s := by
    induction n with
    | zero =>
      intro s
      by_cases hs : s = target
      · exact prob_le_one.trans (hs ▸ h₀)
      · have : hitWithin target s 0 = ∅ := by
          ext ω
          simp [hitWithin, ctmcJumpChain, hs]
        simp [this]
    | succ n ih =>
      intro s
      by_cases hs : s = target
      · exact prob_le_one.trans (hs ▸ h₀)
      · have hevent (ω : ℕ → (S → S) × ℝ) :
            ω ∈ hitWithin target s (n + 1) ↔
              ctmcShift 1 ω ∈ hitWithin target ((ω 0).1 s) n := by
          constructor
          · rintro ⟨i, hi, h⟩
            cases i with
            | zero => exact (hs h).elim
            | succ i =>
              refine ⟨i, by omega, ?_⟩
              rwa [← JumpHold.ctmcJumpChain_succ_eq]
          · rintro ⟨i, hi, h⟩
            refine ⟨i + 1, by omega, ?_⟩
            rwa [JumpHold.ctmcJumpChain_succ_eq]
        have h := lintegral_comp_first K s
          (F := fun z => (hitWithin target z n).indicator (1 : (ℕ → (S → S) × ℝ) → ℝ≥0∞))
          fun z => measurable_one.indicator (measurableSet_hitWithin target z n)
        simp only [lintegral_indicator_one (measurableSet_hitWithin target _ n)] at h
        calc μ (hitWithin target s (n + 1)) =
            ∫⁻ ω, ((hitWithin target ((ω 0).1 s) n).indicator 1) (ctmcShift 1 ω) ∂μ := by
              rw [← lintegral_indicator_one (measurableSet_hitWithin target s (n + 1))]
              refine lintegral_congr fun ω => ?_
              by_cases hw : ω ∈ hitWithin target s (n + 1)
              · simp [Set.indicator, hw, (hevent ω).mp hw]
              · have hw' := (hevent ω).not.mp hw
                simp [Set.indicator, hw, hw']
          _ = ∑' z, K s z * μ (hitWithin target z n) := h
          _ ≤ u s := (tsum_le_tsum fun z => mul_le_mul_right (ih z) _).trans (hu s hs)
  have hmono : Monotone (hitWithin target start) := fun _ _ h _ ⟨i, hi, he⟩ =>
    ⟨i, hi.trans h, he⟩
  have hset : {ω | ∃ n, ctmcJumpChain start ω n = target} = ⋃ n, hitWithin target start n := by
    ext ω
    exact ⟨fun ⟨i, hi⟩ => Set.mem_iUnion.mpr ⟨i, i, le_rfl, hi⟩,
      fun h => by obtain ⟨_, i, _, hi⟩ := Set.mem_iUnion.mp h; exact ⟨i, hi⟩⟩
  rw [hitProb, hset]
  exact le_of_tendsto' (tendsto_measure_iUnion_atTop (μ := μ) hmono) fun n => hfinite n start

private lemma exists_min_populationOrder (f : Population → ℝ≥0∞) (a : Population) :
    ∃ b, populationOrder a b ∧ ∀ c, populationOrder a c → f b ≤ f c := by
  classical
  let U := ((Finset.range (populationSize a + 1)) ×ˢ
    (Finset.range (populationSize a + 1))).filter (populationOrder a)
  have hU (c : Population) : c ∈ U ↔ populationOrder a c := by
    simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
    rintro ⟨h, _⟩
    simp only [populationSize] at h ⊢
    exact ⟨by omega, by omega⟩
  have hempty : populationOrder a (0, 0) := by
    simp [populationOrder, populationSize]
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image U f ⟨(0, 0), (hU _).mpr hempty⟩
  exact ⟨b, (hU _).mp hb, fun c hc => hmin _ ((hU _).mpr hc)⟩

private lemma hitProb_empty_le (p γ₁ γ₂ : PMF ℕ) {lambda₁ lambda₂ : ℝ≥0}
    (hlambda : lambda₁ ≤ lambda₂) (hγ₂_zero : γ₂ 0 = 0)
    (hγ : ∀ j : ℕ, (∑' k : ℕ, if j ≤ k then γ₁ k else 0) ≤
      ∑' k : ℕ, if j ≤ k then γ₂ k else 0)
    {P₁ P₂ : Population → PMF Population}
    (hP₁ : IsVirusKernel p γ₁ lambda₁ P₁) (hP₂ : IsVirusKernel p γ₂ lambda₂ P₂)
    (s : Population) :
    hitProb P₁ (0, 0) s ≤ hitProb P₂ (0, 0) s := by
  classical
  -- Minimize the second hitting probability over the ordered partner states. At a minimizing
  -- partner the shared event comparison makes the minimum superharmonic for the first kernel.
  let H := hitProb P₂ (0, 0)
  choose b hb hmin using exists_min_populationOrder H
  let G (a : Population) := H (b a)
  have hle (a c : Population) (hc : populationOrder a c) : G a ≤ H c := hmin a c hc
  have hH₀ : H (0, 0) = 1 := by
    have hevent : {ω | ∃ n, ctmcJumpChain ((0, 0) : Population) ω n = (0, 0)} = Set.univ := by
      ext ω
      exact ⟨fun _ => trivial, fun _ => ⟨0, rfl⟩⟩
    simp [H, hitProb, hevent]
  have hG₀ : G (0, 0) = 1 := by
    have hzero : b (0, 0) = (0, 0) := by
      have hs := (hb (0, 0)).1
      simp only [populationSize] at hs
      apply Prod.ext <;> omega
    simpa only [G, hzero] using hH₀
  have hG (a : Population) : G a ≤ 1 := prob_le_one
  refine (hitProb_le_of_superharmonic P₁ (0, 0) G hG₀.ge (fun a ha => ?_) s).trans
    (hle s s ⟨le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩)
  by_cases hb₀ : b a = (0, 0)
  · have hg : G a = 1 := by simp only [G, hb₀, hH₀]
    rw [hg, ← pmfMean_const (P₁ a) 1]
    exact pmfMean_mono fun c _ => hG c
  let N := populationSize a
  let gap : ℝ≥0 := lambda₂ - lambda₁
  have hlambda_gap : (lambda₁ : ℝ≥0∞) + (gap : ℝ≥0∞) = lambda₂ := by
    exact_mod_cast (add_tsub_cancel_of_le hlambda)
  have hmean : pmfMean (P₂ (b a)) H = H (b a) := (hitProb_eq P₂ hb₀).symm
  have hstep := paddedMean_le p γ₁ γ₂ hlambda hγ₂_zero hγ (hb a) ha hle
  rw [paddedMean_eq hP₁ ha le_rfl, paddedMean_eq hP₂ hb₀ (hb a).1, hmean,
    ← add_mul, rate_add_idle hb₀ (hb a).1] at hstep
  change ENNReal.ofReal (observationRate lambda₁ a) * pmfMean (P₁ a) G +
      idleRate a N lambda₁ gap * G a ≤ (1 + (lambda₂ : ℝ≥0∞) + 0) * (N : ℝ≥0∞) * G a
    at hstep
  have hrate := rate_add_idle ha (N := N) le_rfl lambda₁ gap
  rw [add_assoc 1, hlambda_gap] at hrate
  rw [add_zero, ← hrate, add_mul] at hstep
  have hfinite : idleRate a N lambda₁ gap * G a ≠ ⊤ :=
    ENNReal.mul_ne_top (idleRate_ne_top a N lambda₁ gap)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hG a))
  have hmul := (ENNReal.add_le_add_iff_right hfinite).mp hstep
  rw [mul_comm (ENNReal.ofReal (observationRate lambda₁ a)) (pmfMean (P₁ a) G),
    mul_comm (ENNReal.ofReal (observationRate lambda₁ a)) (G a)] at hmul
  exact (ENNReal.mul_le_mul_iff_left
    (ENNReal.ofReal_pos.mpr (observationRate_pos lambda₁ a)).ne' ENNReal.ofReal_ne_top).mp hmul

private lemma extinctionProbability_le (p γ₁ γ₂ : PMF ℕ)
    (hp_mean : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤)
    (hγ₁_zero : γ₁ 0 = 0) (hγ₂_zero : γ₂ 0 = 0)
    {lambda₁ lambda₂ : ℝ≥0} (hlambda : lambda₁ ≤ lambda₂)
    (hγ : ∀ j : ℕ, (∑' k : ℕ, if j ≤ k then γ₁ k else 0) ≤
      ∑' k : ℕ, if j ≤ k then γ₂ k else 0)
    {P₁ P₂ : Population → PMF Population}
    (hP₁ : IsVirusKernel p γ₁ lambda₁ P₁) (hP₂ : IsVirusKernel p γ₂ lambda₂ P₂)
    {s : Population} (hs : s.2 ≠ 0) :
    extinctionProbability lambda₁ P₁ s ≤ extinctionProbability lambda₂ P₂ s := by
  rw [extinctionProbability_eq_hit_empty hP₁ hp_mean hγ₁_zero hs,
    extinctionProbability_eq_hit_empty hP₂ hp_mean hγ₂_zero hs]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (hitProb_empty_le p γ₁ γ₂ hlambda hγ₂_zero hγ hP₁ hP₂ s)

end Helpers

/-- **Extinction increases with lytic aggressiveness.** For a common reproduction law `p`
with finite mean and `p 1 ≠ 1`, finite-mean burst laws `γ₁`, `γ₂` assigning no mass to zero,
and positive common initial healthy and infected populations, extinction probability is
nondecreasing when both aggressiveness and the burst law increase. Burst laws are compared
by all tail probabilities. In particular, for `γ₁`, zero aggressiveness maximizes the
long-run survival probability `1 - η` among all nonnegative aggressiveness values.

The kernels are specified by the transition rates of Section 2.1; their jump-and-hold
construction counts self-loop events. Finite means ensure non-explosion, and absorption of
the infected population at zero makes integer-time extinction the event `Y(t) → 0`.

Source: J. E. Björnberg, T. Britton, E. I. Broman and E. Natan,
"A stochastic model for virus growth in a cell population", arXiv:1112.4694 (2011),
Section 2.1 and Theorem 1.1, https://doi.org/10.48550/arXiv.1112.4694. -/
public theorem extinctionProbability_mono
    (p γ₁ γ₂ : PMF ℕ)
    (hp_mean : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤)
    (hγ₁_mean : (∑' k : ℕ, (k : ℝ≥0∞) * γ₁ k) < ⊤)
    (hγ₂_mean : (∑' k : ℕ, (k : ℝ≥0∞) * γ₂ k) < ⊤)
    (hp_one : p 1 ≠ 1) (hγ₁_zero : γ₁ 0 = 0) (hγ₂_zero : γ₂ 0 = 0)
    (x₀ y₀ : ℕ) (hx₀ : 1 ≤ x₀) (hy₀ : 1 ≤ y₀)
    (lambda₁ lambda₂ : ℝ≥0) (hlambda : lambda₁ ≤ lambda₂)
    (hγ : ∀ k : ℕ, (∑' j : ℕ, if k ≤ j then γ₁ j else 0) ≤
      ∑' j : ℕ, if k ≤ j then γ₂ j else 0)
    (P₁ P₂ : (ℕ × ℕ) → PMF (ℕ × ℕ))
    (hP₁ : IsVirusKernel p γ₁ lambda₁ P₁) (hP₂ : IsVirusKernel p γ₂ lambda₂ P₂) :
    extinctionProbability lambda₁ P₁ (x₀, y₀) ≤ extinctionProbability lambda₂ P₂ (x₀, y₀) ∧
      ∀ (lambda : ℝ≥0) (P₀ Plambda : (ℕ × ℕ) → PMF (ℕ × ℕ)),
        IsVirusKernel p γ₁ 0 P₀ → IsVirusKernel p γ₁ lambda Plambda →
          1 - extinctionProbability lambda Plambda (x₀, y₀) ≤
            1 - extinctionProbability 0 P₀ (x₀, y₀)
    := by
  -- The proof uses the reproduction mean and applies even at zero initial healthy cells.
  have _ := And.intro hγ₁_mean (And.intro hγ₂_mean (And.intro hp_one hx₀))
  have hy : y₀ ≠ 0 := by omega
  refine ⟨extinctionProbability_le p γ₁ γ₂ hp_mean hγ₁_zero hγ₂_zero hlambda hγ hP₁ hP₂ hy, ?_⟩
  intro lambda P₀ Plambda hP₀ hPlambda
  have h := extinctionProbability_le p γ₁ γ₁ hp_mean hγ₁_zero hγ₁_zero
    zero_le (fun _ => le_rfl) hP₀ hPlambda (s := (x₀, y₀)) hy
  linarith

end WantedExt.Biology.VirusLyticAggressivenessWanted
