/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.StructuredSweepFixation
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib

/-!
# Fixation time of a strongly beneficial allele across colonies

Greven, Pfaffelhuber, Pokalyuk and Wakolbinger study the frequencies `X ∈ [0, 1]^d` of a
beneficial allele in `d` colonies under selection `α` and migration `μ`, conditioned on fixation
and started from one founder in colony `ι`. This file proves their Theorem 2 on the fixation time
`T_fix` on the time scale `log α / α`, as `α → ∞`.

## Main results

* `WantedExt.Biology.PopulationGenetics.StructuredSweepFixationWanted.fixationTime_asymptotics`:
  `(α / log α) T_fix` converges in probability to `2` when `μ ∈ Θ(α)`, in probability to
  `2 + S_{𝓘^{ι,γ}}` when `μ ∈ Θ(α^γ)` with `γ ∈ [0, 1]`, and in distribution to `1 + S_{𝓙^ι}`
  when `μ = 1 / log α` for large `α`.

## Proof

The proof works with the martingale problem of the conditioned system and does not use the
ancestral selection graph. Expectations of exponentials of the frequencies at fixed times are
compared through differential inequalities. They show that a colony is established or empty after
a short time, that an established colony is populated one time unit later, and that fixation
follows two time units after the last colony is established. For migration of polynomial order,
moment bounds for the founder solution locate the establishment times. For `μ = 1 / log α`, the
establishment times, the accumulated infection pressures and the fixation time stopped at a
horizon are recorded in a compact set. Every limit law of these records satisfies the equations
of the random epidemic, and a limiting exponential-moment identity (`lim_clock`) identifies the
joint law of its completed clocks in `clk_law` as independent exponential variables.
The horizon is then sent to infinity.

Source: A. Greven, P. Pfaffelhuber, C. Pokalyuk, and A. Wakolbinger, *The fixation time of a
strongly beneficial allele in a structured population*, Electron. J. Probab. 21 (2016),
arXiv:1402.1769, Definition 2.5 and Theorem 2 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped NNReal ENNReal

namespace WantedExt.Biology.PopulationGenetics.StructuredSweepFixationWanted

open Domains.Biology.PopulationGenetics.StructuredSweep
open MetaMathlibExt (partialDeriv)

variable {d : ℕ}

section Epi

variable {a : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} {ι : Fin d}

private theorem haz_cont (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (τ : Fin d → ℝ≥0∞) (j : Fin d) :
    Continuous (cumulativeHazard a ρ τ j) := by
  unfold cumulativeHazard
  exact continuous_finsetSum _ fun k _ =>
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (ENNReal.continuous_sub_right _)

private theorem haz_mono (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (τ : Fin d → ℝ≥0∞) (j : Fin d) :
    Monotone (cumulativeHazard a ρ τ j) := fun _ _ h =>
  Finset.sum_le_sum fun _ _ => mul_le_mul_right (tsub_le_tsub_right h _) _

/-- The infection time is attained. -/
private theorem haz_iff (τ : Fin d → ℝ≥0∞) (j : Fin d) (e s : ℝ≥0∞) (hs : s ≠ ⊤) :
    sInf {t | e ≤ cumulativeHazard a ρ τ j t} ≤ s ↔ e ≤ cumulativeHazard a ρ τ j s := by
  refine ⟨fun h => ?_, fun h => sInf_le h⟩
  have hne : {t | e ≤ cumulativeHazard a ρ τ j t}.Nonempty := by
    by_contra h1
    rw [Set.not_nonempty_iff_eq_empty] at h1
    rw [h1, sInf_empty, top_le_iff] at h
    exact hs h
  have hcl : IsClosed {t | e ≤ cumulativeHazard a ρ τ j t} :=
    isClosed_le continuous_const (haz_cont a ρ τ j)
  exact le_trans (hcl.sInf_mem hne) (haz_mono a ρ τ j h)

private theorem epi_iota (E : Fin d → ℝ≥0∞) : epidemicTimes a ρ ι E ι = 0 := by
  rw [← infectionUpdate_epidemicTimes]
  simp [infectionUpdate]

private theorem epi_ne (E : Fin d → ℝ≥0∞) {j : Fin d} (hj : j ≠ ι) : epidemicTimes a ρ ι E j =
    sInf {t | E j ≤ cumulativeHazard a ρ (epidemicTimes a ρ ι E) j t} := by
  conv_lhs => rw [← infectionUpdate_epidemicTimes]
  simp [infectionUpdate, hj]

/-- Every colony is infected after a finite time. -/
private theorem epi_fin (hρ : ∀ k, 0 < ρ k)
    (h : ∀ j, Relation.ReflTransGen (fun k l => k ≠ l ∧ 0 < a k l) ι j) (E : Fin d → ℝ)
    (j : Fin d) : epidemicTimes a ρ ι (fun j => ENNReal.ofReal (E j)) j ≠ ⊤ := by
  have := h j
  induction this with
  | refl => rw [epi_iota]; exact ENNReal.zero_ne_top
  | @tail k l _ hkl ih =>
    by_cases hl : l = ι
    · rw [hl, epi_iota]; exact ENNReal.zero_ne_top
    set T := epidemicTimes a ρ ι fun j => ENNReal.ofReal (E j) with hT
    have hr : 0 < 2 * ρ k * a k l := by have := hρ k; have := hkl.2; positivity
    have h1 : T l ≤ T k + 1 + ENNReal.ofReal (E l / (2 * ρ k * a k l)) := by
      rw [hT, epi_ne _ hl, ← hT]
      refine sInf_le ?_
      change ENNReal.ofReal (E l) ≤ ∑ i ∈ Finset.univ.erase l, _
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ENNReal.ofReal (2 * ρ i * a i l) *
        (T k + 1 + ENNReal.ofReal (E l / (2 * ρ k * a k l)) - (T i + 1)))
        (fun _ _ => zero_le) (Finset.mem_erase.2 ⟨hkl.1, Finset.mem_univ k⟩))
      have hf : T k + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ih, ENNReal.one_ne_top⟩
      rw [ENNReal.add_sub_cancel_left hf, ← ENNReal.ofReal_mul hr.le]
      exact ENNReal.ofReal_le_ofReal (mul_div_cancel₀ (E l) hr.ne').ge
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ih, ENNReal.one_ne_top⟩, ENNReal.ofReal_ne_top⟩) h1

/-- The hazard in real numbers. -/
private noncomputable def hz (a : Fin d → Fin d → ℝ) (ρ t : Fin d → ℝ) (j : Fin d) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.erase j, 2 * ρ k * a k j * max (s - t k - 1) 0

/-- **Stopped infection times solve the epidemic equations up to the horizon.** -/
private theorem epi_core (hρ : ∀ k, 0 < ρ k) (ha : ∀ i k, i ≠ k → 0 ≤ a i k) {E t : Fin d → ℝ}
    {K : ℝ} (hE : ∀ j, j ≠ ι → 0 < E j) (ht0 : t ι = 0) (ht : ∀ j, 0 ≤ t j)
    (_htK : ∀ j, t j ≤ K)
    (hH : ∀ j, j ≠ ι → E j = hz a ρ t j (t j) ∨ (hz a ρ t j (t j) < E j ∧ t j = K)) (n : ℕ) :
    ∀ j, ∀ s : ℝ, 0 ≤ s → s < K → s < n →
      (t j ≤ s ↔ epidemicTimes a ρ ι (fun j => ENNReal.ofReal (E j)) j ≤ ENNReal.ofReal s) := by
  set T := epidemicTimes a ρ ι fun j => ENNReal.ofReal (E j) with hT
  induction n with
  | zero => intro j s h0 _ h1; exact absurd h1 (by simpa using h0)
  | succ n ih =>
    intro j s hs0 hsK hsn
    push_cast at hsn
    by_cases hj : j = ι
    · rw [hj, ht0, hT, epi_iota]
      exact ⟨fun _ => zero_le, fun _ => hs0⟩
    have hterm : ∀ k, ENNReal.ofReal s - (T k + 1) = ENNReal.ofReal (s - t k - 1) := by
      intro k
      rcases le_or_gt (t k) (s - 1) with h1 | h1
      · have h2 : 0 ≤ s - 1 := (ht k).trans h1
        have h3 := (ih k (s - 1) h2 (by linarith) (by linarith)).1 h1
        have h4 : T k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3
        have h5 : (T k).toReal ≤ s - 1 := ENNReal.toReal_le_of_le_ofReal h2 h3
        have h6 := (ih k (T k).toReal ENNReal.toReal_nonneg (by linarith) (by linarith)).2
          (by rw [ENNReal.ofReal_toReal h4])
        have h7 := (ih k (t k) (ht k) (by linarith) (by linarith)).1 le_rfl
        have h8 : T k = ENNReal.ofReal (t k) := by
          refine le_antisymm h7 ?_
          rw [← ENNReal.ofReal_toReal h4]
          exact ENNReal.ofReal_le_ofReal h6
        rw [h8, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (ht k) zero_le_one,
          ← ENNReal.ofReal_sub _ (by have := ht k; positivity)]
        congr 1
        ring
      · rw [ENNReal.ofReal_of_nonpos (p := s - t k - 1) (by linarith)]
        refine tsub_eq_zero_of_le ?_
        rcases lt_or_ge (s - 1) 0 with h2 | h2
        · refine le_trans ?_ (le_add_self : (1 : ℝ≥0∞) ≤ T k + 1)
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · have h3 : ¬ T k ≤ ENNReal.ofReal (s - 1) := fun h =>
            absurd ((ih k (s - 1) h2 (by linarith) (by linarith)).2 h) (not_le.2 h1)
          have h4 : ENNReal.ofReal s = ENNReal.ofReal (s - 1) + 1 := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add h2 zero_le_one]
            congr 1
            ring
          rw [h4]
          exact add_le_add (not_le.1 h3).le le_rfl
    have hr : ∀ k ∈ Finset.univ.erase j, 0 ≤ 2 * ρ k * a k j := fun k hk => by
      have := hρ k
      have := ha k j (Finset.ne_of_mem_erase hk)
      positivity
    have hhaz : cumulativeHazard a ρ T j (ENNReal.ofReal s) = ENNReal.ofReal (hz a ρ t j s) := by
      unfold cumulativeHazard hz
      rw [ENNReal.ofReal_sum_of_nonneg fun k hk => mul_nonneg (hr k hk) (le_max_right _ _)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hterm, ENNReal.ofReal_mul (hr k hk), ENNReal.ofReal_max, ENNReal.ofReal_zero,
        max_eq_left zero_le]
    have hTj : T j ≤ ENNReal.ofReal s ↔ E j ≤ hz a ρ t j s := by
      rw [hT, epi_ne _ hj, ← hT, haz_iff _ _ _ _ ENNReal.ofReal_ne_top, hhaz,
        ENNReal.ofReal_le_ofReal_iff']
      have := hE j hj
      constructor
      · rintro (h | h)
        · exact h
        · linarith
      · exact Or.inl
    have hmono : ∀ u v : ℝ, u ≤ v → hz a ρ t j u ≤ hz a ρ t j v := fun u v huv =>
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (max_le_max (by linarith) le_rfl) (hr k hk)
    rw [hTj]
    constructor
    · intro h
      rcases hH j hj with h1 | h1
      · rw [h1]; exact hmono _ _ h
      · linarith [h1.2]
    · intro h
      by_contra hlt
      rw [not_le] at hlt
      have h2 := hmono _ _ hlt.le
      rcases hH j hj with h1 | h1
      · -- the hazard is strictly increasing once positive
        have h3 : 0 < hz a ρ t j s := (hE j hj).trans_le h
        obtain ⟨k, hk, hk0⟩ : ∃ k ∈ Finset.univ.erase j, 0 < 2 * ρ k * a k j *
            max (s - t k - 1) 0 := by
          by_contra hcon
          push Not at hcon
          exact absurd h3 (not_lt.2 (Finset.sum_nonpos hcon))
        have h4 : 0 < max (s - t k - 1) 0 := by
          rcases (le_max_right (s - t k - 1) 0).eq_or_lt with h5 | h5
          · rw [← h5, mul_zero] at hk0; exact absurd hk0 (lt_irrefl _)
          · exact h5
        have h5 : 0 < 2 * ρ k * a k j := pos_of_mul_pos_left hk0 h4.le
        have h6 : hz a ρ t j s < hz a ρ t j (t j) := by
          refine Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left
            (max_le_max (by linarith) le_rfl) (hr i hi)) ⟨k, hk, mul_lt_mul_of_pos_left ?_ h5⟩
          have h7 : 0 < s - t k - 1 := by
            rcases lt_max_iff.1 h4 with h | h
            · exact h
            · exact absurd h (lt_irrefl _)
          rw [max_eq_left h7.le]
          exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
        linarith
      · linarith [h1.1]

/-- **Identification of the fixation time of the epidemic**, stopped at the horizon. -/
private theorem epi_time (hρ : ∀ k, 0 < ρ k) (ha : ∀ i k, i ≠ k → 0 ≤ a i k)
    (hconn : ∀ j, Relation.ReflTransGen (fun k l => k ≠ l ∧ 0 < a k l) ι j) {E t : Fin d → ℝ}
    {K : ℝ} (hE : ∀ j, j ≠ ι → 0 < E j) (ht0 : t ι = 0) (ht : ∀ j, 0 ≤ t j)
    (htK : ∀ j, t j ≤ K)
    (hH : ∀ j, j ≠ ι → E j = hz a ρ t j (t j) ∨ (hz a ρ t j (t j) < E j ∧ t j = K)) {M : ℝ}
    (hM : ∀ j, t j ≤ M) (hM' : ∃ j, t j = M) :
    min (1 + (randomEpidemicTime a ρ ι fun j => ENNReal.ofReal (E j)).toReal) K =
      min (M + 2) K := by
  set T := epidemicTimes a ρ ι fun j => ENNReal.ofReal (E j) with hT
  have hfin : ∀ j, T j ≠ ⊤ := epi_fin hρ hconn E
  have hcore := fun n => epi_core (n := n) hρ ha hE ht0 ht htK hH
  rw [← hT] at hcore
  have hmin : ∀ j, t j = min (T j).toReal K := by
    intro j
    obtain ⟨n, hn⟩ := exists_nat_gt K
    rcases (htK j).lt_or_eq with h1 | h1
    · have h2 := (hcore n j (t j) (ht j) h1 (h1.trans hn)).1 le_rfl
      have h3 := ENNReal.toReal_le_of_le_ofReal (ht j) h2
      have h4 := (hcore n j (T j).toReal ENNReal.toReal_nonneg (by linarith) (by linarith)).2
        (by rw [ENNReal.ofReal_toReal (hfin j)])
      rw [min_eq_left (by linarith)]
      linarith
    · rw [h1]
      refine (min_eq_right ?_).symm
      by_contra h2
      rw [not_le] at h2
      have h4 := (hcore n j (T j).toReal ENNReal.toReal_nonneg h2 (h2.trans hn)).2
        (by rw [ENNReal.ofReal_toReal (hfin j)])
      linarith
  obtain ⟨J, -, hJ⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨ι, Finset.mem_univ ι⟩ T
  have hmax : ∀ j, (T j).toReal ≤ (T J).toReal := fun j =>
    ENNReal.toReal_mono (hfin J) (hJ ▸ Finset.le_sup (Finset.mem_univ j))
  have h1 : (randomEpidemicTime a ρ ι fun j => ENNReal.ofReal (E j)).toReal =
      (T J).toReal + 1 := by
    rw [randomEpidemicTime_eq, ← hT, hJ, ENNReal.toReal_add (hfin J) ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have h2 : M = min (T J).toReal K := by
    obtain ⟨j, hj⟩ := hM'
    refine le_antisymm ?_ (by rw [← hmin]; exact hM J)
    rw [← hj, hmin j]
    exact min_le_min (hmax j) le_rfl
  rw [h1, h2]
  rcases le_total (T J).toReal K with h | h
  · rw [min_eq_left h]; congr 1; ring
  · rw [min_eq_right h, min_eq_right (by linarith), min_eq_right (by linarith)]

private theorem meas_times (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d) (j : Fin d) :
    Measurable fun E : Fin d → ℝ≥0∞ => epidemicTimes a ρ ι E j := by
  unfold epidemicTimes
  refine Measurable.iInf fun n => ?_
  induction n generalizing j with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    unfold infectionUpdate
    by_cases hj : j = ι
    · simp only [hj, ite_true]; exact measurable_const
    simp only [hj, ite_false]
    refine measurable_of_Iic fun s => ?_
    by_cases hs : s = ⊤
    · rw [hs]; simp
    have h1 : ((fun E : Fin d → ℝ≥0∞ => sInf {t | E j ≤ cumulativeHazard a ρ
        ((fun τ j => if j = ι then 0 else sInf {t | E j ≤ cumulativeHazard a ρ τ j t})^[n]
          (fun _ => ⊤)) j t}) ⁻¹' Set.Iic s) = {E | E j ≤ cumulativeHazard a ρ
        ((fun τ j => if j = ι then 0 else sInf {t | E j ≤ cumulativeHazard a ρ τ j t})^[n]
          (fun _ => ⊤)) j s} := by
      ext E
      exact haz_iff _ _ _ _ hs
    refine h1 ▸ measurableSet_le (measurable_pi_apply j) ?_
    unfold cumulativeHazard
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_const.sub ((ih k).add_const 1)).const_mul _

private theorem meas_epi (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d) :
    Measurable fun E : Fin d → ℝ =>
      (randomEpidemicTime a ρ ι fun j => ENNReal.ofReal (E j)).toReal := by
  have h : Measurable fun (E : Fin d → ℝ) (j : Fin d) => ENNReal.ofReal (E j) :=
    measurable_pi_iff.2 fun j => (measurable_pi_apply j).ennreal_ofReal
  simp only [randomEpidemicTime_eq, Finset.sup_univ_eq_iSup]
  exact ((Measurable.iSup fun j => (meas_times a ρ ι j).comp h).add_const 1).ennreal_toReal

end Epi

section Laws

/-- **Limit laws in a compact set** along an ultrafilter. -/
private theorem limit_law {Ω E : Type*} {mΩ : MeasurableSpace Ω} [PseudoMetricSpace E]
    [T2Space E] [MeasurableSpace E] [BorelSpace E] {C : Set E} (hC : IsCompact C)
    {P : ℝ → Measure Ω} {W : ℝ → Ω → E} {U : Ultrafilter ℝ}
    (hP : ∀ᶠ α in (U : Filter ℝ), IsProbabilityMeasure (P α))
    (hW : ∀ᶠ α in (U : Filter ℝ), Measurable (W α))
    (hWC : ∀ᶠ α in (U : Filter ℝ), ∀ ω, W α ω ∈ C) :
    ∃ Q : Measure E, IsProbabilityMeasure Q ∧ (∀ᵐ x ∂Q, x ∈ C) ∧ ∀ f : E → ℝ, Continuous f →
      Tendsto (fun α => ∫ ω, f (W α ω) ∂(P α)) U (𝓝 (∫ x, f x ∂Q)) := by
  classical
  have hne : Nonempty C := by
    obtain ⟨α, h1, h2⟩ := (hP.and hWC).exists
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure (P α)
    exact ⟨⟨W α ω, h2 ω⟩⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have key : ∀ α, ∃ ν : ProbabilityMeasure C, (IsProbabilityMeasure (P α) ∧ Measurable (W α) ∧
      ∀ ω, W α ω ∈ C) → ∀ f : E → ℝ, Continuous f →
        ∫ ω, f (W α ω) ∂(P α) = ∫ x, f (x : E) ∂(ν : Measure C) := by
    intro α
    by_cases h : IsProbabilityMeasure (P α) ∧ Measurable (W α) ∧ ∀ ω, W α ω ∈ C
    · obtain ⟨h1, h2, h3⟩ := h
      have hm : Measurable fun ω => (⟨W α ω, h3 ω⟩ : C) := h2.subtype_mk
      refine ⟨⟨(P α).map fun ω => ⟨W α ω, h3 ω⟩,
        (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance⟩,
        fun _ f hf => ?_⟩
      exact (integral_map (f := fun x : C => f x) hm.aemeasurable
        (hf.comp continuous_subtype_val).measurable.aestronglyMeasurable).symm
    · exact ⟨⟨Measure.dirac hne.some, inferInstance⟩, fun h' => absurd h' h⟩
  choose ν hν using key
  obtain ⟨ν0, -, hν0⟩ := isCompact_univ.ultrafilter_le_nhds (U.map ν) (by simp)
  have hlim : Tendsto ν U (𝓝 ν0) := hν0
  refine ⟨(ν0 : Measure C).map Subtype.val,
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance, ?_,
    fun f hf => ?_⟩
  · refine (ae_map_iff measurable_subtype_coe.aemeasurable hC.isClosed.measurableSet).2 ?_
    exact ae_of_all _ fun x => x.2
  · rw [integral_map measurable_subtype_coe.aemeasurable hf.measurable.aestronglyMeasurable]
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim)
      (BoundedContinuousFunction.mkOfCompact ⟨fun x : C => f x, hf.comp continuous_subtype_val⟩)
    refine h1.congr' ?_
    filter_upwards [hP, hW, hWC] with α h2 h3 h4
    exact (hν α ⟨h2, h3, h4⟩ f hf).symm

/-- The exponential `e^{-y_j}` as a bounded continuous function on the quadrant. -/
private noncomputable def ee (j : Fin d) : BoundedContinuousFunction (Fin d → ℝ≥0) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => Real.exp (-(y j : ℝ)))
    (by fun_prop) 1 fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by simp)

/-- **Laplace transforms at integer points determine laws on the quadrant.** -/
private theorem laplace_ext {P1 P2 : Measure (Fin d → ℝ)} [IsProbabilityMeasure P1]
    [IsProbabilityMeasure P2] (h1 : ∀ᵐ x ∂P1, ∀ j, 0 ≤ x j) (h2 : ∀ᵐ x ∂P2, ∀ j, 0 ≤ x j)
    (h : ∀ n : Fin d → ℕ, ∫ x, ∏ j, Real.exp (-(n j * x j)) ∂P1 =
      ∫ x, ∏ j, Real.exp (-(n j * x j)) ∂P2) : P1 = P2 := by
  set φ : (Fin d → ℝ) → Fin d → ℝ≥0 := fun x j => (x j).toNNReal with hφ
  set ψ : (Fin d → ℝ≥0) → Fin d → ℝ := fun y j => y j with hψ
  have hφm : Measurable φ := measurable_pi_iff.2 fun j => (measurable_pi_apply j).real_toNNReal
  have hψm : Measurable ψ := measurable_pi_iff.2 fun j => (measurable_pi_apply j).coe_nnreal_real
  have hback : ∀ {R : Measure (Fin d → ℝ)}, (∀ᵐ x ∂R, ∀ j, 0 ≤ x j) → (R.map φ).map ψ = R := by
    intro R hR
    rw [Measure.map_map hψm hφm]
    have : ψ ∘ φ =ᵐ[R] id := hR.mono fun x hx => funext fun j => Real.coe_toNNReal _ (hx j)
    rw [Measure.map_congr this, Measure.map_id]
  have hp1 : IsProbabilityMeasure (P1.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφm.aemeasurable).2 inferInstance
  have hp2 : IsProbabilityMeasure (P2.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφm.aemeasurable).2 inferInstance
  set A : StarSubalgebra ℝ (BoundedContinuousFunction (Fin d → ℝ≥0) ℝ) :=
    { Algebra.adjoin ℝ (Set.range (ee (d := d))) with
      star_mem' := fun {g} hg => by
        have : star g = g := by ext y; simp
        rw [this]; exact hg } with hA
  have hmem : ∀ j, ee j ∈ A := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  suffices h3 : P1.map φ = P2.map φ by rw [← hback h1, ← hback h2, h3]
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) (A := A) ?_ ?_
  · intro x y hxy
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
    refine ⟨ee j, ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ (ee j),
      ⟨ee j, hmem j, rfl⟩, rfl⟩, fun h4 => hj ?_⟩
    have h5 : Real.exp (-(x j : ℝ)) = Real.exp (-(y j : ℝ)) := h4
    exact NNReal.coe_injective (neg_injective (Real.exp_injective h5))
  · have hmon : ∀ g ∈ Submonoid.closure (Set.range (ee (d := d))), ∃ n : Fin d → ℕ,
        ∀ y, g y = ∏ j, Real.exp (-(n j * (y j : ℝ))) := by
      intro g hg
      induction hg using Submonoid.closure_induction with
      | mem g hg =>
        obtain ⟨i, rfl⟩ := hg
        refine ⟨Pi.single i 1, fun y => ?_⟩
        rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
        simp [ee]
      | one => exact ⟨0, fun y => by simp⟩
      | mul g g' _ _ h5 h6 =>
        obtain ⟨n, hn⟩ := h5
        obtain ⟨n', hn'⟩ := h6
        refine ⟨n + n', fun y => ?_⟩
        rw [mul_apply, hn, hn', ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.exp_add]
        congr 1
        simp only [Pi.add_apply]
        push_cast
        ring
    intro g hg
    have hg' : g ∈ Submodule.span ℝ
        (Submonoid.closure (Set.range (ee (d := d))) : Set (BoundedContinuousFunction _ ℝ)) := by
      rw [← Algebra.adjoin_eq_span]; exact hg
    induction hg' using Submodule.span_induction with
    | mem g hg1 =>
      obtain ⟨n, hn⟩ := hmon g hg1
      have h4 : ∀ {R : Measure (Fin d → ℝ)}, (∀ᵐ x ∂R, ∀ j, 0 ≤ x j) →
          ∫ y, g y ∂(R.map φ) = ∫ x, ∏ j, Real.exp (-(n j * x j)) ∂R := by
        intro R hR
        rw [integral_map hφm.aemeasurable g.continuous.measurable.aestronglyMeasurable]
        refine integral_congr_ae (hR.mono fun x hx => ?_)
        simp only [hn, hφ]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Real.coe_toNNReal _ (hx j)]
      rw [h4 h1, h4 h2, h n]
    | zero => simp
    | add g g' hg1 hg2 h5 h6 =>
      have e1 := h5 (by rw [← Algebra.adjoin_eq_span] at hg1; exact hg1)
      have e2 := h6 (by rw [← Algebra.adjoin_eq_span] at hg2; exact hg2)
      simp only [add_apply]
      rw [integral_add (g.integrable _) (g'.integrable _),
        integral_add (g.integrable _) (g'.integrable _), e1, e2]
    | smul r g hg1 h5 =>
      have e1 := h5 (by rw [← Algebra.adjoin_eq_span] at hg1; exact hg1)
      simp only [smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, e1]

/-- Independent exponential clocks. -/
private noncomputable def clk (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => expMeasure 1

private instance instProbExp : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

private instance instProbClk : IsProbabilityMeasure (clk d) := by
  unfold clk
  infer_instance

private theorem exp_pos_ae : ∀ᵐ x ∂(expMeasure 1), 0 < x := by
  have h1 : (expMeasure 1) (Set.Iic 0) = 0 := by
    have h2 := cdf_expMeasure_eq one_pos (0 : ℝ)
    rw [cdf_eq_real] at h2
    simp only [le_refl, ite_true, mul_zero, neg_zero, Real.exp_zero, sub_self] at h2
    exact (measureReal_eq_zero_iff).1 h2
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h1
  simpa using hx

private theorem clk_pos : ∀ᵐ x ∂(clk d), ∀ j, 0 < x j := by
  refine ae_all_iff.2 fun j => ?_
  unfold clk
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin d => expMeasure 1) j).ae exp_pos_ae

private theorem exp_laplace {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (-(t * x)) ∂(expMeasure 1) = 1 / (1 + t) := by
  unfold expMeasure gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF 1 1)
    (measurable_gammaPDFReal 1 1).ennreal_ofReal
    (ae_of_all _ fun x => by unfold gammaPDF; exact ENNReal.ofReal_lt_top)]
  have h1 : (fun x => (gammaPDF 1 1 x).toReal • Real.exp (-(t * x))) =
      (Set.Ici (0 : ℝ)).indicator fun x => Real.exp (-(1 + t) * x) := by
    funext x
    unfold gammaPDF
    rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos one_pos x)]
    unfold gammaPDFReal
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, Set.indicator_of_mem (Set.mem_Ici.2 hx)]
      simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul,
        smul_eq_mul]
      rw [← Real.exp_add]
      congr 1
      ring
    · rw [ite_eq_right hx, Set.indicator_of_notMem (by simpa using hx)]
      simp
  rw [h1, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (by linarith)]
  simp only [mul_zero, Real.exp_zero]
  rw [neg_div_neg_eq]

private theorem clk_laplace {t : Fin d → ℝ} (ht : ∀ j, 0 ≤ t j) :
    ∫ x, ∏ j, Real.exp (-(t j * x j)) ∂(clk d) = ∏ j, 1 / (1 + t j) := by
  unfold clk
  rw [integral_fintype_prod_eq_prod (f := fun j (x : ℝ) => Real.exp (-(t j * x)))]
  exact Finset.prod_congr rfl fun j _ => exp_laplace (ht j)

/-- **Completed clocks are independent exponential variables.** -/
private theorem clk_law {S : Type*} {mS : MeasurableSpace S} {Q : Measure S}
    [IsProbabilityMeasure Q] {H m : S → Fin d → ℝ} (hHm : Measurable H) (hmm : Measurable m)
    (hH0 : ∀ᵐ s ∂Q, ∀ j, 0 ≤ H s j) (hm01 : ∀ᵐ s ∂Q, ∀ j, m s j = 0 ∨ m s j = 1)
    (h : ∀ θ : Fin d → ℝ, (∀ j, 0 ≤ θ j) →
      ∫ s, ∏ j, ((1 + θ j * m s j) * Real.exp (-(θ j * H s j))) ∂Q = 1) :
    (Q.prod (clk d)).map (fun p j => H p.1 j + (1 - m p.1 j) * p.2 j) = clk d := by
  have hF : Measurable fun (p : S × (Fin d → ℝ)) j => H p.1 j + (1 - m p.1 j) * p.2 j := by
    refine measurable_pi_iff.2 fun j => ?_
    exact ((measurable_pi_apply j).comp (hHm.comp measurable_fst)).add
      ((measurable_const.sub ((measurable_pi_apply j).comp (hmm.comp measurable_fst))).mul
        ((measurable_pi_apply j).comp measurable_snd))
  have hp : IsProbabilityMeasure ((Q.prod (clk d)).map
      fun p j => H p.1 j + (1 - m p.1 j) * p.2 j) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hnn : ∀ᵐ p ∂(Q.prod (clk d)), ∀ j, 0 ≤ H p.1 j + (1 - m p.1 j) * p.2 j := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hH0,
      Measure.quasiMeasurePreserving_fst.ae hm01,
      Measure.quasiMeasurePreserving_snd.ae clk_pos] with p h1 h2 h3 j
    have h4 := h1 j
    have h5 := h3 j
    rcases h2 j with h6 | h6 <;> rw [h6] <;> nlinarith
  refine laplace_ext ?_ (clk_pos.mono fun x hx j => (hx j).le) fun n => ?_
  · refine (ae_map_iff hF.aemeasurable ?_).2 hnn
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j)
  have hG : Measurable fun x : Fin d → ℝ => ∏ j, Real.exp (-((n j : ℝ) * x j)) :=
    Finset.measurable_prod _ fun j _ => Real.measurable_exp.comp
      ((measurable_pi_apply j).const_mul _).neg
  rw [integral_map hF.aemeasurable hG.aestronglyMeasurable,
    clk_laplace fun j => Nat.cast_nonneg (n j)]
  have hint : Integrable (fun p : S × (Fin d → ℝ) =>
      ∏ j, Real.exp (-((n j : ℝ) * (H p.1 j + (1 - m p.1 j) * p.2 j)))) (Q.prod (clk d)) := by
    refine Integrable.of_bound (hG.comp hF).aestronglyMeasurable 1 (hnn.mono fun p h1 => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)]
    refine Finset.prod_le_one₀ (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) (h1 j)))
  rw [integral_prod _ hint]
  have h1 : ∀ᵐ s ∂Q, ∫ e, ∏ j, Real.exp (-((n j : ℝ) * (H s j + (1 - m s j) * e j))) ∂(clk d) =
      (∏ j, ((1 + n j * m s j) * Real.exp (-(n j * H s j)))) * ∏ j, 1 / (1 + (n j : ℝ)) := by
    filter_upwards [hm01] with s hs
    have h2 : (fun e : Fin d → ℝ => ∏ j, Real.exp (-((n j : ℝ) * (H s j + (1 - m s j) * e j)))) =
        fun e => (∏ j, Real.exp (-(n j * H s j))) *
          ∏ j, Real.exp (-(n j * (1 - m s j) * e j)) := by
      funext e
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2, integral_const_mul, clk_laplace, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have h3 : (0 : ℝ) < 1 + n j := by positivity
      rcases hs j with h4 | h4 <;> rw [h4]
      · simp
      · simp only [sub_self, mul_zero, add_zero, div_one, mul_one]
        field_simp
    · intro j
      rcases hs j with h4 | h4 <;> rw [h4] <;> simp
  rw [integral_congr_ae h1, integral_mul_const, h _ fun j => Nat.cast_nonneg (n j), one_mul]

end Laws

/-- Products of numbers in `[0, 1]` are at most `1`. -/
private theorem mul_le1 {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_of_le_one_left hy0 hx).trans hy

/-- The hyperbolic cotangent in the form used by the conditioned drift. -/
private noncomputable def cth (u : ℝ) : ℝ :=
  (Real.exp (2 * u) + 1) / (Real.exp (2 * u) - 1)

private theorem expm_pos {u : ℝ} (hu : 0 < u) : 0 < Real.exp (2 * u) - 1 := by
  have := Real.add_one_lt_exp (x := 2 * u) (by positivity)
  linarith

private theorem one_le_cth {u : ℝ} (hu : 0 < u) : 1 ≤ cth u := by
  unfold cth
  rw [le_div_iff₀ (expm_pos hu)]
  linarith

private theorem mul_cth_le {u : ℝ} (hu : 0 < u) : u * cth u ≤ u + 1 := by
  unfold cth
  rw [← mul_div_assoc, div_le_iff₀ (expm_pos hu)]
  have := Real.add_one_le_exp (2 * u)
  nlinarith

private theorem one_le_mul_cth {u : ℝ} (hu : 0 < u) : 1 ≤ u * cth u := by
  unfold cth
  rw [← mul_div_assoc, le_div_iff₀ (expm_pos hu)]
  have hmono : MonotoneOn (fun u : ℝ => u * (Real.exp (2 * u) + 1) - (Real.exp (2 * u) - 1))
      (Set.Ici 0) := by
    have hd : ∀ x : ℝ, HasDerivAt
        (fun u : ℝ => u * (Real.exp (2 * u) + 1) - (Real.exp (2 * u) - 1))
        ((2 * x - 1) * Real.exp (2 * x) + 1) x := by
      intro x
      have h1 : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (Real.exp (2 * x) * 2) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).exp
      have h2 := ((hasDerivAt_id x).mul (h1.add_const 1)).sub (h1.sub_const 1)
      refine h2.congr_deriv ?_
      simp only [id]
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd x).deriv]
      have h1 := Real.add_one_le_exp (-(2 * x))
      have h2 : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by
        rw [← Real.exp_add]; simp
      have h3 := Real.exp_pos (2 * x)
      nlinarith
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu.le) hu.le
  simp only [mul_zero, Real.exp_zero] at this
  linarith

private theorem cth_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ cth u := by
  rcases hu.eq_or_lt with h | h
  · subst h
    simp [cth]
  · exact zero_le_one.trans (one_le_cth h)

/-- Constants bounding the weights below and the total backward rates above. -/
private structure Cst (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (c B : ℝ) : Prop where
  c_pos : 0 < c
  c_le : ∀ i, c ≤ ρ i
  B_one : 1 ≤ B
  B_sum : ∀ i, ∑ j ∈ Finset.univ.erase i, b i j ≤ B
  nonneg : ∀ i j, i ≠ j → 0 ≤ b i j
  sum_rho : ∑ i, ρ i = 1
  bal : ∀ j, ∑ i, ρ i * b i j = ρ j * ∑ k, b j k

private theorem exists_cst {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} (hm : IsMigrationModel b ρ)
    (ι : Fin d) : ∃ c B, Cst b ρ c B := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨ι, Finset.mem_univ ι⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ ρ hne
  refine ⟨ρ i0, 1 + ∑ i, ∑ j ∈ Finset.univ.erase i, b i j, hm.rho_pos i0,
    fun i => hi0 i (Finset.mem_univ i), ?_, ?_, hm.nonneg, hm.sum_rho, hm.balance⟩
  all_goals
    have h0 : ∀ i, 0 ≤ ∑ j ∈ Finset.univ.erase i, b i j := fun i =>
      Finset.sum_nonneg fun j hj => hm.nonneg i j (Finset.ne_of_mem_erase hj).symm
  · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h0 i]
  · intro i
    have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => h0 i) (Finset.mem_univ i)
    linarith

/-- The migration term `∑_j b(i, j) (x_j - x_i)`. -/
private noncomputable def mg (b : Fin d → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j, b i j * (x j - x i)

/-- The weighted heterozygosity `∑_i ρ_i x_i (1 - x_i)`. -/
private noncomputable def het (ρ x : Fin d → ℝ) : ℝ :=
  ∑ i, ρ i * (x i * (1 - x i))

private theorem conditionedDrift_eq (α μ : ℝ) (b : Fin d → Fin d → ℝ) (ρ x : Fin d → ℝ)
    (i : Fin d) : conditionedDrift α μ b ρ x i =
      α * cth (α * weightedFreq ρ x) * (x i * (1 - x i)) + μ * mg b x i := by
  unfold conditionedDrift cth mg
  rw [← mul_assoc 2 α]
  ring

section Cube

variable {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} {c B : ℝ} {x : Fin d → ℝ}

private theorem mg_eq (b : Fin d → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    mg b x i = ∑ j ∈ Finset.univ.erase i, b i j * (x j - x i) := by
  unfold mg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp

private theorem mg_eq_sub (b : Fin d → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    mg b x i = ∑ j ∈ Finset.univ.erase i, b i j * x j -
      (∑ j ∈ Finset.univ.erase i, b i j) * x i := by
  rw [mg_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem Cst.B_pos (h : Cst b ρ c B) : 0 < B := lt_of_lt_of_le one_pos h.B_one

private theorem Cst.rho_pos (h : Cst b ρ c B) (i : Fin d) : 0 < ρ i :=
  h.c_pos.trans_le (h.c_le i)

private theorem Cst.rho_le_one (h : Cst b ρ c B) (i : Fin d) : ρ i ≤ 1 := by
  rw [← h.sum_rho]
  exact Finset.single_le_sum (fun j _ => (h.rho_pos j).le) (Finset.mem_univ i)

private theorem Cst.c_one (h : Cst b ρ c B) (i : Fin d) : c ≤ 1 := (h.c_le i).trans (h.rho_le_one i)

private theorem Cst.mg_ge_edge (h : Cst b ρ c B) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1)
    {i k : Fin d} (hki : k ≠ i) : b i k * x k - B * x i ≤ mg b x i := by
  rw [mg_eq_sub]
  have h1 : b i k * x k ≤ ∑ j ∈ Finset.univ.erase i, b i j * x j :=
    Finset.single_le_sum (f := fun j => b i j * x j)
      (fun j hj => mul_nonneg (h.nonneg i j
      (Finset.ne_of_mem_erase hj).symm) (hx.1 j))
      (Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩)
  have h2 := mul_le_mul_of_nonneg_right (h.B_sum i) (hx.1 i)
  linarith

private theorem Cst.mg_ge (h : Cst b ρ c B) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (i : Fin d) : - (B * x i) ≤ mg b x i := by
  rw [mg_eq_sub]
  have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase i, b i j * x j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (h.nonneg i j
      (Finset.ne_of_mem_erase hj).symm) (hx.1 j)
  have h2 := mul_le_mul_of_nonneg_right (h.B_sum i) (hx.1 i)
  linarith

private theorem Cst.mg_le (h : Cst b ρ c B) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (i : Fin d) : mg b x i ≤ B := by
  rw [mg_eq]
  refine (Finset.sum_le_sum fun j hj => ?_).trans (h.B_sum i)
  have h1 := h.nonneg i j (Finset.ne_of_mem_erase hj).symm
  have h2 : x j ≤ 1 := hx.2 j
  have h3 : 0 ≤ x i := hx.1 i
  nlinarith

private theorem Cst.sum_mg (h : Cst b ρ c B) (x : Fin d → ℝ) : ∑ i, ρ i * mg b x i = 0 :=
  sum_rho_mul_migration h.bal x

private theorem Cst.freq_nonneg (h : Cst b ρ c B) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    0 ≤ weightedFreq ρ x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hx.1 i) (h.rho_pos i).le

private theorem Cst.freq_le_one (h : Cst b ρ c B) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    weightedFreq ρ x ≤ 1 := by
  rw [← h.sum_rho]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : x i ≤ 1 := hx.2 i
  nlinarith [h.rho_pos i]

private theorem Cst.mul_le_freq (h : Cst b ρ c B) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (i : Fin d) : c * x i ≤ weightedFreq ρ x := by
  have h1 : x i * ρ i ≤ weightedFreq ρ x :=
    Finset.single_le_sum (f := fun j => x j * ρ j)
      (fun j _ => mul_nonneg (hx.1 j) (h.rho_pos j).le) (Finset.mem_univ i)
  have h2 := mul_le_mul_of_nonneg_left (h.c_le i) (hx.1 i)
  linarith

private theorem Cst.freq_pos (h : Cst b ρ c B) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (h0 : x ≠ 0) : 0 < weightedFreq ρ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have h1 : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hi)
  exact (mul_pos h.c_pos h1).trans_le (h.mul_le_freq hx i)

private theorem Cst.het_nonneg (h : Cst b ρ c B) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    0 ≤ het ρ x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h.rho_pos i).le
    (mul_nonneg (hx.1 i) (sub_nonneg.2 (hx.2 i)))

private theorem het_eq (ρ x : Fin d → ℝ) :
    het ρ x = weightedFreq ρ x - ∑ i, ρ i * (x i * x i) := by
  unfold het weightedFreq
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem Cst.le_het (h : Cst b ρ c B) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    weightedFreq ρ x * (1 - weightedFreq ρ x / c) ≤ het ρ x := by
  rw [het_eq]
  have h1 : ∑ i, ρ i * (x i * x i) ≤ ∑ i, (x i * ρ i) * (weightedFreq ρ x / c) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 : x i ≤ weightedFreq ρ x / c := by
      rw [le_div_iff₀ h.c_pos, mul_comm]
      exact h.mul_le_freq hx i
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hx.1 i) (h.rho_pos i).le)
    linarith
  rw [← Finset.sum_mul] at h1
  have h4 : ∑ i, x i * ρ i = weightedFreq ρ x := rfl
  rw [h4] at h1
  linarith

private theorem Cst.het_le (h : Cst b ρ c B) :
    het ρ x ≤ weightedFreq ρ x * (1 - weightedFreq ρ x) := by
  rw [het_eq]
  have h1 : 0 ≤ ∑ i, ρ i * (x i - weightedFreq ρ x) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h.rho_pos i).le (sq_nonneg _)
  have h2 : ∑ i, ρ i * (x i - weightedFreq ρ x) ^ 2 = ∑ i, ρ i * (x i * x i) -
      2 * weightedFreq ρ x * ∑ i, x i * ρ i + weightedFreq ρ x ^ 2 * ∑ i, ρ i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : ∑ i, x i * ρ i = weightedFreq ρ x := rfl
  rw [h.sum_rho, h4] at h2
  nlinarith

private theorem Cst.freq_compl (h : Cst b ρ c B) (x : Fin d → ℝ) :
    weightedFreq ρ (1 - x) = 1 - weightedFreq ρ x := by
  unfold weightedFreq
  rw [← h.sum_rho, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

private theorem het_compl (ρ x : Fin d → ℝ) : het ρ (1 - x) = het ρ x :=
  Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply, Pi.one_apply]; ring

private theorem compl_mem (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    1 - x ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
  ⟨sub_nonneg.2 hx.2, sub_le_self _ hx.1⟩

private theorem Cst.le_het' (h : Cst b ρ c B) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    (1 - weightedFreq ρ x) * (1 - (1 - weightedFreq ρ x) / c) ≤ het ρ x := by
  have := h.le_het (compl_mem hx)
  rwa [h.freq_compl, het_compl] at this

private theorem Cst.mul_le_compl (h : Cst b ρ c B) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (i : Fin d) : c * (1 - x i) ≤ 1 - weightedFreq ρ x := by
  have := h.mul_le_freq (compl_mem hx) i
  rwa [h.freq_compl] at this

private theorem Cst.freq_eq_one_iff (h : Cst b ρ c B) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    weightedFreq ρ x = 1 ↔ x = 1 := by
  constructor
  · intro h1
    funext i
    have h2 := h.mul_le_compl hx i
    have h3 : x i ≤ 1 := hx.2 i
    have h4 := h.c_pos
    rw [h1, sub_self] at h2
    have : 1 - x i ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    simp only [Pi.one_apply]
    linarith
  · rintro rfl
    simp [weightedFreq, h.sum_rho]

private theorem Cst.sum_drift (h : Cst b ρ c B) (α μ : ℝ) (x : Fin d → ℝ) :
    ∑ i, ρ i * conditionedDrift α μ b ρ x i = α * cth (α * weightedFreq ρ x) * het ρ x := by
  have h1 : ∀ i, ρ i * conditionedDrift α μ b ρ x i =
      α * cth (α * weightedFreq ρ x) * (ρ i * (x i * (1 - x i))) + μ * (ρ i * mg b x i) := by
    intro i
    rw [conditionedDrift_eq]
    ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h.sum_mg, mul_zero, add_zero]
  rfl

/-- Selection is at least as strong as without conditioning. -/
private theorem Cst.drift_ge (h : Cst b ρ c B) {α μ : ℝ} (hα : 0 < α)
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (h0 : x ≠ 0) (i : Fin d) :
    α * (x i * (1 - x i)) + μ * mg b x i ≤ conditionedDrift α μ b ρ x i := by
  rw [conditionedDrift_eq]
  have h1 := one_le_cth (mul_pos hα (h.freq_pos hx h0))
  have h2 : 0 ≤ x i * (1 - x i) := mul_nonneg (hx.1 i) (sub_nonneg.2 (hx.2 i))
  have h3 : α * 1 ≤ α * cth (α * weightedFreq ρ x) := mul_le_mul_of_nonneg_left h1 hα.le
  nlinarith

/-- Conditioning adds at most a bounded drift. -/
private theorem Cst.drift_le (h : Cst b ρ c B) {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ)
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (h0 : x ≠ 0) (i : Fin d) :
    conditionedDrift α μ b ρ x i ≤ α * x i + (1 / c + μ * B) := by
  rw [conditionedDrift_eq]
  have hs := h.freq_pos hx h0
  have h1 := mul_cth_le (mul_pos hα hs)
  have h2 := h.mg_le hx i
  have h3 := h.mul_le_freq hx i
  have h4 := mul_le_mul_of_nonneg_left h2 hμ
  have hc := h.c_pos
  have hxi : 0 ≤ x i := hx.1 i
  have hxi1 : x i ≤ 1 := hx.2 i
  have hcth := cth_nonneg (mul_pos hα hs).le
  have h5 : α * cth (α * weightedFreq ρ x) * (x i * (1 - x i)) ≤
      α * cth (α * weightedFreq ρ x) * x i := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hα.le hcth)
    nlinarith
  have h6 : α * cth (α * weightedFreq ρ x) * x i ≤ α * x i + 1 / c := by
    have h7 : α * cth (α * weightedFreq ρ x) ≤ α + 1 / weightedFreq ρ x := by
      rw [← sub_nonneg]
      have h8 : α + 1 / weightedFreq ρ x - α * cth (α * weightedFreq ρ x) =
        (α * weightedFreq ρ x + 1 - α * weightedFreq ρ x * cth (α * weightedFreq ρ x)) /
          weightedFreq ρ x := by
        field_simp
      rw [h8]
      exact div_nonneg (by linarith) hs.le
    have h9 : 1 / weightedFreq ρ x * x i ≤ 1 / c := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hs hc]
      linarith
    have := mul_le_mul_of_nonneg_right h7 hxi
    linarith
  linarith

end Cube

section Generator

variable {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} {c B α μ : ℝ}

/-- The generator of the conditioned system (2.5). -/
private noncomputable def gen (α μ : ℝ) (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  wfGenerator (conditionedDrift α μ b ρ) ρ f x

private theorem continuous_pd {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin d) :
    Continuous (partialDeriv f i) := by
  rw [MetaMathlibExt.partialDeriv_eq_fderiv_apply_of_differentiable f i
    (hf.differentiable two_ne_zero)]
  exact (hf.continuous_fderiv two_ne_zero).clm_apply continuous_const

private theorem continuous_pd2 {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin d) :
    Continuous (partialDeriv (partialDeriv f i) i) := by
  have h : partialDeriv (partialDeriv f i) i = fun x =>
      fderiv ℝ (fderiv ℝ f) x (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) :=
    funext fun x => MetaMathlibExt.partialDeriv_partialDeriv_eq_fderiv_fderiv f i i x hf
  rw [h]
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const

private theorem continuous_freq (ρ : Fin d → ℝ) : Continuous (weightedFreq ρ) := by
  unfold weightedFreq
  fun_prop

private theorem continuous_mg (b : Fin d → Fin d → ℝ) (i : Fin d) :
    Continuous fun x => mg b x i := by
  unfold mg
  fun_prop

private theorem measurable_cth : Measurable cth := by
  unfold cth
  fun_prop

private theorem measurable_cdrift (α μ : ℝ) (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (i : Fin d) :
    Measurable fun x => conditionedDrift α μ b ρ x i := by
  simp only [conditionedDrift_eq]
  have h1 := (measurable_cth.comp ((continuous_freq ρ).measurable.const_mul α))
  have h2 := (continuous_mg b i).measurable
  have h3 : Measurable fun x : Fin d → ℝ => x i * (1 - x i) := by fun_prop
  exact ((h1.const_mul α).mul h3).add (h2.const_mul μ)

private theorem Cst.abs_drift_le (h : Cst b ρ c B) (hα : 0 < α) (hμ : 0 ≤ μ) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (i : Fin d) :
    |conditionedDrift α μ b ρ x i| ≤ α + (1 / c + μ * B) := by
  have hc : 0 ≤ 1 / c := by have := h.c_pos; positivity
  have hB := mul_nonneg hμ h.B_pos.le
  by_cases h0 : x = 0
  · subst h0
    have : conditionedDrift α μ b ρ 0 i = 0 := by simp [conditionedDrift]
    rw [this, abs_zero]
    positivity
  · have h1 := h.drift_le hα hμ hx h0 i
    have h2 := h.drift_ge (μ := μ) hα hx h0 i
    have h3 := mul_le_mul_of_nonneg_left (h.mg_ge hx i) hμ
    have h4 : 0 ≤ x i := hx.1 i
    have h5 : x i ≤ 1 := hx.2 i
    have h6 : 0 ≤ α * (x i * (1 - x i)) := by
      have := sub_nonneg.2 h5
      positivity
    have h7 : B * x i ≤ B := by nlinarith [h.B_pos]
    have h8 := mul_le_mul_of_nonneg_left h7 hμ
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith

private theorem measurable_gen {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Measurable (gen α μ b ρ f) := by
  unfold gen wfGenerator
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 := measurable_cdrift α μ b ρ i
  have h2 := (continuous_pd hf i).measurable
  have h3 := (continuous_pd2 hf i).measurable
  have h4 : Measurable fun x : Fin d → ℝ => x i * (1 - x i) / (2 * ρ i) := by fun_prop
  exact (h1.mul h2).add (h4.mul h3)

private theorem Cst.gen_bdd (h : Cst b ρ c B) (hα : 0 < α) (hμ : 0 ≤ μ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) :
    ∃ G, 0 ≤ G ∧ ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |gen α μ b ρ f x| ≤ G := by
  have hK : IsCompact (Set.Icc (0 : Fin d → ℝ) 1) := isCompact_Icc
  have h1 : ∀ i, ∃ C, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |partialDeriv f i x| ≤ C := fun i =>
    hK.exists_bound_of_continuousOn (continuous_pd hf i).continuousOn
  have h2 : ∀ i, ∃ C, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |x i * (1 - x i) / (2 * ρ i) * partialDeriv (partialDeriv f i) i x| ≤ C := fun i =>
    hK.exists_bound_of_continuousOn
      ((by fun_prop : Continuous fun x : Fin d → ℝ => x i * (1 - x i) / (2 * ρ i)).mul
        (continuous_pd2 hf i)).continuousOn
  choose C1 hC1 using h1
  choose C2 hC2 using h2
  have hbd : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |gen α μ b ρ f x| ≤
      ∑ i, ((α + (1 / c + μ * B)) * C1 i + C2 i) := by
    intro x hx
    unfold gen wfGenerator
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (abs_add_le _ _).trans (add_le_add ?_ (hC2 i x hx))
    rw [abs_mul]
    exact mul_le_mul (h.abs_drift_le hα hμ hx i) (hC1 i x hx) (abs_nonneg _)
      ((abs_nonneg _).trans (h.abs_drift_le hα hμ hx i))
  exact ⟨_, (abs_nonneg _).trans (hbd 0 ⟨le_rfl, fun _ => zero_le_one⟩), hbd⟩

private theorem Cst.gen_continuousAt (h : Cst b ρ c B) (hα : 0 < α) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {x : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (h0 : x ≠ 0) :
    ContinuousAt (gen α μ b ρ f) x := by
  have hs := expm_pos (mul_pos hα (h.freq_pos hx h0))
  have hcf := continuous_freq ρ
  have hcth : ContinuousAt (fun x => cth (α * weightedFreq ρ x)) x := by
    unfold cth
    refine ContinuousAt.div ?_ ?_ hs.ne'
    · exact Continuous.continuousAt (by fun_prop)
    · exact Continuous.continuousAt (by fun_prop)
  unfold gen wfGenerator
  refine tendsto_finsetSum _ fun i _ => ?_
  have h1 : ContinuousAt (fun x => conditionedDrift α μ b ρ x i) x := by
    simp only [conditionedDrift_eq]
    have h2 := (continuous_mg b i).continuousAt (x := x)
    have h3 : ContinuousAt (fun x : Fin d → ℝ => x i * (1 - x i)) x :=
      Continuous.continuousAt (by fun_prop)
    exact ((hcth.const_mul α).mul h3).add (h2.const_mul μ)
  have h4 : ContinuousAt (fun x : Fin d → ℝ => x i * (1 - x i) / (2 * ρ i)) x :=
    Continuous.continuousAt (by fun_prop)
  exact (h1.mul (continuous_pd hf i).continuousAt).add (h4.mul (continuous_pd2 hf i).continuousAt)

end Generator

section Path

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → Fin d → ℝ}

/-- `X` solves the martingale problem of the conditioned system (2.5). -/
private abbrev Sol (α μ : ℝ) (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (X : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  IsDiffusionSolution (conditionedDrift α μ b ρ) ρ ℱ P X

private theorem Sol.mem (hX : Sol α μ b ρ ℱ P X) (t : ℝ≥0) (ω : Ω) :
    X t ω ∈ Set.Icc (0 : Fin d → ℝ) 1 := hX.1 t ω

private theorem Sol.path (hX : Sol α μ b ρ ℱ P X) (ω : Ω) :
    Continuous fun r : ℝ => X r.toNNReal ω :=
  (hX.2.1 ω).comp continuous_real_toNNReal

private theorem Sol.sm (hX : Sol α μ b ρ ℱ P X) (t : ℝ≥0) : StronglyMeasurable (X t) :=
  (hX.2.2.1 t).mono (ℱ.le t)

private theorem Sol.gen_ii (hX : Sol α μ b ρ ℱ P X) (h : Cst b ρ c B) (hα : 0 < α) (hμ : 0 ≤ μ)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (ω : Ω) (s t : ℝ) :
    IntervalIntegrable (fun r : ℝ => gen α μ b ρ f (X r.toNNReal ω)) volume s t := by
  obtain ⟨G, -, hG⟩ := h.gen_bdd hα hμ hf
  have hmeas : Measurable fun r : ℝ => gen α μ b ρ f (X r.toNNReal ω) :=
    (measurable_gen hf).comp (hX.path ω).measurable
  exact (intervalIntegrable_const (c := G)).mono_fun hmeas.aestronglyMeasurable
    (ae_of_all _ fun r => by
      simp only [Real.norm_eq_abs]
      exact (hG _ (hX.mem _ ω)).trans (le_abs_self G))

/-- Weighted increments of a test function along a solution. -/
private theorem Sol.wincr [IsProbabilityMeasure P] (hX : Sol α μ b ρ ℱ P X) (h : Cst b ρ c B)
    (hα : 0 < α) (hμ : 0 ≤ μ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {s t : ℝ≥0}
    (hst : s ≤ t) {Z : Ω → ℝ} (hZ : StronglyMeasurable[ℱ s] Z) {C : ℝ} (hZC : ∀ ω, |Z ω| ≤ C) :
    ∫ ω, Z ω * (f (X t ω) - f (X s ω)) ∂P =
      ∫ ω, Z ω * (∫ r in (s : ℝ)..t, gen α μ b ρ f (X r.toNNReal ω)) ∂P := by
  have hM := hX.2.2.2 f hf
  set M : ℝ≥0 → Ω → ℝ := fun t ω => f (X t ω) - f (X 0 ω) -
    ∫ r in (0 : ℝ)..(t : ℝ), wfGenerator (conditionedDrift α μ b ρ) ρ f (X r.toNNReal ω) with hMdef
  have hZm : AEStronglyMeasurable Z P := (hZ.mono (ℱ.le s)).aestronglyMeasurable
  have hZM : ∀ u, Integrable (Z * M u) P := fun u =>
    (hM.integrable u).bdd_mul hZm (ae_of_all _ hZC)
  have h1 : ∫ ω, (Z * M t) ω ∂P = ∫ ω, (Z * M s) ω ∂P := by
    rw [← integral_condExp (ℱ.le s)]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hZ (hZM t) (hM.integrable t),
      hM.condExp_ae_eq hst] with ω h1 h2
    rw [h1, Pi.mul_apply, Pi.mul_apply, h2]
  have h2 : ∀ ω, Z ω * (f (X t ω) - f (X s ω)) = ((Z * M t) ω - (Z * M s) ω) +
      Z ω * ∫ r in (s : ℝ)..t, gen α μ b ρ f (X r.toNNReal ω) := by
    intro ω
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hX.gen_ii h hα hμ hf ω 0 s)
      (hX.gen_ii h hα hμ hf ω s t)
    simp only [Pi.mul_apply, hMdef]
    unfold gen at h3 ⊢
    rw [← h3]
    ring
  have hfb : ∃ F, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |f x| ≤ F :=
    isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨F, hF⟩ := hfb
  have hint : ∀ u, Integrable (fun ω => f (X u ω)) P := fun u =>
    Integrable.of_bound (hf.continuous.comp_stronglyMeasurable (hX.sm u)).aestronglyMeasurable F
      (ae_of_all _ fun ω => hF _ (hX.mem u ω))
  have h4 : Integrable (fun ω => Z ω * (f (X t ω) - f (X s ω))) P :=
    ((hint t).sub (hint s)).bdd_mul hZm (ae_of_all _ hZC)
  have h5 : Integrable (fun ω => (Z * M t) ω - (Z * M s) ω) P := (hZM t).sub (hZM s)
  have h6 : Integrable (fun ω => Z ω * ∫ r in (s : ℝ)..t, gen α μ b ρ f (X r.toNNReal ω)) P := by
    refine (h4.sub h5).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    rw [h2 ω]
    ring
  rw [integral_congr_ae (ae_of_all _ h2), integral_add h5 h6, integral_sub (hZM t) (hZM s), h1,
    sub_self, zero_add]

end Path

section Evolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → Fin d → ℝ}

/-- Time integrals along a solution are adapted. -/
private theorem Sol.int_sm (hX : Sol α μ b ρ ℱ P X) {g : (Fin d → ℝ) → ℝ} (hg : Measurable g)
    {t0 r : ℝ} (hr : t0 ≤ r) :
    StronglyMeasurable[ℱ r.toNNReal] fun ω => ∫ u in t0..r, g (X u.toNNReal ω) := by
  have h1 : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ r.toNNReal)]
      (Function.uncurry fun (u : ℝ) (ω : Ω) => X (min u r).toNNReal ω) := by
    refine @stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable Ω (Fin d → ℝ) ℝ
      _ _ _ _ _ _ _ (ℱ r.toNNReal) (fun u ω => X (min u r).toNNReal ω) ?_ ?_
    · exact fun ω => (hX.path ω).comp (continuous_id.min continuous_const)
    · exact fun u => (hX.2.2.1 _).mono (ℱ.mono (Real.toNNReal_le_toNNReal (min_le_right _ _)))
  have h2 : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ r.toNNReal)]
      (Function.uncurry fun (u : ℝ) (ω : Ω) => g (X (min u r).toNNReal ω)) :=
    (hg.comp h1.measurable).stronglyMeasurable
  have h3 := @MeasureTheory.StronglyMeasurable.integral_prod_left ℝ Ω ℝ _ (ℱ r.toNNReal)
    (volume.restrict (Set.Ioc t0 r)) _ _ _ _ h2
  have h4 : (fun ω => ∫ u in t0..r, g (X u.toNNReal ω)) =
      fun ω => ∫ u in Set.Ioc t0 r, g (X (min u r).toNNReal ω) := by
    funext ω
    rw [intervalIntegral.integral_of_le hr]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    simp only [min_eq_left hu.2]
  rw [h4]
  exact h3

/-- Exponential killing at rate `h` along a path. -/
private noncomputable def kl (h : (Fin d → ℝ) → ℝ) (X : ℝ≥0 → Ω → Fin d → ℝ) (t0 r : ℝ)
    (ω : Ω) : ℝ :=
  Real.exp (-∫ u in t0..r, h (X u.toNNReal ω))

private theorem kl_pos (h : (Fin d → ℝ) → ℝ) (X : ℝ≥0 → Ω → Fin d → ℝ) (t0 r : ℝ) (ω : Ω) :
    0 < kl h X t0 r ω :=
  Real.exp_pos _

private theorem kl_zero (X : ℝ≥0 → Ω → Fin d → ℝ) (t0 r : ℝ) (ω : Ω) :
    kl (fun _ => 0) X t0 r ω = 1 := by
  simp [kl]

private theorem mvt_time {F Ft : ℝ → (Fin d → ℝ) → ℝ}
    (hFt : ∀ t x, HasDerivAt (fun t => F t x) (Ft t x) t) {r r' : ℝ} (h : r < r')
    (z : Fin d → ℝ) : ∃ ξ ∈ Set.Ioo r r', F r' z - F r z = (r' - r) * Ft ξ z := by
  obtain ⟨ξ, hξ, h1⟩ := exists_hasDerivAt_eq_slope (fun t => F t z) (fun t => Ft t z) h
    (fun t _ => (hFt t z).continuousAt.continuousWithinAt) (fun t _ => hFt t z)
  refine ⟨ξ, hξ, ?_⟩
  rw [h1]
  field_simp [(sub_pos.2 h).ne']

private theorem det_slope {F Ft : ℝ → (Fin d → ℝ) → ℝ}
    (hFc : Continuous (Function.uncurry F))
    (hFt : ∀ t x, HasDerivAt (fun t => F t x) (Ft t x) t)
    (hFtc : Continuous (Function.uncurry Ft)) {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    {y : ℝ → Fin d → ℝ} (hy : Continuous y) (t0 r : ℝ) :
    Tendsto (fun r' => (r' - r)⁻¹ * (Real.exp (-∫ u in t0..r', h (y u)) * F r' (y r') -
      Real.exp (-∫ u in t0..r, h (y u)) * F r (y r'))) (𝓝[>] r)
      (𝓝 (Real.exp (-∫ u in t0..r, h (y u)) * (Ft r (y r) - h (y r) * F r (y r)))) := by
  set A : ℝ → ℝ := fun s => ∫ u in t0..s, h (y u) with hA
  have hAd : HasDerivAt A (h (y r)) r :=
    ((hh.comp hy).integral_hasStrictDerivAt t0 r).hasDerivAt
  have hAe : HasDerivAt (fun s => Real.exp (-A s)) (Real.exp (-A r) * -h (y r)) r := hAd.neg.exp
  have hS2 : Tendsto (fun r' => (r' - r)⁻¹ * (Real.exp (-A r') - Real.exp (-A r))) (𝓝[>] r)
      (𝓝 (Real.exp (-A r) * -h (y r))) := by
    have := (hasDerivAt_iff_tendsto_slope.1 hAe).mono_left
      (nhdsWithin_mono r fun z hz => Set.mem_compl_singleton_iff.2 (Set.mem_Ioi.1 hz).ne')
    simpa [slope_fun_def] using this
  have hyr : Tendsto y (𝓝[>] r) (𝓝 (y r)) := (hy.tendsto r).mono_left nhdsWithin_le_nhds
  have hS1 : Tendsto (fun r' => (r' - r)⁻¹ * (F r' (y r') - F r (y r'))) (𝓝[>] r)
      (𝓝 (Ft r (y r))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhds.1 (hFtc.tendsto (r, y r)) ε hε
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at h1
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := h1
    obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff.1 hpa
    have h2 : ∀ᶠ r' in 𝓝[>] r, r' < r + δ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [h2, hyr.eventually hpb, self_mem_nhdsWithin] with r' h3 h4 (h5 : r < r')
    obtain ⟨ξ, hξ, h6⟩ := mvt_time hFt h5 (y r')
    rw [h6, inv_mul_cancel_left₀ (sub_pos.2 h5).ne']
    refine hab (hδa ?_) h4
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hξ.1)]
    linarith [hξ.2]
  have hF0 : Tendsto (fun r' => F r (y r')) (𝓝[>] r) (𝓝 (F r (y r))) := by
    have : Continuous fun z => F r z := hFc.comp (by fun_prop : Continuous fun z => (r, z))
    exact (this.tendsto _).comp hyr
  have hE0 : Tendsto (fun r' => Real.exp (-A r')) (𝓝[>] r) (𝓝 (Real.exp (-A r))) :=
    (hAe.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have := (hE0.mul hS1).add (hS2.mul hF0)
  refine (this.congr fun r' => ?_).trans_eq ?_
  · ring
  · congr 1
    ring

private theorem exp_neg_sub_le {a a' : ℝ} (h0 : 0 ≤ a) (h : a ≤ a') :
    |Real.exp (-a') - Real.exp (-a)| ≤ a' - a := by
  have h1 : Real.exp (-a') ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonpos (by linarith)]
  have h2 := Real.add_one_le_exp (-(a' - a))
  have h3 : Real.exp (-a') = Real.exp (-a) * Real.exp (-(a' - a)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 := Real.exp_pos (-a)
  rw [h3]
  nlinarith

/-- **Right derivative of a killed expectation.** -/
private theorem Sol.rderiv [IsProbabilityMeasure P] (hX : Sol α μ b ρ ℱ P X) (hc : Cst b ρ c B)
    (hα : 0 < α) (hμ : 0 ≤ μ) {F Ft : ℝ → (Fin d → ℝ) → ℝ} (hF : ∀ t, ContDiff ℝ 2 (F t))
    (hFc : Continuous (Function.uncurry F))
    (hFt : ∀ t x, HasDerivAt (fun t => F t x) (Ft t x) t)
    (hFtc : Continuous (Function.uncurry Ft)) {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (hh0 : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ h x) {t0 : ℝ} (ht0 : 0 ≤ t0) {Z : Ω → ℝ}
    (hZ : StronglyMeasurable[ℱ t0.toNNReal] Z) {C : ℝ} (hZC : ∀ ω, |Z ω| ≤ C) {r : ℝ}
    (hr : t0 ≤ r) (hne : ∀ᵐ ω ∂P, X r.toNNReal ω ≠ 0) :
    HasDerivWithinAt (fun r => ∫ ω, Z ω * (kl h X t0 r ω * F r (X r.toNNReal ω)) ∂P)
      (∫ ω, Z ω * (kl h X t0 r ω * (Ft r (X r.toNNReal ω) + gen α μ b ρ (F r) (X r.toNNReal ω) -
        h (X r.toNNReal ω) * F r (X r.toNNReal ω))) ∂P) (Set.Ici r) r := by
  have hr0 : 0 ≤ r := ht0.trans hr
  have hK : IsCompact (Set.Icc (0 : Fin d → ℝ) 1) := isCompact_Icc
  obtain ⟨G, hG0, hG⟩ := hc.gen_bdd hα hμ (hF r)
  obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
  have hFr : Continuous (F r) := (hF r).continuous
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hFr.continuousOn
  obtain ⟨M1, hM1⟩ := ((isCompact_Icc (a := r) (b := r + 1)).prod hK).exists_bound_of_continuousOn
    hFtc.continuousOn
  have h01 : (0 : Fin d → ℝ) ∈ Set.Icc (0 : Fin d → ℝ) 1 := ⟨le_rfl, fun _ => zero_le_one⟩
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 h01)
  have hM00 : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0 h01)
  have hC0 : 0 ≤ C := by
    have : Nonempty Ω := P.nonempty_of_neZero
    exact (abs_nonneg _).trans (hZC (Classical.arbitrary Ω))
  have hii : ∀ ω s t, IntervalIntegrable (fun u : ℝ => h (X u.toNNReal ω)) volume s t :=
    fun ω s t => (hh.comp (hX.path ω)).intervalIntegrable s t
  have hA0 : ∀ ω s, t0 ≤ s → 0 ≤ ∫ u in t0..s, h (X u.toNNReal ω) := fun ω s hs =>
    intervalIntegral.integral_nonneg hs fun u _ => hh0 _ (hX.mem _ ω)
  have hkl1 : ∀ ω s, t0 ≤ s → kl h X t0 s ω ≤ 1 := fun ω s hs =>
    Real.exp_le_one_iff.2 (by linarith [hA0 ω s hs])
  have hklm : ∀ s, t0 ≤ s → StronglyMeasurable[ℱ s.toNNReal] (kl h X t0 s) := fun s hs =>
    (Real.continuous_exp.comp continuous_neg).comp_stronglyMeasurable
      (hX.int_sm hh.measurable hs)
  have hZm : StronglyMeasurable Z := hZ.mono (ℱ.le _)
  have hklm' : ∀ s, t0 ≤ s → StronglyMeasurable (kl h X t0 s) := fun s hs =>
    (hklm s hs).mono (ℱ.le _)
  set W : Ω → ℝ := fun ω => Z ω * kl h X t0 r ω with hW
  have hWm : StronglyMeasurable[ℱ r.toNNReal] W :=
    (hZ.mono (ℱ.mono (Real.toNNReal_le_toNNReal hr))).mul (hklm r hr)
  have hWC : ∀ ω, |W ω| ≤ C := fun ω => by
    simp only [hW]
    rw [abs_mul, abs_of_pos (kl_pos h X t0 r ω)]
    calc |Z ω| * kl h X t0 r ω ≤ C * 1 :=
          mul_le_mul (hZC ω) (hkl1 ω r hr) (kl_pos _ _ _ _ _).le hC0
      _ = C := mul_one C
  set q : ℝ → Ω → ℝ := fun r' ω => kl h X t0 r' ω * F r' (X r'.toNNReal ω) -
    kl h X t0 r ω * F r (X r'.toNNReal ω) with hq
  have hqb : ∀ r', r < r' → r' ≤ r + 1 → ∀ ω, |q r' ω| ≤ (r' - r) * (M1 + H * M0) := by
    intro r' h1 h2 ω
    have hd := sub_pos.2 h1
    obtain ⟨ξ, hξ, h3⟩ := mvt_time hFt h1 (X r'.toNNReal ω)
    have h4 : q r' ω = kl h X t0 r' ω * (F r' (X r'.toNNReal ω) - F r (X r'.toNNReal ω)) +
        (kl h X t0 r' ω - kl h X t0 r ω) * F r (X r'.toNNReal ω) := by
      simp only [hq]; ring
    have h5 : |F r' (X r'.toNNReal ω) - F r (X r'.toNNReal ω)| ≤ (r' - r) * M1 := by
      rw [h3, abs_mul, abs_of_pos hd]
      exact mul_le_mul_of_nonneg_left
        (hM1 (ξ, X r'.toNNReal ω) ⟨⟨hξ.1.le, by linarith [hξ.2]⟩, hX.mem _ ω⟩) hd.le
    have h6 : |kl h X t0 r' ω - kl h X t0 r ω| ≤ (r' - r) * H := by
      have h7 := intervalIntegral.integral_add_adjacent_intervals (hii ω t0 r) (hii ω r r')
      have h8 : 0 ≤ ∫ u in r..r', h (X u.toNNReal ω) :=
        intervalIntegral.integral_nonneg h1.le fun u _ => hh0 _ (hX.mem _ ω)
      have h9 : ∫ u in r..r', h (X u.toNNReal ω) ≤ (r' - r) * H := by
        have := intervalIntegral.integral_mono_on h1.le (hii ω r r')
          (intervalIntegrable_const (c := H)) fun u _ =>
            (le_abs_self _).trans (hH _ (hX.mem u.toNNReal ω))
        simpa using this
      refine (exp_neg_sub_le (hA0 ω r hr) (by linarith)).trans ?_
      linarith
    rw [h4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (kl_pos h X t0 r' ω)]
    have h10 := mul_le_mul (hkl1 ω r' (hr.trans h1.le)) h5 (abs_nonneg _) zero_le_one
    have h11 := mul_le_mul h6 (hM0 _ (hX.mem r'.toNNReal ω)) (norm_nonneg _)
      (mul_nonneg hd.le hH0)
    rw [Real.norm_eq_abs] at h11
    nlinarith
  have hqm : ∀ r', r < r' → StronglyMeasurable (q r') := fun r' h1 =>
    ((hklm' r' (hr.trans h1.le)).mul ((hF r').continuous.comp_stronglyMeasurable (hX.sm _))).sub
      ((hklm' r hr).mul (hFr.comp_stronglyMeasurable (hX.sm _)))
  have hbi : ∀ s, t0 ≤ s → ∀ f : (Fin d → ℝ) → ℝ, Continuous f → ∀ u : ℝ≥0,
      Integrable (fun ω => Z ω * (kl h X t0 s ω * f (X u ω))) P := by
    intro s hs f hf u
    obtain ⟨Mf, hMf⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound ((hZm.mul ((hklm' s hs).mul
      (hf.comp_stronglyMeasurable (hX.sm u)))).aestronglyMeasurable) (C * (1 * Mf))
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (kl_pos h X t0 s ω)]
    exact mul_le_mul (hZC ω) (mul_le_mul (hkl1 ω s hs) (hMf _ (hX.mem u ω)) (abs_nonneg _)
      zero_le_one) (mul_nonneg (kl_pos _ _ _ _ _).le (abs_nonneg _)) hC0
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)]
  have hslope : ∀ r', r < r' → slope
      (fun r => ∫ ω, Z ω * (kl h X t0 r ω * F r (X r.toNNReal ω)) ∂P) r r' =
      ∫ ω, (W ω * ((r' - r)⁻¹ * ∫ u in r..r', gen α μ b ρ (F r) (X u.toNNReal ω)) +
        Z ω * ((r' - r)⁻¹ * q r' ω)) ∂P := by
    intro r' h1
    have hrr' : r.toNNReal ≤ r'.toNNReal := Real.toNNReal_le_toNNReal h1.le
    have h2 := hX.wincr hc hα hμ (hF r) hrr' hWm hWC
    rw [Real.coe_toNNReal r hr0, Real.coe_toNNReal r' (hr0.trans h1.le)] at h2
    have hI1 : Integrable (fun ω => W ω * ∫ u in r..r', gen α μ b ρ (F r) (X u.toNNReal ω)) P := by
      refine Integrable.of_bound (((hWm.mono (ℱ.le _)).mul
        ((hX.int_sm (measurable_gen (hF r)) h1.le).mono (ℱ.le _))).aestronglyMeasurable)
        (C * (G * (r' - r))) (ae_of_all _ fun ω => ?_)
      rw [norm_mul]
      refine mul_le_mul (hWC ω) ?_ (norm_nonneg _) hC0
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := r')
        (f := fun u => gen α μ b ρ (F r) (X u.toNNReal ω)) (C := G)
        fun u _ => hG _ (hX.mem _ ω)
      rwa [abs_of_pos (sub_pos.2 h1)] at this
    have hI2 : Integrable (fun ω => Z ω * q r' ω) P := by
      refine Integrable.of_bound ((hZm.mul (hqm r' h1)).aestronglyMeasurable)
        (|Z (Classical.choice P.nonempty_of_neZero)| + C * (|M0| +
          |Classical.choose (hK.exists_bound_of_continuousOn (hF r').continuous.continuousOn)|))
        (ae_of_all _ fun ω => ?_)
      have h3 := Classical.choose_spec
        (hK.exists_bound_of_continuousOn (hF r').continuous.continuousOn)
      set M' := Classical.choose (hK.exists_bound_of_continuousOn (hF r').continuous.continuousOn)
      rw [norm_mul]
      have h4 : ‖q r' ω‖ ≤ |M0| + |M'| := by
        simp only [hq]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (kl_pos h X t0 r' ω).le,
          Real.norm_of_nonneg (kl_pos h X t0 r ω).le]
        have h5 := mul_le_mul (hkl1 ω r' (hr.trans h1.le)) ((h3 _ (hX.mem r'.toNNReal ω)).trans
          (le_abs_self M')) (norm_nonneg _) zero_le_one
        have h6 := mul_le_mul (hkl1 ω r hr) ((hM0 _ (hX.mem r'.toNNReal ω)).trans
          (le_abs_self M0)) (norm_nonneg _) zero_le_one
        linarith
      have h7 := mul_le_mul (hZC ω) h4 (norm_nonneg _) hC0
      rw [← Real.norm_eq_abs] at h7
      linarith [abs_nonneg (Z (Classical.choice P.nonempty_of_neZero))]
    have h3 : (∫ ω, Z ω * (kl h X t0 r' ω * F r' (X r'.toNNReal ω)) ∂P) -
        ∫ ω, Z ω * (kl h X t0 r ω * F r (X r.toNNReal ω)) ∂P =
        (∫ ω, W ω * (∫ u in r..r', gen α μ b ρ (F r) (X u.toNNReal ω)) ∂P) +
          ∫ ω, Z ω * q r' ω ∂P := by
      rw [← h2, ← integral_sub (hbi r' (hr.trans h1.le) _ (hF r').continuous _)
        (hbi r hr _ hFr _), ← integral_add _ hI2]
      · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [hq, hW]
        ring
      · refine ((hbi r hr _ hFr r'.toNNReal).sub (hbi r hr _ hFr r.toNNReal)).congr
          (ae_of_all _ fun ω => ?_)
        simp only [Pi.sub_apply, hW]
        ring
    rw [slope_def_field, h3, div_eq_inv_mul, mul_add, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI1.const_mul _) (hI2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    ring
  refine Tendsto.congr' (f₁ := fun r' => ∫ ω, (W ω * ((r' - r)⁻¹ *
      ∫ u in r..r', gen α μ b ρ (F r) (X u.toNNReal ω)) + Z ω * ((r' - r)⁻¹ * q r' ω)) ∂P)
    (by filter_upwards [self_mem_nhdsWithin] with r' h1 using (hslope r' h1).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => C * G + C * (M1 + H * M0)) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with r' (h1 : r < r')
    exact (((hWm.mono (ℱ.le _)).mul (((hX.int_sm (measurable_gen (hF r)) h1.le).mono
      (ℱ.le _)).const_mul _)).add (hZm.mul ((hqm r' h1).const_mul _))).aestronglyMeasurable
  · have h2 : ∀ᶠ r' in 𝓝[>] r, r' < r + 1 := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, h2] with r' (h1 : r < r') h2
    refine ae_of_all _ fun ω => ?_
    have hd := sub_pos.2 h1
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul (hWC ω) ?_ (norm_nonneg _) hC0
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := r')
        (f := fun u => gen α μ b ρ (F r) (X u.toNNReal ω)) (C := G)
        fun u _ => hG _ (hX.mem _ ω)
      rw [abs_of_pos hd] at this
      rw [norm_mul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_le_iff₀ hd]
      linarith
    · rw [norm_mul]
      refine mul_le_mul (hZC ω) ?_ (norm_nonneg _) hC0
      rw [norm_mul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_le_iff₀ hd]
      exact hqb r' h1 h2.le ω
  · filter_upwards [hne] with ω hω
    have h1 : Tendsto (fun r' => (r' - r)⁻¹ *
        ∫ u in r..r', gen α μ b ρ (F r) (X u.toNNReal ω)) (𝓝[>] r)
        (𝓝 (gen α μ b ρ (F r) (X r.toNNReal ω))) := by
      have h2 : HasDerivWithinAt (fun s => ∫ u in r..s, gen α μ b ρ (F r) (X u.toNNReal ω))
          (gen α μ b ρ (F r) (X r.toNNReal ω)) (Set.Ici r) r := by
        refine intervalIntegral.integral_hasDerivWithinAt_right
          (IntervalIntegrable.refl) (t := Set.Ioi r) ?_ ?_
        · exact ((measurable_gen (hF r)).comp
            (hX.path ω).measurable).stronglyMeasurable.stronglyMeasurableAtFilter
        · exact (ContinuousAt.comp (f := fun u : ℝ => X u.toNNReal ω)
            (hc.gen_continuousAt hα (hF r) (hX.mem _ ω) hω)
            (hX.path ω).continuousAt).continuousWithinAt
      have h3 := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1 h2.Ioi_of_Ici
      refine h3.congr fun r' => ?_
      simp [slope_def_field, div_eq_inv_mul]
    have h4 := det_slope hFc hFt hFtc hh (hX.path ω) t0 r
    refine ((h1.const_mul (W ω)).add (h4.const_mul (Z ω))).trans_eq ?_
    congr 1
    simp only [hW, kl]
    ring

end Evolution

section Comparison

/-- A time-dependent test function with its time derivative. -/
private structure TF (F Ft : ℝ → (Fin d → ℝ) → ℝ) : Prop where
  smooth : ∀ t, ContDiff ℝ 2 (F t)
  cont : Continuous (Function.uncurry F)
  deriv : ∀ t x, HasDerivAt (fun t => F t x) (Ft t x) t
  deriv_cont : Continuous (Function.uncurry Ft)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → Fin d → ℝ}

private theorem cube_bdd {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨M, (norm_nonneg _).trans (hM 0 ⟨le_rfl, fun _ => zero_le_one⟩), hM⟩

private theorem Sol.kl_le_one (hX : Sol α μ b ρ ℱ P X) {h : (Fin d → ℝ) → ℝ}
    (hh0 : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ h x) {t0 s : ℝ} (hs : t0 ≤ s) (ω : Ω) :
    kl h X t0 s ω ≤ 1 := by
  have : 0 ≤ ∫ u in t0..s, h (X u.toNNReal ω) :=
    intervalIntegral.integral_nonneg hs fun u _ => hh0 _ (hX.mem _ ω)
  exact Real.exp_le_one_iff.2 (by linarith)

private theorem Sol.kl_sm (hX : Sol α μ b ρ ℱ P X) {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    {t0 s : ℝ} (hs : t0 ≤ s) : StronglyMeasurable (kl h X t0 s) :=
  (Real.continuous_exp.comp continuous_neg).comp_stronglyMeasurable
    ((hX.int_sm hh.measurable hs).mono (ℱ.le _))

/-- Integrability of a bounded measurable function of the state, with weight and killing. -/
private theorem Sol.int_kl [IsProbabilityMeasure P] (hX : Sol α μ b ρ ℱ P X)
    {h : (Fin d → ℝ) → ℝ} (hh : Continuous h) (hh0 : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ h x)
    {t0 s : ℝ} (hs : t0 ≤ s) {Z : Ω → ℝ} (hZ : StronglyMeasurable Z) {C : ℝ}
    (hZC : ∀ ω, |Z ω| ≤ C) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |f x| ≤ M) (u : ℝ≥0) :
    Integrable (fun ω => Z ω * (kl h X t0 s ω * f (X u ω))) P := by
  refine Integrable.of_bound ((hZ.mul ((hX.kl_sm hh hs).mul
    (hf.comp (hX.sm u).measurable).stronglyMeasurable)).aestronglyMeasurable) (C * (1 * M))
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (kl_pos h X t0 s ω)]
  exact mul_le_mul (hZC ω) (mul_le_mul (hX.kl_le_one hh0 hs ω) (hM _ (hX.mem u ω)) (abs_nonneg _)
    zero_le_one) (mul_nonneg (kl_pos _ _ _ _ _).le (abs_nonneg _)) ((abs_nonneg _).trans (hZC ω))

private theorem Sol.int [IsProbabilityMeasure P] (hX : Sol α μ b ρ ℱ P X) {Z : Ω → ℝ}
    (hZ : StronglyMeasurable Z) {C : ℝ} (hZC : ∀ ω, |Z ω| ≤ C) {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (u : ℝ≥0) : Integrable (fun ω => Z ω * f (X u ω)) P := by
  obtain ⟨M, -, hM⟩ := cube_bdd hf
  have := hX.int_kl continuous_const (h := fun _ => 0) (fun _ _ => le_rfl) (le_refl (0 : ℝ)) hZ hZC
    hf.measurable hM u
  simpa only [kl_zero, one_mul] using this

private theorem Sol.phi_cont [IsProbabilityMeasure P] (hX : Sol α μ b ρ ℱ P X)
    {F : ℝ → (Fin d → ℝ) → ℝ} (hFc : Continuous (Function.uncurry F))
    {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (hh0 : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ h x) {t0 : ℝ} {Z : Ω → ℝ}
    (hZ : StronglyMeasurable Z) {C : ℝ} (hZC : ∀ ω, |Z ω| ≤ C) (t1 : ℝ) :
    ContinuousOn (fun r => ∫ ω, Z ω * (kl h X t0 r ω * F r (X r.toNNReal ω)) ∂P)
      (Set.Icc t0 t1) := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t0) (b := t1)).prod
    (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1))).exists_bound_of_continuousOn hFc.continuousOn
  refine continuousOn_of_dominated (bound := fun _ => C * (1 * M)) ?_ ?_ (integrable_const _) ?_
  · intro r hr
    have hf : Continuous (F r) := hFc.comp (by fun_prop : Continuous fun z => (r, z))
    exact (hZ.mul ((hX.kl_sm hh hr.1).mul
      (hf.comp_stronglyMeasurable (hX.sm _)))).aestronglyMeasurable
  · intro r hr
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (kl_pos h X t0 r ω)]
    exact mul_le_mul (hZC ω) (mul_le_mul (hX.kl_le_one hh0 hr.1 ω)
      (hM (r, X r.toNNReal ω) ⟨hr, hX.mem _ ω⟩) (abs_nonneg _) zero_le_one)
      (mul_nonneg (kl_pos _ _ _ _ _).le (abs_nonneg _)) ((abs_nonneg _).trans (hZC ω))
  · refine ae_of_all _ fun ω => Continuous.continuousOn ?_
    have h1 : Continuous fun r => ∫ u in t0..r, h (X u.toNNReal ω) :=
      intervalIntegral.continuous_primitive
        (fun s t => (hh.comp (hX.path ω)).intervalIntegrable s t) t0
    have h2 : Continuous fun r => F r (X r.toNNReal ω) :=
      hFc.comp (continuous_id.prodMk (hX.path ω))
    exact continuous_const.mul ((Real.continuous_exp.comp h1.neg).mul h2)

private theorem continuous_gronwall (K ε : ℝ) :
    Continuous fun p : ℝ × ℝ => gronwallBound p.1 K ε p.2 := by
  unfold gronwallBound
  split_ifs
  · fun_prop
  · fun_prop

/-- **Comparison for killed expectations.** -/
private theorem Sol.evolve_kill [IsProbabilityMeasure P] (hX : Sol α μ b ρ ℱ P X)
    (hc : Cst b ρ c B) (hα : 0 < α) (hμ : 0 ≤ μ)
    (hne : ∀ r : ℝ, 0 < r → ∀ᵐ ω ∂P, X r.toNNReal ω ≠ 0) {F Ft : ℝ → (Fin d → ℝ) → ℝ}
    (hF : TF F Ft) {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (hh0 : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ h x) {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (h01 : t0 ≤ t1)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[ℱ t0.toNNReal] Z) (hZ0 : ∀ ω, 0 ≤ Z ω) {C : ℝ}
    (hZC : ∀ ω, Z ω ≤ C) {K e : ℝ} {g : ℝ → (Fin d → ℝ) → ℝ} (hg : ∀ r, Continuous (g r))
    (hle : ∀ r ∈ Set.Ico t0 t1, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, x ≠ 0 →
      Ft r x + gen α μ b ρ (F r) x - h x * F r x ≤ K * F r x + g r x)
    (hge : ∀ r ∈ Set.Ioo t0 t1, ∫ ω, Z ω * (kl h X t0 r ω * g r (X r.toNNReal ω)) ∂P ≤ e) :
    ∫ ω, Z ω * (kl h X t0 t1 ω * F t1 (X t1.toNNReal ω)) ∂P ≤
      gronwallBound (∫ ω, Z ω * F t0 (X t0.toNNReal ω) ∂P) K e (t1 - t0) := by
  have hZC' : ∀ ω, |Z ω| ≤ C := fun ω => by rw [abs_of_nonneg (hZ0 ω)]; exact hZC ω
  have hZm : StronglyMeasurable Z := hZ.mono (ℱ.le _)
  set φ : ℝ → ℝ := fun r => ∫ ω, Z ω * (kl h X t0 r ω * F r (X r.toNNReal ω)) ∂P with hφ
  have hφ0 : φ t0 = ∫ ω, Z ω * F t0 (X t0.toNNReal ω) ∂P := by
    simp [hφ, kl]
  rw [← hφ0]
  rcases h01.eq_or_lt with h1 | h1
  · subst h1
    rw [sub_self, gronwallBound_x0]
  have hcont := hX.phi_cont (t0 := t0) hF.cont hh hh0 hZm hZC' t1
  have key : ∀ s ∈ Set.Ioo t0 t1, φ t1 ≤ gronwallBound (φ s) K e (t1 - s) := by
    intro s hs
    refine le_gronwallBound_of_liminf_deriv_right_le (f' := fun r =>
      ∫ ω, Z ω * (kl h X t0 r ω * (Ft r (X r.toNNReal ω) + gen α μ b ρ (F r) (X r.toNNReal ω) -
        h (X r.toNNReal ω) * F r (X r.toNNReal ω))) ∂P)
      (hcont.mono (Set.Icc_subset_Icc_left hs.1.le)) ?_ le_rfl ?_ t1 ⟨hs.2.le, le_rfl⟩
    · intro r hr v hv
      have hd := hX.rderiv hc hα hμ hF.smooth hF.cont hF.deriv hF.deriv_cont hh hh0 ht0 hZ hZC'
        (hs.1.le.trans hr.1) (hne r (lt_of_le_of_lt ht0 (hs.1.trans_le hr.1)))
      refine (hd.liminf_right_slope_le hv).mono fun z hz => ?_
      rwa [slope_def_field, div_eq_inv_mul] at hz
    · intro r hr
      have hr0 : t0 ≤ r := hs.1.le.trans hr.1
      have hr1 : t0 < r := hs.1.trans_le hr.1
      have hFr : Continuous (F r) := (hF.smooth r).continuous
      have hFtr : Continuous (Ft r) :=
        hF.deriv_cont.comp (by fun_prop : Continuous fun z => (r, z))
      obtain ⟨M1, hM10, hM1⟩ := cube_bdd hFtr
      obtain ⟨M2, hM20, hM2⟩ := hc.gen_bdd hα hμ (hF.smooth r)
      obtain ⟨M3, hM30, hM3⟩ := cube_bdd (hh.mul hFr)
      obtain ⟨M4, hM40, hM4⟩ := cube_bdd ((continuous_const (y := K)).mul hFr)
      obtain ⟨M5, hM50, hM5⟩ := cube_bdd (hg r)
      have i1 : Integrable (fun ω => Z ω * (kl h X t0 r ω * (Ft r (X r.toNNReal ω) +
          gen α μ b ρ (F r) (X r.toNNReal ω) - h (X r.toNNReal ω) * F r (X r.toNNReal ω)))) P :=
        hX.int_kl hh hh0 hr0 hZm hZC' (f := fun x => Ft r x + gen α μ b ρ (F r) x - h x * F r x)
          ((hFtr.measurable.add (measurable_gen (hF.smooth r))).sub (hh.mul hFr).measurable)
          (M := M1 + M2 + M3) (fun x hx => (abs_sub _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add (hM1 x hx) (hM2 x hx))) (hM3 x hx))) _
      have i2 : Integrable (fun ω => Z ω * (kl h X t0 r ω * (K * F r (X r.toNNReal ω)))) P :=
        hX.int_kl hh hh0 hr0 hZm hZC' ((continuous_const (y := K)).mul hFr).measurable
          hM4 r.toNNReal
      have i3 := hX.int_kl hh hh0 hr0 hZm hZC' (hg r).measurable hM5 r.toNNReal
      calc _ ≤ ∫ ω, (Z ω * (kl h X t0 r ω * (K * F r (X r.toNNReal ω))) +
              Z ω * (kl h X t0 r ω * g r (X r.toNNReal ω))) ∂P := by
            refine integral_mono_ae i1 (i2.add i3) ?_
            filter_upwards [hne r (lt_of_le_of_lt ht0 hr1)] with ω hω
            have h2 := hle r ⟨hr0, hr.2⟩ _ (hX.mem r.toNNReal ω) hω
            have h3 := mul_le_mul_of_nonneg_left h2
              (mul_nonneg (hZ0 ω) (kl_pos h X t0 r ω).le)
            linarith
        _ = K * φ r + ∫ ω, Z ω * (kl h X t0 r ω * g r (X r.toNNReal ω)) ∂P := by
            rw [integral_add i2 i3, hφ, ← integral_const_mul]
            congr 1
            exact integral_congr_ae (ae_of_all _ fun ω => by ring)
        _ ≤ K * φ r + e := by linarith [hge r ⟨hr1, hr.2⟩]
  have hlim : Tendsto (fun s => gronwallBound (φ s) K e (t1 - s)) (𝓝[>] t0)
      (𝓝 (gronwallBound (φ t0) K e (t1 - t0))) := by
    have h2 : Tendsto φ (𝓝[>] t0) (𝓝 (φ t0)) := by
      have := hcont t0 ⟨le_rfl, h1.le⟩
      refine (this.mono_left ?_ : Tendsto φ (𝓝[>] t0) (𝓝 (φ t0)))
      rw [← nhdsWithin_Ioo_eq_nhdsGT h1]
      exact nhdsWithin_mono _ Set.Ioo_subset_Icc_self
    have h3 : Tendsto (fun s : ℝ => t1 - s) (𝓝[>] t0) (𝓝 (t1 - t0)) :=
      ((continuous_const.sub continuous_id).tendsto t0).mono_left nhdsWithin_le_nhds
    exact ((continuous_gronwall K e).tendsto (φ t0, t1 - t0)).comp (h2.prodMk_nhds h3)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT h1] with s hs using key s hs

/-- **Comparison for expectations.** -/
private theorem Sol.evolve [IsProbabilityMeasure P] (hX : Sol α μ b ρ ℱ P X)
    (hc : Cst b ρ c B) (hα : 0 < α) (hμ : 0 ≤ μ)
    (hne : ∀ r : ℝ, 0 < r → ∀ᵐ ω ∂P, X r.toNNReal ω ≠ 0) {F Ft : ℝ → (Fin d → ℝ) → ℝ}
    (hF : TF F Ft) {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (h01 : t0 ≤ t1)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[ℱ t0.toNNReal] Z) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZC : ∀ ω, Z ω ≤ 1) (K : ℝ) {e : ℝ} {g : ℝ → (Fin d → ℝ) → ℝ} (hg : ∀ r, Continuous (g r))
    (hle : ∀ r ∈ Set.Ico t0 t1, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, x ≠ 0 →
      Ft r x + gen α μ b ρ (F r) x ≤ K * F r x + g r x)
    (hge : ∀ r ∈ Set.Ioo t0 t1, ∫ ω, Z ω * g r (X r.toNNReal ω) ∂P ≤ e) :
    ∫ ω, Z ω * F t1 (X t1.toNNReal ω) ∂P ≤
      gronwallBound (∫ ω, Z ω * F t0 (X t0.toNNReal ω) ∂P) K e (t1 - t0) := by
  have := hX.evolve_kill hc hα hμ hne hF (h := fun _ => 0) continuous_const (fun _ _ => le_rfl)
    ht0 h01 hZ hZ0 hZC (K := K) (e := e) hg
    (fun r hr x hx h0 => by simpa using hle r hr x hx h0)
    (fun r hr => by simpa only [kl_zero, one_mul] using hge r hr)
  simpa only [kl_zero, one_mul] using this

private theorem gronwall_neg {δ k e s : ℝ} (hk : 0 < k) (he : 0 ≤ e) :
    gronwallBound δ (-k) e s ≤ Real.exp (-(k * s)) * δ + e / k := by
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.2 hk.ne')]
  have h1 : e / -k * (Real.exp (-k * s) - 1) = e / k - e / k * Real.exp (-k * s) := by
    rw [div_neg]; ring
  have h2 : 0 ≤ e / k * Real.exp (-k * s) := by positivity
  have h3 : -(k * s) = -k * s := by ring
  change δ * Real.exp (-k * s) + e / -k * (Real.exp (-k * s) - 1) ≤ _
  rw [h1, h3]
  linarith

private theorem gronwall_pos {δ k e s : ℝ} (hk : 0 < k) (he : 0 ≤ e) :
    gronwallBound δ k e s ≤ Real.exp (k * s) * (δ + e / k) := by
  rw [gronwallBound_of_K_ne_0 hk.ne']
  have h2 : 0 ≤ e / k := by positivity
  change δ * Real.exp (k * s) + e / k * (Real.exp (k * s) - 1) ≤ _
  linarith

end Comparison

section Tests

variable {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} {α μ : ℝ}

/-- Exponential of an affine function. -/
private noncomputable def lexp (a : ℝ) (l : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.exp (-(a + ∑ i, l i * x i))

private theorem lexp_pos (a : ℝ) (l x : Fin d → ℝ) : 0 < lexp a l x := Real.exp_pos _

private theorem sum_line (l x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    ∑ j, l j * (x + t • Pi.single i (1 : ℝ) : Fin d → ℝ) j = ∑ j, l j * x j + t * l i := by
  have h : ∀ j, l j * (x + t • Pi.single i (1 : ℝ) : Fin d → ℝ) j =
      l j * x j + if j = i then t * l i else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp; ring
    · simp [hj]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem pd_of {f : (Fin d → ℝ) → ℝ} {i : Fin d} {x : Fin d → ℝ} {v : ℝ}
    (h : HasDerivAt (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ))) v 0) : partialDeriv f i x = v :=
  h.deriv

private theorem pd_lexp (a : ℝ) (l : Fin d → ℝ) (i : Fin d) :
    partialDeriv (lexp a l) i = fun x => -l i * lexp a l x := by
  funext x
  refine pd_of ?_
  simp only [lexp, sum_line]
  have h1 : HasDerivAt (fun t : ℝ => -(a + (∑ j, l j * x j + t * l i))) (-l i) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (l i)).const_add (∑ j, l j * x j)).const_add a
    exact this.neg.congr_deriv (by simp)
  refine h1.exp.congr_deriv ?_
  simp only [zero_mul, add_zero]
  ring

private theorem pd_const_mul (k : ℝ) (f : (Fin d → ℝ) → ℝ) (i : Fin d) :
    partialDeriv (fun x => k * f x) i = fun x => k * partialDeriv f i x := by
  funext x
  rw [MetaMathlibExt.partialDeriv_spec, MetaMathlibExt.partialDeriv_spec, deriv_const_mul_field]

private theorem smooth_lexp (a : ℝ) (l : Fin d → ℝ) : ContDiff ℝ 2 (lexp a l) := by
  unfold lexp
  fun_prop

private theorem gen_lexp (a : ℝ) (l x : Fin d → ℝ) :
    gen α μ b ρ (lexp a l) x = lexp a l x * ∑ i, (-(l i * conditionedDrift α μ b ρ x i) +
      l i ^ 2 * (x i * (1 - x i)) / (2 * ρ i)) := by
  unfold gen wfGenerator
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_lexp, pd_const_mul, pd_lexp]
  ring

private theorem TF.lexp {a a' : ℝ → ℝ} {l l' : ℝ → Fin d → ℝ} (ha : ∀ t, HasDerivAt a (a' t) t)
    (hl : ∀ t i, HasDerivAt (fun t => l t i) (l' t i) t) (ha' : Continuous a')
    (hl' : ∀ i, Continuous fun t => l' t i) :
    TF (fun t x => lexp (a t) (l t) x)
      (fun t x => -(a' t + ∑ i, l' t i * x i) * lexp (a t) (l t) x) := by
  have hac : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  have hlc : ∀ i, Continuous fun t => l t i := fun i =>
    continuous_iff_continuousAt.2 fun t => (hl t i).continuousAt
  have hc : Continuous (Function.uncurry fun t x => StructuredSweepFixationWanted.lexp
      (a t) (l t) x) := by
    unfold StructuredSweepFixationWanted.lexp Function.uncurry
    refine Real.continuous_exp.comp (Continuous.neg ((hac.comp continuous_fst).add
      (continuous_finsetSum _ fun i _ => ?_)))
    exact ((hlc i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  refine ⟨fun t => smooth_lexp _ _, hc, ?_, ?_⟩
  · intro t x
    have h1 : HasDerivAt (fun t => -(a t + ∑ i, l t i * x i)) (-(a' t + ∑ i, l' t i * x i)) t :=
      ((ha t).add (HasDerivAt.fun_sum fun i _ => (hl t i).mul_const (x i))).neg
    refine h1.exp.congr_deriv ?_
    unfold StructuredSweepFixationWanted.lexp
    ring
  · refine Continuous.mul (Continuous.neg ((ha'.comp continuous_fst).add
      (continuous_finsetSum _ fun i _ => ?_))) hc
    exact ((hl' i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

/-- A linear function of the frequencies. -/
private noncomputable def lin (w x : Fin d → ℝ) : ℝ := ∑ i, w i * x i

private theorem smooth_lin (w : Fin d → ℝ) : ContDiff ℝ 2 (lin w) := by
  unfold lin
  fun_prop

private theorem pd_lin (w : Fin d → ℝ) (i : Fin d) : partialDeriv (lin w) i = fun _ => w i := by
  funext x
  refine pd_of ?_
  simp only [lin, sum_line]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (∑ j, w j * x j)

private theorem pd_const (k : ℝ) (i : Fin d) :
    partialDeriv (fun _ : Fin d → ℝ => k) i = fun _ => 0 := by
  funext x
  exact pd_of (hasDerivAt_const _ _)

private theorem gen_lin (w x : Fin d → ℝ) :
    gen α μ b ρ (lin w) x = ∑ i, w i * conditionedDrift α μ b ρ x i := by
  unfold gen wfGenerator
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_lin, pd_const]
  ring

private theorem TF.const {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    TF (fun _ x => f x) (fun _ _ => 0) :=
  ⟨fun _ => hf, hf.continuous.comp continuous_snd, fun _ _ => hasDerivAt_const _ _,
    continuous_const⟩

private theorem gen_neg (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    gen α μ b ρ (fun x => -f x) x = -gen α μ b ρ f x := by
  have h : ∀ (f : (Fin d → ℝ) → ℝ) i, partialDeriv (fun x => -f x) i =
      fun x => -partialDeriv f i x := by
    intro f i
    have := pd_const_mul (-1) f i
    simpa only [neg_one_mul] using this
  unfold gen wfGenerator
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, h]
  ring

private theorem TF.neg {F Ft : ℝ → (Fin d → ℝ) → ℝ} (h : TF F Ft) :
    TF (fun t x => -F t x) (fun t x => -Ft t x) :=
  ⟨fun t => (h.smooth t).neg, h.cont.neg, fun t x => (h.deriv t x).neg, h.deriv_cont.neg⟩

end Tests

section Tools

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → Fin d → ℝ}

/-- A solution of (2.5) with positive selection that is away from `0` at positive times. -/
private structure Run (c B α μ : ℝ) (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (X : ℝ≥0 → Ω → Fin d → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  sol : Sol α μ b ρ ℱ P X
  cst : Cst b ρ c B
  hα : 0 < α
  hμ : 0 ≤ μ
  ne : ∀ r : ℝ, 0 < r → ∀ᵐ ω ∂P, X r.toNNReal ω ≠ 0

/-- A weight with values in `[0, 1]` that is known at time `t0`. -/
private structure Wt (ℱ : Filtration ℝ≥0 mΩ) (t0 : ℝ) (Z : Ω → ℝ) : Prop where
  sm : StronglyMeasurable[ℱ t0.toNNReal] Z
  nn : ∀ ω, 0 ≤ Z ω
  le : ∀ ω, Z ω ≤ 1

/-- Weighted expectation of a function of the state at time `t`. -/
private noncomputable def Ex (P : Measure Ω) (X : ℝ≥0 → Ω → Fin d → ℝ) (Z : Ω → ℝ)
    (f : (Fin d → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, Z ω * f (X t.toNNReal ω) ∂P

private theorem Wt.sm' {t0 : ℝ} {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) : StronglyMeasurable Z :=
  hZ.sm.mono (ℱ.le _)

private theorem Wt.abs_le {t0 : ℝ} {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) (ω : Ω) : |Z ω| ≤ 1 := by
  rw [abs_of_nonneg (hZ.nn ω)]; exact hZ.le ω

private theorem Wt.mono {t0 t1 : ℝ} {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) (h : t0 ≤ t1) : Wt ℱ t1 Z :=
  ⟨hZ.sm.mono (ℱ.mono (Real.toNNReal_le_toNNReal h)), hZ.nn, hZ.le⟩

private theorem Wt.one (t0 : ℝ) : Wt ℱ t0 fun _ => 1 :=
  ⟨stronglyMeasurable_const, fun _ => zero_le_one, fun _ => le_rfl⟩

/-- Weight by a measurable function of the present state. -/
private theorem Run.wt (hR : Run c B α μ b ρ ℱ P X) {t0 : ℝ} {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z)
    {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (h01 : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ f x ∧ f x ≤ 1) :
    Wt ℱ t0 fun ω => Z ω * f (X t0.toNNReal ω) :=
  ⟨hZ.sm.mul (hf.comp (hR.sol.2.2.1 _).measurable).stronglyMeasurable,
    fun ω => mul_nonneg (hZ.nn ω) (h01 _ (hR.sol.mem _ ω)).1,
    fun ω => mul_le1 (hZ.le ω) (h01 _ (hR.sol.mem _ ω)).1 (h01 _ (hR.sol.mem _ ω)).2⟩

private theorem Run.int (hR : Run c B α μ b ρ ℱ P X) {t0 : ℝ} {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z)
    {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |f x| ≤ M) (t : ℝ) :
    Integrable (fun ω => Z ω * f (X t.toNNReal ω)) P := by
  have := hR.prob
  have := hR.sol.int_kl continuous_const (h := fun _ => 0) (fun _ _ => le_rfl) (le_refl (0 : ℝ))
    hZ.sm' hZ.abs_le hf hM t.toNNReal
  simpa only [kl_zero, one_mul] using this

private theorem Run.ex_mono' (hR : Run c B α μ b ρ ℱ P X) {t0 : ℝ} {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z)
    {f g : (Fin d → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g) {M N : ℝ}
    (hM : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |f x| ≤ M)
    (hN : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |g x| ≤ N)
    (h : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, f x ≤ g x) (t : ℝ) : Ex P X Z f t ≤ Ex P X Z g t :=
  integral_mono (hR.int hZ hf hM t) (hR.int hZ hg hN t) fun ω =>
    mul_le_mul_of_nonneg_left (h _ (hR.sol.mem _ ω)) (hZ.nn ω)

private theorem Run.ex_mono (hR : Run c B α μ b ρ ℱ P X) {t0 : ℝ} {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z)
    {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, f x ≤ g x) (t : ℝ) : Ex P X Z f t ≤ Ex P X Z g t := by
  obtain ⟨M, -, hM⟩ := cube_bdd hf
  obtain ⟨N, -, hN⟩ := cube_bdd hg
  exact hR.ex_mono' hZ hf.measurable hg.measurable hM hN h t

private theorem Run.ex_add (hR : Run c B α μ b ρ ℱ P X) {t0 : ℝ} {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z)
    {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    Ex P X Z (fun x => f x + g x) t = Ex P X Z f t + Ex P X Z g t := by
  obtain ⟨M, -, hM⟩ := cube_bdd hf
  obtain ⟨N, -, hN⟩ := cube_bdd hg
  unfold Ex
  rw [← integral_add (hR.int hZ hf.measurable hM t) (hR.int hZ hg.measurable hN t)]
  exact integral_congr_ae (ae_of_all _ fun ω => mul_add _ _ _)

private theorem ex_const_mul (Z : Ω → ℝ) (k : ℝ) (f : (Fin d → ℝ) → ℝ) (t : ℝ) :
    Ex P X Z (fun x => k * f x) t = k * Ex P X Z f t := by
  unfold Ex
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

private theorem Run.ex_nonneg (hR : Run c B α μ b ρ ℱ P X) {t0 : ℝ} {Z : Ω → ℝ}
    (hZ : Wt ℱ t0 Z) {f : (Fin d → ℝ) → ℝ} (h : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ f x)
    (t : ℝ) : 0 ≤ Ex P X Z f t :=
  integral_nonneg fun ω => mul_nonneg (hZ.nn ω) (h _ (hR.sol.mem _ ω))

private theorem Run.ex_le_const (hR : Run c B α μ b ρ ℱ P X) {t0 : ℝ} {Z : Ω → ℝ}
    (hZ : Wt ℱ t0 Z) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) {e M : ℝ} (he : 0 ≤ e)
    (hM : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |f x| ≤ M)
    (h : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, f x ≤ e) (t : ℝ) : Ex P X Z f t ≤ e := by
  have := hR.prob
  have h1 : Ex P X Z f t ≤ ∫ _, e ∂P := by
    refine integral_mono (hR.int hZ hf hM t) (integrable_const _) fun ω => ?_
    calc Z ω * f (X t.toNNReal ω) ≤ Z ω * e :=
          mul_le_mul_of_nonneg_left (h _ (hR.sol.mem _ ω)) (hZ.nn ω)
      _ ≤ 1 * e := mul_le_mul_of_nonneg_right (hZ.le ω) he
      _ = e := one_mul e
  simpa using h1

private theorem Run.ex_le_const' (hR : Run c B α μ b ρ ℱ P X) {t0 : ℝ} {Z : Ω → ℝ}
    (hZ : Wt ℱ t0 Z) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, f x ≤ e) (t : ℝ) : Ex P X Z f t ≤ e := by
  obtain ⟨M, -, hM⟩ := cube_bdd hf
  exact hR.ex_le_const hZ hf.measurable he hM h t

/-- Comparison without decay. -/
private theorem Run.ev0 (hR : Run c B α μ b ρ ℱ P X) {F Ft : ℝ → (Fin d → ℝ) → ℝ} (hF : TF F Ft)
    {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (h01 : t0 ≤ t1) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) {e : ℝ}
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g)
    (hle : ∀ r ∈ Set.Ico t0 t1, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, x ≠ 0 →
      Ft r x + gen α μ b ρ (F r) x ≤ g x) (hge : ∀ r ∈ Set.Ioo t0 t1, Ex P X Z g r ≤ e) :
    Ex P X Z (F t1) t1 ≤ Ex P X Z (F t0) t0 + e * (t1 - t0) := by
  have := hR.prob
  have := hR.sol.evolve hR.cst hR.hα hR.hμ hR.ne hF ht0 h01 hZ.sm hZ.nn hZ.le 0 (g := fun _ => g)
    (fun _ => hg) (fun r hr x hx h0 => by simpa using hle r hr x hx h0) hge
  rwa [gronwallBound_K0] at this

/-- Comparison with a constant error. -/
private theorem Run.evc (hR : Run c B α μ b ρ ℱ P X) {F Ft : ℝ → (Fin d → ℝ) → ℝ} (hF : TF F Ft)
    {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (h01 : t0 ≤ t1) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) {e : ℝ} (he : 0 ≤ e)
    (hle : ∀ r ∈ Set.Ico t0 t1, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, x ≠ 0 →
      Ft r x + gen α μ b ρ (F r) x ≤ e) :
    Ex P X Z (F t1) t1 ≤ Ex P X Z (F t0) t0 + e * (t1 - t0) :=
  hR.ev0 hF ht0 h01 hZ (g := fun _ => e) continuous_const hle fun _ _ =>
    hR.ex_le_const' hZ continuous_const he (fun _ _ => le_rfl) _

/-- Comparison with exponential decay. -/
private theorem Run.evk (hR : Run c B α μ b ρ ℱ P X) {F Ft : ℝ → (Fin d → ℝ) → ℝ} (hF : TF F Ft)
    {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (h01 : t0 ≤ t1) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) {k e : ℝ} (hk : 0 < k)
    (he : 0 ≤ e) {g : (Fin d → ℝ) → ℝ} (hg : Continuous g)
    (hle : ∀ r ∈ Set.Ico t0 t1, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, x ≠ 0 →
      Ft r x + gen α μ b ρ (F r) x ≤ -k * F r x + g x)
    (hge : ∀ r ∈ Set.Ioo t0 t1, Ex P X Z g r ≤ e) :
    Ex P X Z (F t1) t1 ≤ Real.exp (-(k * (t1 - t0))) * Ex P X Z (F t0) t0 + e / k := by
  have := hR.prob
  exact (hR.sol.evolve hR.cst hR.hα hR.hμ hR.ne hF ht0 h01 hZ.sm hZ.nn hZ.le (-k)
    (g := fun _ => g) (fun _ => hg) hle hge).trans (gronwall_neg hk he)

private theorem mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) : y * Real.exp (-y) ≤ Real.exp (-(y / 2)) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := y / 2) (by positivity)
  have h2 : y ≤ Real.exp (y / 2) := by nlinarith [sq_nonneg (y / 2 - 1)]
  calc y * Real.exp (-y) ≤ Real.exp (y / 2) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-(y / 2)) := by rw [← Real.exp_add]; congr 1; ring

private theorem mul_exp_neg_le_one {y : ℝ} (hy : 0 ≤ y) : y * Real.exp (-y) ≤ 1 :=
  (mul_exp_neg_le hy).trans (Real.exp_le_one_iff.2 (by linarith))

/-- The exponential of one coordinate. -/
private noncomputable def e1 (l : ℝ) (j : Fin d) (x : Fin d → ℝ) : ℝ := Real.exp (-(l * x j))

private theorem e1_eq (l : ℝ) (j : Fin d) : e1 l j = lexp 0 (Pi.single j l) := by
  funext x
  simp [e1, lexp, Pi.single_apply, Finset.sum_ite_eq']

private theorem e1_pos (l : ℝ) (j : Fin d) (x : Fin d → ℝ) : 0 < e1 l j x := Real.exp_pos _

private theorem e1_le_one {l : ℝ} (hl : 0 ≤ l) (j : Fin d) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) : e1 l j x ≤ 1 :=
  Real.exp_le_one_iff.2 (by have := mul_nonneg hl (hx.1 j); linarith)

private theorem continuous_e1 (l : ℝ) (j : Fin d) : Continuous (e1 l j) := by
  unfold e1
  fun_prop

private theorem gen_e1 (l : ℝ) (j : Fin d) (x : Fin d → ℝ) :
    gen α μ b ρ (e1 l j) x = e1 l j x * (-(l * conditionedDrift α μ b ρ x j) +
      l ^ 2 * (x j * (1 - x j)) / (2 * ρ j)) := by
  rw [e1_eq, gen_lexp]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

private theorem TF.e1 {l l' : ℝ → ℝ} (hl : ∀ t, HasDerivAt l (l' t) t) (hl' : Continuous l')
    (j : Fin d) : TF (fun t => StructuredSweepFixationWanted.e1 (l t) j)
      (fun t x => -(l' t * x j) * StructuredSweepFixationWanted.e1 (l t) j x) := by
  have h := TF.lexp (d := d) (a := fun _ => 0) (a' := fun _ => 0)
    (l := fun t => Pi.single j (l t)) (l' := fun t => Pi.single j (l' t))
    (fun t => hasDerivAt_const _ _) (fun t i => by
      by_cases hi : i = j
      · subst hi; simpa using hl t
      · simpa [Pi.single_eq_of_ne hi] using hasDerivAt_const t (0 : ℝ)) continuous_const
    (fun i => by
      by_cases hi : i = j
      · subst hi; simpa using hl'
      · simpa [Pi.single_eq_of_ne hi] using continuous_const)
  convert h using 2 with t t
  · exact e1_eq _ _
  · funext x
    rw [e1_eq]
    simp [Pi.single_apply, Finset.sum_ite_eq']

/-- The exponential of the total frequency. -/
private noncomputable def es (ρ : Fin d → ℝ) (a l : ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.exp (-(a + l * weightedFreq ρ x))

private theorem es_eq (ρ : Fin d → ℝ) (a l : ℝ) : es ρ a l = lexp a fun i => l * ρ i := by
  funext x
  unfold es lexp weightedFreq
  rw [Finset.mul_sum]
  congr 3
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem continuous_es (ρ : Fin d → ℝ) (a l : ℝ) : Continuous (es ρ a l) := by
  have := continuous_freq ρ
  unfold es
  fun_prop

private theorem Cst.gen_es (hc : Cst b ρ c B) (a l : ℝ) (x : Fin d → ℝ) :
    gen α μ b ρ (es ρ a l) x = es ρ a l x *
      (-(l * (α * cth (α * weightedFreq ρ x) * het ρ x)) + l ^ 2 / 2 * het ρ x) := by
  rw [es_eq, gen_lexp, ← hc.sum_drift α μ x]
  congr 1
  unfold het
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := (hc.rho_pos i).ne'
    field_simp

private theorem TF.es {a a' l l' : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (a' t) t)
    (hl : ∀ t, HasDerivAt l (l' t) t) (ha' : Continuous a') (hl' : Continuous l') :
    TF (fun t => StructuredSweepFixationWanted.es ρ (a t) (l t))
      (fun t x => -(a' t + l' t * weightedFreq ρ x) *
        StructuredSweepFixationWanted.es ρ (a t) (l t) x) := by
  have h := TF.lexp (d := d) (a := a) (a' := a') (l := fun t i => l t * ρ i)
    (l' := fun t i => l' t * ρ i) ha (fun t i => (hl t).mul_const (ρ i)) ha'
    (fun i => hl'.mul continuous_const)
  convert h using 2 with t t
  · exact es_eq _ _ _
  · funext x
    rw [es_eq]
    congr 3
    unfold weightedFreq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- An affine function of the frequencies. -/
private noncomputable def aff (k : ℝ) (w x : Fin d → ℝ) : ℝ := k + ∑ i, w i * x i

private theorem smooth_aff (k : ℝ) (w : Fin d → ℝ) : ContDiff ℝ 2 (aff k w) := by
  unfold aff
  fun_prop

private theorem pd_aff (k : ℝ) (w : Fin d → ℝ) (i : Fin d) :
    partialDeriv (aff k w) i = fun _ => w i := by
  funext x
  refine pd_of ?_
  simp only [aff, sum_line]
  exact ((((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (∑ j, w j * x j)).const_add
    k).congr_deriv (by simp)

private theorem gen_aff (k : ℝ) (w x : Fin d → ℝ) :
    gen α μ b ρ (aff k w) x = ∑ i, w i * conditionedDrift α μ b ρ x i := by
  unfold gen wfGenerator
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_aff, pd_const]
  ring

/-- The total frequency of the resident allele. -/
private noncomputable def vv (ρ x : Fin d → ℝ) : ℝ := 1 - weightedFreq ρ x

private theorem vv_eq (ρ : Fin d → ℝ) : vv ρ = aff 1 fun i => -ρ i := by
  funext x
  unfold vv aff weightedFreq
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem continuous_vv (ρ : Fin d → ℝ) : Continuous (vv ρ) :=
  continuous_const.sub (continuous_freq ρ)

private theorem Cst.gen_vv (hc : Cst b ρ c B) (x : Fin d → ℝ) :
    gen α μ b ρ (vv ρ) x = -(α * cth (α * weightedFreq ρ x) * het ρ x) := by
  rw [vv_eq, gen_aff, ← hc.sum_drift α μ x, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Extending a `C¹` function linearly beyond a point. -/
private theorem c1_ext {f f' : ℝ → ℝ} {T : ℝ} (h : ∀ t ≤ T, HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Set.Iic T)) : ∃ g g' : ℝ → ℝ, (∀ t, HasDerivAt g (g' t) t) ∧
      Continuous g' ∧ ∀ t ≤ T, g t = f t ∧ g' t = f' t := by
  refine ⟨fun t => if t ≤ T then f t else f T + f' T * (t - T), fun t => f' (min t T), ?_, ?_, ?_⟩
  · intro t
    have hlin : HasDerivAt (fun t => f T + f' T * (t - T)) (f' T) t := by
      simpa using (((hasDerivAt_id t).sub_const T).const_mul (f' T)).const_add (f T)
    change HasDerivAt _ (f' (min t T)) t
    rcases lt_trichotomy t T with ht | ht | ht
    · rw [min_eq_left ht.le]
      refine (h t ht.le).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [ite_eq_left (le_of_lt hs)]
    · subst ht
      rw [min_self]
      have h1 : HasDerivWithinAt (fun s => if s ≤ t then f s else f t + f' t * (s - t)) (f' t)
          (Set.Iic t) t :=
        (h t le_rfl).hasDerivWithinAt.congr (fun s hs => ite_eq_left hs) (ite_eq_left le_rfl)
      have h2 : HasDerivWithinAt (fun s => if s ≤ t then f s else f t + f' t * (s - t)) (f' t)
          (Set.Ici t) t := by
        refine hlin.hasDerivWithinAt.congr (fun s hs => ?_) (by simp)
        rcases (Set.mem_Ici.1 hs).eq_or_lt with h3 | h3
        · subst h3; simp
        · rw [ite_eq_right (not_le.2 h3)]
      have := h1.union h2
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    · rw [min_eq_right ht.le]
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [ite_eq_right (not_le.2 hs)]
  · exact hc.comp_continuous (continuous_id.min continuous_const) fun t => min_le_right _ _
  · intro t ht
    simp only [ite_eq_left ht, min_eq_left ht, and_self]

end Tools

section Phases

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → Fin d → ℝ}

private theorem pt_tail {δ l l1 α x : ℝ} (hδ : 0 < δ) (hα : 0 < α) (h1 : 0 < l1) (h : l1 ≤ l)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    l * x * (α * (x - δ)) * Real.exp (-(l * x)) ≤ α / δ * Real.exp (-(l1 * δ / 2)) := by
  have hl : 0 < l := h1.trans_le h
  have hr : 0 ≤ α / δ * Real.exp (-(l1 * δ / 2)) := by positivity
  rcases le_or_gt x δ with h2 | h2
  · refine le_trans ?_ hr
    have : l * x * (α * (x - δ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith))
    exact mul_nonpos_of_nonpos_of_nonneg this (Real.exp_pos _).le
  · have h3 : x * (α * (x - δ)) ≤ α := by
      have h4 : x * (x - δ) ≤ 1 := by nlinarith
      nlinarith
    have h5 : Real.exp (-(l * x)) ≤ Real.exp (-(l * δ)) := Real.exp_le_exp.2 (by nlinarith)
    have h6 := mul_exp_neg_le (y := l * δ) (by positivity)
    have h7 : Real.exp (-(l * δ / 2)) ≤ Real.exp (-(l1 * δ / 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc l * x * (α * (x - δ)) * Real.exp (-(l * x))
        = l * (x * (α * (x - δ))) * Real.exp (-(l * x)) := by ring
      _ ≤ l * α * Real.exp (-(l * δ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h3 hl.le) h5 (Real.exp_pos _).le
            (by positivity)
      _ = α / δ * (l * δ * Real.exp (-(l * δ))) := by field_simp
      _ ≤ α / δ * Real.exp (-(l1 * δ / 2)) :=
          mul_le_mul_of_nonneg_left (h6.trans h7) (by positivity)

/-- The generator on the exponential of one coordinate, for a subcritical exponent. -/
private theorem Run.gen_e1_le (hR : Run c B α μ b ρ ℱ P X) {δ l : ℝ} {j : Fin d} (hl : 0 ≤ l)
    (hl0 : l ≤ 2 * δ * c * α) {x : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (h0 : x ≠ 0) :
    gen α μ b ρ (e1 l j) x ≤
      e1 l j x * (l * x j * (-(1 - δ) * α * (1 - x j)) - l * (μ * mg b x j)) := by
  rw [gen_e1]
  refine mul_le_mul_of_nonneg_left ?_ (e1_pos _ _ _).le
  have h1 := hR.cst.drift_ge (μ := μ) hR.hα hx h0 j
  have h2 := hR.cst.c_le j
  have h3 := hR.cst.rho_pos j
  have hx0 : 0 ≤ x j := hx.1 j
  have hx1 : x j ≤ 1 := hx.2 j
  have hxx : 0 ≤ x j * (1 - x j) := mul_nonneg hx0 (by linarith)
  have hδα : 0 ≤ δ * α := by
    have h5 := hR.cst.c_pos
    have h6 : 0 ≤ c * (δ * α) := by nlinarith
    exact nonneg_of_mul_nonneg_right h6 h5
  have h4 : l ^ 2 * (x j * (1 - x j)) / (2 * ρ j) ≤ l * (δ * α) * (x j * (1 - x j)) := by
    rw [div_le_iff₀ (by positivity)]
    have h7 : l ≤ δ * α * (2 * ρ j) := by nlinarith
    calc l ^ 2 * (x j * (1 - x j)) = l * (x j * (1 - x j)) * l := by ring
      _ ≤ l * (x j * (1 - x j)) * (δ * α * (2 * ρ j)) :=
          mul_le_mul_of_nonneg_left h7 (mul_nonneg hl hxx)
      _ = _ := by ring
  have h8 := mul_le_mul_of_nonneg_left h1 hl
  linarith

/-- **Growth of one colony.** -/
private theorem Run.grow (hR : Run c B α μ b ρ ℱ P X) {δ l0 l1 : ℝ} {j : Fin d} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) (h1 : 0 < l1) (h01 : l1 ≤ l0) (hl0 : l0 ≤ 2 * δ * c * α)
    (hμB : μ * B ≤ δ * α) {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (ht : t0 < t1)
    (hlog : Real.log (l0 / l1) ≤ (1 - 3 * δ) * α * (t1 - t0)) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) :
    Ex P X Z (e1 l1 j) t1 ≤ Ex P X Z (e1 l0 j) t0 +
      α / δ * Real.exp (-(l1 * δ / 2)) * (t1 - t0) := by
  have hα := hR.hα
  have hd : 0 < t1 - t0 := sub_pos.2 ht
  have hl0' : 0 < l0 := h1.trans_le h01
  set g : ℝ := Real.log (l0 / l1) / (t1 - t0) with hg
  have hg0 : 0 ≤ g := div_nonneg (Real.log_nonneg ((one_le_div h1).2 h01)) hd.le
  have hg1 : g ≤ (1 - 3 * δ) * α := by rwa [hg, div_le_iff₀ hd]
  set l : ℝ → ℝ := fun r => l0 * Real.exp (-(g * (r - t0))) with hl
  have hld : ∀ t, HasDerivAt l (-g * l t) t := by
    intro t
    have h2 : HasDerivAt (fun r => -(g * (r - t0))) (-g) t := by
      exact (((hasDerivAt_id t).sub_const t0).const_mul g).neg.congr_deriv (by simp)
    refine (h2.exp.const_mul l0).congr_deriv ?_
    simp only [hl]
    ring
  have hlc : Continuous fun t => -g * l t := by simp only [hl]; fun_prop
  have hlt0 : l t0 = l0 := by simp [hl]
  have hlt1 : l t1 = l1 := by
    simp only [hl, hg]
    rw [div_mul_cancel₀ _ hd.ne', Real.exp_neg, Real.exp_log (div_pos hl0' h1)]
    field_simp
  have key := hR.evc (TF.e1 hld hlc j) ht0 ht.le hZ
    (e := α / δ * Real.exp (-(l1 * δ / 2))) (by positivity) ?_
  · simpa only [hlt0, hlt1] using key
  intro r hr x hx h0
  have hx0 : 0 ≤ x j := hx.1 j
  have hx1 : x j ≤ 1 := hx.2 j
  have hlr1 : l1 ≤ l r := by
    rw [← hlt1]
    simp only [hl]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hl0'.le
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2.le t0) hg0
    linarith
  have hlr0 : l r ≤ l0 := by
    simp only [hl]
    have h3 : Real.exp (-(g * (r - t0))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hg0 (sub_nonneg.2 hr.1); linarith)
    nlinarith
  have hlr : 0 < l r := h1.trans_le hlr1
  have h2 := hR.gen_e1_le (j := j) hlr.le (hlr0.trans hl0) hx h0
  have h3 := mul_le_mul_of_nonneg_left (hR.cst.mg_ge hx j) hR.hμ
  have h4 : μ * B * x j ≤ δ * α * x j := mul_le_mul_of_nonneg_right hμB hx0
  have h5 : l r * x j * g ≤ l r * x j * ((1 - 3 * δ) * α) :=
    mul_le_mul_of_nonneg_left hg1 (by positivity)
  have h6 : -(l r * (μ * mg b x j)) ≤ l r * (δ * α * x j) := by
    have h7 : -(μ * mg b x j) ≤ δ * α * x j := by nlinarith
    have := mul_le_mul_of_nonneg_left h7 hlr.le
    linarith
  refine le_trans ?_ (pt_tail hδ hα h1 hlr1 hx0 hx1)
  have h8 : g * l r * x j + (l r * x j * (-(1 - δ) * α * (1 - x j)) - l r * (μ * mg b x j)) ≤
      l r * x j * (α * (x j - δ)) := by
    have h9 : 0 ≤ l r * x j * (α * δ * x j) := by positivity
    nlinarith
  have h10 := mul_le_mul_of_nonneg_left h8 (e1_pos (l r) j x).le
  have h11 : e1 (l r) j x = Real.exp (-(l r * x j)) := rfl
  rw [← h11]
  linarith

/-- **Infection of a colony by a neighbour.** -/
private theorem Run.infect (hR : Run c B α μ b ρ ℱ P X) {δ l ξ p : ℝ} {j k : Fin d} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) (hl : 0 < l) (hl0 : l ≤ 2 * δ * c * α) (hμB : μ * B ≤ δ * α)
    (hμ : 0 < μ) (hkj : k ≠ j) (hb : 0 < b j k) (hξ : 0 < ξ) {t0 t1 : ℝ} (ht0 : 0 ≤ t0)
    (ht : t0 ≤ t1) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) (hp : 0 ≤ p)
    (hk : ∀ r ∈ Set.Ioo t0 t1, Ex P X Z (e1 (1 / ξ) k) r ≤ p) :
    Ex P X Z (e1 l j) t1 ≤ Real.exp (-(l * μ * b j k * ξ * (t1 - t0))) + p +
      α / δ * Real.exp (-(l * δ / 2)) / (l * μ * b j k * ξ) := by
  have hα := hR.hα
  set K : ℝ := l * μ * b j k * ξ with hK
  have hK0 : 0 < K := by positivity
  set T : ℝ := α / δ * Real.exp (-(l * δ / 2)) with hT
  have hT0 : 0 ≤ T := by positivity
  have hsm : ContDiff ℝ 2 (e1 l j) := by rw [e1_eq]; exact smooth_lexp _ _
  have key := hR.evk (TF.const hsm) ht0 ht hZ (k := K) (e := K * p + T) hK0 (by positivity)
    (g := fun x => K * e1 (1 / ξ) k x + T)
    ((continuous_const.mul (continuous_e1 _ _)).add continuous_const) ?_ ?_
  · refine key.trans ?_
    have h1 : Ex P X Z (e1 l j) t0 ≤ 1 := hR.ex_le_const' hZ (continuous_e1 _ _) zero_le_one
      (fun x hx => e1_le_one hl.le j hx) _
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(K * (t1 - t0)))).le
    have h3 : (K * p + T) / K = p + T / K := by field_simp
    rw [h3]
    linarith
  · intro r _ x hx h0
    have hx0 : 0 ≤ x j := hx.1 j
    have hx1 : x j ≤ 1 := hx.2 j
    have h2 := hR.gen_e1_le (j := j) hl.le hl0 hx h0
    have h3 := mul_le_mul_of_nonneg_left (hR.cst.mg_ge_edge hx hkj) hR.hμ
    have h4 : μ * B * x j ≤ δ * α * x j := mul_le_mul_of_nonneg_right hμB hx0
    have hF0 := e1_pos l j x
    have hF1 := e1_le_one hl.le j hx
    have h5 : ξ - x k ≤ ξ * e1 (1 / ξ) k x := by
      have h6 := Real.add_one_le_exp (-(1 / ξ * x k))
      have h7 := mul_le_mul_of_nonneg_left h6 hξ.le
      have h8 : ξ * (-(1 / ξ * x k) + 1) = ξ - x k := by field_simp; ring
      rw [h8] at h7
      exact h7
    have h6 : l * μ * b j k * (ξ - x k) ≤ K * e1 (1 / ξ) k x := by
      have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ l * μ * b j k)
      rw [hK]; linarith
    have h7 : l * x j * (-(1 - δ) * α * (1 - x j)) - l * (μ * mg b x j) ≤
        l * x j * (α * (x j - δ)) + (-K + K * e1 (1 / ξ) k x) := by
      have h8 : -(l * (μ * mg b x j)) ≤ l * (δ * α * x j) - l * μ * b j k * x k := by
        have h9 : -(μ * mg b x j) ≤ δ * α * x j - μ * b j k * x k := by nlinarith
        have := mul_le_mul_of_nonneg_left h9 hl.le
        linarith
      have h10 : 0 ≤ l * x j * α * (1 - 3 * δ + δ * x j) := by
        have : 0 ≤ δ * x j := by positivity
        exact mul_nonneg (by positivity) (by linarith)
      have h11 : l * x j * (α * (x j - δ)) - (l * x j * (-(1 - δ) * α * (1 - x j)) +
        l * (δ * α * x j)) = l * x j * α * (1 - 3 * δ + δ * x j) := by ring
      have h12 : l * μ * b j k * (ξ - x k) = K - l * μ * b j k * x k := by rw [hK]; ring
      linarith
    have h13 := mul_le_mul_of_nonneg_left h7 hF0.le
    have h14 := pt_tail hδ hα hl le_rfl hx0 hx1
    have h15 : e1 l j x = Real.exp (-(l * x j)) := rfl
    rw [← h15] at h14
    have h16 : e1 l j x * (K * e1 (1 / ξ) k x) ≤ K * e1 (1 / ξ) k x :=
      mul_le_of_le_one_left (mul_pos hK0 (e1_pos _ _ _)).le hF1
    simp only [zero_add]
    linarith
  · intro r hr
    have h1 := hR.ex_add hZ (f := fun x => K * e1 (1 / ξ) k x) (g := fun _ => T)
      (continuous_const.mul (continuous_e1 _ _)) continuous_const r
    rw [h1, ex_const_mul]
    have h2 := hR.ex_le_const' hZ (f := fun _ => T) continuous_const hT0 (fun _ _ => le_rfl) r
    have h3 := mul_le_mul_of_nonneg_left (hk r hr) hK0.le
    linarith

/-- **Establishment.** -/
private theorem Run.estab (hR : Run c B α μ b ρ ℱ P X) {l : ℝ} (hl : 0 < l) (hlα : l ≤ α)
    {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (ht : t0 ≤ t1) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) :
    Ex P X Z (es ρ 0 l) t1 ≤ Real.exp (-(l / 4 * (t1 - t0))) + Real.exp (-(l * c / 2)) := by
  have hα := hR.hα
  have hsm : ContDiff ℝ 2 (es ρ 0 l) := by rw [es_eq]; exact smooth_lexp _ _
  have hE : 0 < Real.exp (-(l * c / 2)) := Real.exp_pos _
  have key := hR.evk (TF.const hsm) ht0 ht hZ (k := l / 4)
    (e := l / 4 * Real.exp (-(l * c / 2))) (by positivity) (by positivity)
    (g := fun _ => l / 4 * Real.exp (-(l * c / 2))) continuous_const ?_ ?_
  · refine key.trans ?_
    have h1 : Ex P X Z (es ρ 0 l) t0 ≤ 1 := hR.ex_le_const' hZ (continuous_es _ _ _) zero_le_one
      (fun x hx => Real.exp_le_one_iff.2 (by
        have := mul_nonneg hl.le (hR.cst.freq_nonneg hx); linarith)) _
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(l / 4 * (t1 - t0)))).le
    have h3 : l / 4 * Real.exp (-(l * c / 2)) / (l / 4) = Real.exp (-(l * c / 2)) := by field_simp
    rw [h3]
    linarith
  · intro r _ x hx h0
    have hs := hR.cst.freq_pos hx h0
    have hc := hR.cst.c_pos
    have hR0 := hR.cst.het_nonneg hx
    have hu := mul_pos hα hs
    have h1 := one_le_cth hu
    have h2 := one_le_mul_cth hu
    have h3 := hR.cst.le_het hx
    have hF0 : 0 < es ρ 0 l x := Real.exp_pos _
    simp only [zero_add]
    rw [hR.cst.gen_es]
    set A := α * cth (α * weightedFreq ρ x) * het ρ x with hA
    have h4 : l ^ 2 / 2 * het ρ x ≤ l / 2 * A := by
      have h5 : l * het ρ x ≤ A := by
        rw [hA]
        refine mul_le_mul_of_nonneg_right ?_ hR0
        nlinarith
      nlinarith
    have hA0 : 0 ≤ A := by
      rw [hA]; exact mul_nonneg (mul_nonneg hα.le (cth_nonneg hu.le)) hR0
    rcases le_or_gt (weightedFreq ρ x) (c / 2) with h6 | h6
    · have h7 : weightedFreq ρ x / c ≤ 1 / 2 := by rw [div_le_iff₀ hc]; linarith
      have h8 : weightedFreq ρ x / 2 ≤ het ρ x := by nlinarith
      have h9 : 1 / 2 ≤ A := by
        have h10 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hα.le (cth_nonneg hu.le))
        rw [← hA] at h10
        nlinarith
      have h11 : -(l * A) + l ^ 2 / 2 * het ρ x ≤ -(l / 4) := by nlinarith
      have h12 := mul_le_mul_of_nonneg_left h11 hF0.le
      have h13 : 0 ≤ l / 4 * Real.exp (-(l * c / 2)) := by positivity
      linarith
    · have h11 : -(l * A) + l ^ 2 / 2 * het ρ x ≤ 0 := by nlinarith
      have h12 := mul_le_mul_of_nonneg_left h11 hF0.le
      have h13 : es ρ 0 l x ≤ Real.exp (-(l * c / 2)) := Real.exp_le_exp.2 (by nlinarith)
      have h14 := mul_le_mul_of_nonneg_left h13 (by positivity : 0 ≤ l / 4)
      linarith
  · intro r _
    exact hR.ex_le_const' hZ continuous_const (by positivity) (fun _ _ => le_rfl) _

private theorem vv_bounds (hc : Cst b ρ c B) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) : 0 ≤ vv ρ x ∧ vv ρ x ≤ 1 :=
  ⟨sub_nonneg.2 (hc.freq_le_one hx), sub_le_self _ (hc.freq_nonneg hx)⟩

private theorem smooth_vv (ρ : Fin d → ℝ) : ContDiff ℝ 2 (vv ρ) := by
  rw [vv_eq]; exact smooth_aff _ _

/-- The resident mass is a supermartingale. -/
private theorem Run.vv_le (hR : Run c B α μ b ρ ℱ P X) {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (ht : t0 ≤ t1)
    {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) : Ex P X Z (vv ρ) t1 ≤ Ex P X Z (vv ρ) t0 := by
  have key := hR.evc (TF.const (smooth_vv ρ)) ht0 ht hZ (e := 0) le_rfl ?_
  · simpa using key
  intro r _ x hx h0
  rw [hR.cst.gen_vv, zero_add]
  have hu := mul_pos hR.hα (hR.cst.freq_pos hx h0)
  have := mul_nonneg (mul_nonneg hR.hα.le (cth_nonneg hu.le)) (hR.cst.het_nonneg hx)
  linarith

/-- Decay of the resident mass while every colony is well populated. -/
private theorem Run.vv_decay (hR : Run c B α μ b ρ ℱ P X) {ξ p : ℝ} (hξ : 0 < ξ) (hp : 0 ≤ p)
    {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (ht : t0 ≤ t1) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z)
    (hk : ∀ i, ∀ r ∈ Set.Ioo t0 t1, Ex P X Z (e1 (1 / ξ) i) r ≤ p) :
    Ex P X Z (vv ρ) t1 ≤ Real.exp (-(α * ξ * (t1 - t0))) + p := by
  have hα := hR.hα
  have hαξ : 0 < α * ξ := mul_pos hα hξ
  have hcs : Continuous fun x : Fin d → ℝ => ∑ i, ρ i * e1 (1 / ξ) i x :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_e1 _ _)
  have key := hR.evk (TF.const (smooth_vv ρ)) ht0 ht hZ (k := α * ξ) (e := α * ξ * p) hαξ
    (by positivity) (g := fun x => α * ξ * ∑ i, ρ i * e1 (1 / ξ) i x)
    (continuous_const.mul hcs) ?_ ?_
  · refine key.trans ?_
    have h1 : Ex P X Z (vv ρ) t0 ≤ 1 := hR.ex_le_const' hZ (continuous_vv ρ) zero_le_one
      (fun x hx => (vv_bounds hR.cst hx).2) _
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(α * ξ * (t1 - t0)))).le
    rw [mul_div_cancel_left₀ _ hαξ.ne']
    linarith
  · intro r _ x hx h0
    rw [hR.cst.gen_vv, zero_add]
    have hs := hR.cst.freq_pos hx h0
    have h1 := one_le_cth (mul_pos hα hs)
    have hR0 := hR.cst.het_nonneg hx
    have h2 : α * het ρ x ≤ α * cth (α * weightedFreq ρ x) * het ρ x := by
      refine mul_le_mul_of_nonneg_right ?_ hR0
      nlinarith
    have h3 : ξ * vv ρ x - ξ * ∑ i, ρ i * e1 (1 / ξ) i x ≤ het ρ x := by
      have h4 : vv ρ x = ∑ i, ρ i * (1 - x i) := by
        have h40 : vv ρ x = ∑ i, ρ i - ∑ i, x i * ρ i := by rw [hR.cst.sum_rho]; rfl
        rw [h40, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h5 := (hR.cst.rho_pos i).le
      have hx0 : 0 ≤ x i := hx.1 i
      have hx1 : x i ≤ 1 := hx.2 i
      have h6 : ξ - ξ * e1 (1 / ξ) i x ≤ x i := by
        have h6 := Real.add_one_le_exp (-(1 / ξ * x i))
        have h7 := mul_le_mul_of_nonneg_left h6 hξ.le
        have h8 : ξ * (-(1 / ξ * x i) + 1) = ξ - x i := by field_simp; ring
        rw [h8] at h7
        change ξ - ξ * Real.exp _ ≤ _
        linarith
      have h9 := e1_pos (1 / ξ) i x
      have h10 : ξ * (1 - x i) - ξ * e1 (1 / ξ) i x ≤ x i * (1 - x i) := by
        have h11 := mul_le_mul_of_nonneg_right h6 (sub_nonneg.2 hx1)
        have h12 : 0 ≤ ξ * e1 (1 / ξ) i x * x i := by positivity
        nlinarith
      have h13 := mul_le_mul_of_nonneg_left h10 h5
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 hα.le
    linarith
  · intro r hr
    rw [ex_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hαξ.le
    have h1 : Ex P X Z (fun x => ∑ i, ρ i * e1 (1 / ξ) i x) r =
        ∑ i, ρ i * Ex P X Z (e1 (1 / ξ) i) r := by
      unfold Ex
      simp only [Finset.mul_sum]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun ω => by ring)
      · intro i _
        obtain ⟨M, -, hM⟩ := cube_bdd (continuous_const (y := ρ i) |>.mul (continuous_e1 (1 / ξ) i))
        exact hR.int hZ (continuous_const.mul (continuous_e1 (1 / ξ) i)).measurable hM r
    rw [h1]
    calc ∑ i, ρ i * Ex P X Z (e1 (1 / ξ) i) r ≤ ∑ i, ρ i * p :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hk i r hr) (hR.cst.rho_pos i).le
      _ = p := by rw [← Finset.sum_mul, hR.cst.sum_rho, one_mul]

end Phases

section Final

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → Fin d → ℝ}

/-- The explosive exponent `2 a / (D e^{β (T - t)} - 1)`. -/
private noncomputable def th (a β D T t : ℝ) : ℝ := 2 * a / (D * Real.exp (β * (T - t)) - 1)

private theorem th_den {β D T t : ℝ} (hβ : 0 ≤ β) (hD : 1 < D) (h : t ≤ T) :
    0 < D * Real.exp (β * (T - t)) - 1 := by
  have h1 : 1 ≤ Real.exp (β * (T - t)) :=
    Real.one_le_exp (mul_nonneg hβ (sub_nonneg.2 h))
  nlinarith

private theorem th_pos {a β D T t : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) (hD : 1 < D) (h : t ≤ T) :
    0 < th a β D T t := div_pos (by linarith) (th_den hβ hD h)

private theorem th_hasDerivAt {a β D T t : ℝ} (_ha : 0 < a) (hβ : 0 ≤ β) (hD : 1 < D) (h : t ≤ T) :
    HasDerivAt (th a β D T) (β / a * (th a β D T t * a + th a β D T t ^ 2 / 2)) t := by
  have hd := th_den hβ hD h
  have h1 : HasDerivAt (fun t => D * Real.exp (β * (T - t)) - 1)
      (D * (Real.exp (β * (T - t)) * -β)) t := by
    have h2 : HasDerivAt (fun t => β * (T - t)) (-β) t :=
      (((hasDerivAt_id t).const_sub T).const_mul β).congr_deriv (by simp)
    exact ((h2.exp).const_mul D).sub_const 1
  refine ((hasDerivAt_const t (2 * a)).div h1 hd.ne').congr_deriv ?_
  unfold th
  field_simp
  ring

private theorem th_ext {a β D T : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) (hD : 1 < D) :
    ∃ g g' : ℝ → ℝ, (∀ t, HasDerivAt g (g' t) t) ∧ Continuous g' ∧
      ∀ t ≤ T, g t = th a β D T t ∧
        g' t = β / a * (th a β D T t * a + th a β D T t ^ 2 / 2) := by
  refine c1_ext (fun t ht => th_hasDerivAt ha hβ hD ht) ?_
  have h1 : ContinuousOn (th a β D T) (Set.Iic T) := fun t ht =>
    (th_hasDerivAt ha hβ hD ht).continuousAt.continuousWithinAt
  fun_prop

/-- The exponential `e^{-θ V}` of the resident mass. -/
private noncomputable def ev (ρ : Fin d → ℝ) (θ : ℝ) (x : Fin d → ℝ) : ℝ := Real.exp (-(θ * vv ρ x))

private theorem ev_eq (ρ : Fin d → ℝ) (θ : ℝ) : ev ρ θ = es ρ θ (-θ) := by
  funext x
  unfold ev es vv
  congr 1
  ring

private theorem ev_pos (ρ : Fin d → ℝ) (θ : ℝ) (x : Fin d → ℝ) : 0 < ev ρ θ x := Real.exp_pos _

private theorem ev_le_one (hc : Cst b ρ c B) {θ : ℝ} (hθ : 0 ≤ θ) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) : ev ρ θ x ≤ 1 :=
  Real.exp_le_one_iff.2 (by have := mul_nonneg hθ (vv_bounds hc hx).1; linarith)

private theorem continuous_ev (ρ : Fin d → ℝ) (θ : ℝ) : Continuous (ev ρ θ) := by
  rw [ev_eq]; exact continuous_es _ _ _

private theorem Cst.gen_ev (hc : Cst b ρ c B) (θ : ℝ) (x : Fin d → ℝ) :
    gen α μ b ρ (ev ρ θ) x = ev ρ θ x *
      (θ * (α * cth (α * weightedFreq ρ x) * het ρ x) + θ ^ 2 / 2 * het ρ x) := by
  rw [ev_eq, hc.gen_es]
  ring

private theorem TF.ev {l l' : ℝ → ℝ} (hl : ∀ t, HasDerivAt l (l' t) t) (hl' : Continuous l') :
    TF (fun t => StructuredSweepFixationWanted.ev ρ (l t))
      (fun t x => -(l' t * vv ρ x) * StructuredSweepFixationWanted.ev ρ (l t) x) := by
  have h := TF.es (ρ := ρ) hl (fun t => (hl t).fun_neg) hl' hl'.neg
  convert h using 2 with t t
  · exact ev_eq _ _
  · funext x
    rw [ev_eq]
    congr 1
    unfold vv
    ring

/-- **Extinction of the resident allele**, up to the final exponent. -/
private theorem Run.extinct (hR : Run c B α μ b ρ ℱ P X) {δ D : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hD : 1 < D) {t0 T : ℝ} (ht0 : 0 ≤ t0) (ht : t0 < T) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) :
    Ex P X Z (fun x => 1 - ev ρ (2 * α / (D - 1)) x) T ≤
      (2 * α / (Real.exp ((1 - δ) * α * (T - t0)) - 1) +
        (α / (c * δ) + 1 / (c * δ) ^ 2) / c * (T - t0)) * Ex P X Z (vv ρ) t0 := by
  have hα := hR.hα
  have hc := hR.cst.c_pos
  set β : ℝ := (1 - δ) * α with hβ
  have hβ0 : 0 < β := mul_pos (by linarith) hα
  obtain ⟨g, g', hg, hg'c, hgT⟩ := th_ext (T := T) hα hβ0.le hD
  set A : ℝ := (α / (c * δ) + 1 / (c * δ) ^ 2) / c with hA
  have hA0 : 0 ≤ A := by positivity
  have hv0 : 0 ≤ Ex P X Z (vv ρ) t0 := hR.ex_nonneg hZ (fun x hx => (vv_bounds hR.cst hx).1) _
  have key := hR.ev0 (TF.ev (ρ := ρ) hg hg'c).neg ht0 ht.le hZ (e := A * Ex P X Z (vv ρ) t0)
    (g := fun x => A * vv ρ x) (continuous_const.mul (continuous_vv ρ)) ?_ ?_
  · have hsub : ∀ θ r, Ex P X Z (fun x => 1 - ev ρ θ x) r =
        Ex P X Z (fun _ => 1) r + Ex P X Z (fun x => -ev ρ θ x) r := fun θ r =>
      hR.ex_add hZ continuous_const (continuous_ev ρ θ).neg r
    have hone : ∀ r r', Ex P X Z (fun _ => 1) r = Ex P X Z (fun _ => 1) r' := fun r r' => rfl
    have hgTT : g T = 2 * α / (D - 1) := by
      rw [(hgT T le_rfl).1]; simp [th]
    rw [hgTT] at key
    have h1 : Ex P X Z (fun x => 1 - ev ρ (g t0) x) t0 ≤ g t0 * Ex P X Z (vv ρ) t0 := by
      rw [← ex_const_mul]
      refine hR.ex_mono hZ (continuous_const.sub (continuous_ev ρ _))
        (continuous_const.mul (continuous_vv ρ)) (fun x _ => ?_) _
      have := Real.add_one_le_exp (-(g t0 * vv ρ x))
      change 1 - Real.exp (-(g t0 * vv ρ x)) ≤ g t0 * vv ρ x
      linarith
    have h2 : g t0 ≤ 2 * α / (Real.exp (β * (T - t0)) - 1) := by
      rw [(hgT t0 ht.le).1]
      have h3 : 0 < Real.exp (β * (T - t0)) - 1 := by
        have h4 := mul_pos hβ0 (sub_pos.2 ht)
        have := Real.add_one_lt_exp h4.ne'
        linarith
      refine div_le_div_of_nonneg_left (by linarith) h3 ?_
      have := Real.exp_pos (β * (T - t0))
      nlinarith
    rw [hsub, hone T t0]
    rw [hsub] at h1
    have h3 := mul_le_mul_of_nonneg_right h2 hv0
    linarith
  · intro r hr x hx h0
    have hrT : r ≤ T := hr.2.le
    have hθ := th_pos hα hβ0.le hD hrT
    obtain ⟨h1, h2⟩ := hgT r hrT
    rw [gen_neg, hR.cst.gen_ev, h1, h2]
    set θ := th α β D T r with hθd
    have hs := hR.cst.freq_pos hx h0
    have h3 := one_le_cth (mul_pos hα hs)
    have hR0 := hR.cst.het_nonneg hx
    have hF := ev_pos ρ θ x
    obtain ⟨hV0, hV1⟩ := vv_bounds hR.cst hx
    have h4 := hR.cst.le_het' hx
    change vv ρ x * (1 - vv ρ x / c) ≤ het ρ x at h4
    have hβα : β / α = 1 - δ := by rw [hβ]; field_simp
    rw [hβα]
    set Q := θ * α + θ ^ 2 / 2 with hQ
    have hQ0 : 0 < Q := by positivity
    have h5 : Q * het ρ x ≤ θ * (α * cth (α * weightedFreq ρ x) * het ρ x) +
        θ ^ 2 / 2 * het ρ x := by
      have h6 : α * het ρ x ≤ α * cth (α * weightedFreq ρ x) * het ρ x := by
        refine mul_le_mul_of_nonneg_right ?_ hR0
        nlinarith
      have := mul_le_mul_of_nonneg_left h6 hθ.le
      rw [hQ]; linarith
    have h7 : -(-((1 - δ) * Q * vv ρ x) * ev ρ θ x) + -(ev ρ θ x *
        (θ * (α * cth (α * weightedFreq ρ x) * het ρ x) + θ ^ 2 / 2 * het ρ x)) ≤
        ev ρ θ x * (Q * (vv ρ x * (vv ρ x / c - δ))) := by
      have h8 := mul_le_mul_of_nonneg_left h5 hF.le
      have h9 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hQ0.le) hF.le
      linarith
    refine h7.trans ?_
    rcases le_or_gt (vv ρ x) (c * δ) with h10 | h10
    · have h11 : vv ρ x / c - δ ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hc]; linarith
      have h12 : ev ρ θ x * (Q * (vv ρ x * (vv ρ x / c - δ))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hF.le (mul_nonpos_of_nonneg_of_nonpos hQ0.le
          (mul_nonpos_of_nonneg_of_nonpos hV0 h11))
      exact h12.trans (mul_nonneg hA0 hV0)
    · have hcδ : 0 < c * δ := mul_pos hc hδ
      have h11 : ev ρ θ x ≤ Real.exp (-(θ * (c * δ))) :=
        Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left h10.le hθ.le; linarith)
      have h12 : Q * Real.exp (-(θ * (c * δ))) ≤ α / (c * δ) + 1 / (c * δ) ^ 2 := by
        have hy : 0 ≤ θ * (c * δ) := by positivity
        have h13 := mul_exp_neg_le_one hy
        have h14 : (θ * (c * δ)) ^ 2 / 2 * Real.exp (-(θ * (c * δ))) ≤ 1 := by
          have h15 := Real.quadratic_le_exp_of_nonneg hy
          have h16 : (θ * (c * δ)) ^ 2 / 2 ≤ Real.exp (θ * (c * δ)) := by linarith
          calc _ ≤ Real.exp (θ * (c * δ)) * Real.exp (-(θ * (c * δ))) :=
                mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        have h17 : Q * Real.exp (-(θ * (c * δ))) =
            α / (c * δ) * (θ * (c * δ) * Real.exp (-(θ * (c * δ)))) +
              1 / (c * δ) ^ 2 * ((θ * (c * δ)) ^ 2 / 2 * Real.exp (-(θ * (c * δ)))) := by
          rw [hQ]; field_simp
        rw [h17]
        have h18 := mul_le_mul_of_nonneg_left h13 (by positivity : 0 ≤ α / (c * δ))
        have h19 := mul_le_mul_of_nonneg_left h14 (by positivity : 0 ≤ 1 / (c * δ) ^ 2)
        linarith
      have h13 : ev ρ θ x * Q ≤ α / (c * δ) + 1 / (c * δ) ^ 2 := by
        refine le_trans ?_ h12
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h11 hQ0.le
      have h14 : vv ρ x * (vv ρ x / c - δ) ≤ vv ρ x / c := by
        have h15 : vv ρ x / c - δ ≤ 1 / c := by
          have : vv ρ x / c ≤ 1 / c := by gcongr
          linarith
        calc vv ρ x * (vv ρ x / c - δ) ≤ vv ρ x * (1 / c) := mul_le_mul_of_nonneg_left h15 hV0
          _ = vv ρ x / c := by ring
      calc ev ρ θ x * (Q * (vv ρ x * (vv ρ x / c - δ)))
          = ev ρ θ x * Q * (vv ρ x * (vv ρ x / c - δ)) := by ring
        _ ≤ ev ρ θ x * Q * (vv ρ x / c) := mul_le_mul_of_nonneg_left h14 (by positivity)
        _ ≤ (α / (c * δ) + 1 / (c * δ) ^ 2) * (vv ρ x / c) :=
            mul_le_mul_of_nonneg_right h13 (by positivity)
        _ = A * vv ρ x := by rw [hA]; ring
  · intro r hr
    rw [ex_const_mul]
    exact mul_le_mul_of_nonneg_left (hR.vv_le ht0 hr.1.le hZ) hA0

/-- The indicator of a set of states. -/
private noncomputable def ind (S : Set (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  S.indicator (fun _ => 1) x

private theorem ind_bounds (S : Set (Fin d → ℝ)) (x : Fin d → ℝ) : 0 ≤ ind S x ∧ ind S x ≤ 1 := by
  unfold ind Set.indicator
  split_ifs <;> simp

private theorem ind_abs (S : Set (Fin d → ℝ)) (x : Fin d → ℝ) : |ind S x| ≤ 1 := by
  rw [abs_of_nonneg (ind_bounds S x).1]; exact (ind_bounds S x).2

private theorem measurable_ind {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) : Measurable (ind S) :=
  measurable_const.indicator hS

/-- **Fixation**: probability that the resident allele survives. -/
private theorem Run.fix_le (hR : Run c B α μ b ρ ℱ P X) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {t0 T : ℝ} (ht0 : 0 ≤ t0) (ht : t0 < T) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) :
    Ex P X Z (ind {1}ᶜ) T ≤ (2 * α / (Real.exp ((1 - δ) * α * (T - t0)) - 1) +
        (α / (c * δ) + 1 / (c * δ) ^ 2) / c * (T - t0)) * Ex P X Z (vv ρ) t0 := by
  have hα := hR.hα
  have := hR.prob
  have hlim : Tendsto (fun n : ℕ => Ex P X Z (fun x => 1 - ev ρ (2 * α / ((1 + 1 / ((n : ℝ) + 1)) -
      1)) x) T) atTop (𝓝 (Ex P X Z (ind {1}ᶜ) T)) := by
    unfold Ex
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · exact (hZ.sm'.mul ((continuous_const.sub (continuous_ev ρ _)).comp_stronglyMeasurable
        (hR.sol.sm _))).aestronglyMeasurable
    · have hx := hR.sol.mem T.toNNReal ω
      have hn : 0 ≤ 2 * α / ((1 + 1 / ((n : ℝ) + 1)) - 1) := by
        rw [add_sub_cancel_left]; positivity
      have h1 := ev_le_one hR.cst hn hx
      have h2 := ev_pos ρ (2 * α / ((1 + 1 / ((n : ℝ) + 1)) - 1)) (X T.toNNReal ω)
      rw [Real.norm_of_nonneg (mul_nonneg (hZ.nn ω) (by linarith))]
      exact mul_le1 (hZ.le ω) (by linarith) (by linarith)
    · refine Tendsto.const_mul _ ?_
      have hx := hR.sol.mem T.toNNReal ω
      by_cases h1 : X T.toNNReal ω = 1
      · have h2 : vv ρ (X T.toNNReal ω) = 0 := by
          unfold vv; rw [(hR.cst.freq_eq_one_iff hx).2 h1, sub_self]
        have h3 : ind {1}ᶜ (X T.toNNReal ω) = 0 := by simp [ind, h1]
        simp only [ev, h2, h3]
        simp
      · have h2 : 0 < vv ρ (X T.toNNReal ω) := by
          refine lt_of_le_of_ne (vv_bounds hR.cst hx).1 fun h => h1 ?_
          refine (hR.cst.freq_eq_one_iff hx).1 ?_
          unfold vv at h; linarith
        have h3 : ind {1}ᶜ (X T.toNNReal ω) = 1 := by simp [ind, h1]
        rw [h3]
        have h4 : Tendsto (fun n : ℕ => ev ρ (2 * α / ((1 + 1 / ((n : ℝ) + 1)) - 1))
            (X T.toNNReal ω)) atTop (𝓝 0) := by
          have h5 : ∀ n : ℕ, ev ρ (2 * α / ((1 + 1 / ((n : ℝ) + 1)) - 1)) (X T.toNNReal ω) =
              Real.exp (-((2 * α * vv ρ (X T.toNNReal ω)) * ((n : ℝ) + 1))) := by
            intro n
            unfold ev
            congr 2
            rw [add_sub_cancel_left]
            field_simp
          simp only [h5]
          refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
          exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
            (by positivity)
        simpa using h4.const_sub 1
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have hn : (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact hR.extinct hδ hδ1 hn ht0 ht hZ

/-- **No early fixation.** -/
private theorem Run.nofix (hR : Run c B α μ b ρ ℱ P X) (j : Fin d)
    {t0 T : ℝ} (ht0 : 0 ≤ t0) (ht : t0 ≤ T) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) :
    Ex P X Z (ind {1}) T ≤ Real.exp (-(c / 2 * ((α + 1) * Real.exp (-((α + 1) * (T - t0)))))) +
      2 * Ex P X Z (fun x => x j) t0 := by
  have hα := hR.hα
  have hc := hR.cst.c_pos
  have ha : 0 < α + 1 := by linarith
  obtain ⟨g, g', hg, hg'c, hgT⟩ := th_ext (T := T) ha ha.le one_lt_two
  have key := hR.evc (TF.ev (ρ := ρ) hg hg'c) ht0 ht hZ (e := 0) le_rfl ?_
  · have h1 : Ex P X Z (ind {1}) T ≤ Ex P X Z (ev ρ (g T)) T := by
      obtain ⟨M, -, hM⟩ := cube_bdd (continuous_ev ρ (g T))
      refine hR.ex_mono' hZ (measurable_ind (measurableSet_singleton 1))
        (continuous_ev ρ _).measurable (fun x _ => ind_abs _ x) hM (fun x hx => ?_) T
      by_cases h2 : x = 1
      · have h3 : vv ρ x = 0 := by
          unfold vv; rw [(hR.cst.freq_eq_one_iff hx).2 h2, sub_self]
        have h4 : ev ρ (g T) x = 1 := by unfold ev; rw [h3]; simp
        rw [h4]; exact (ind_bounds _ _).2
      · have : ind {1} x = 0 := by simp [ind, h2]
        rw [this]; exact (ev_pos _ _ _).le
    set θ : ℝ := (α + 1) * Real.exp (-((α + 1) * (T - t0))) with hθ
    have hθ0 : 0 < θ := by positivity
    have h2 : θ ≤ g t0 := by
      rw [(hgT t0 ht).1]
      unfold th
      rw [le_div_iff₀ (th_den ha.le one_lt_two ht), hθ]
      have h3 : Real.exp (-((α + 1) * (T - t0))) * Real.exp ((α + 1) * (T - t0)) = 1 := by
        rw [← Real.exp_add]; simp
      have h4 := Real.exp_pos (-((α + 1) * (T - t0)))
      nlinarith
    have h3 : Ex P X Z (ev ρ (g t0)) t0 ≤ Ex P X Z (fun x => Real.exp (-(c / 2 * θ)) + 2 * x j)
        t0 := by
      refine hR.ex_mono hZ (continuous_ev ρ _) (by fun_prop) (fun x hx => ?_) _
      have hx0 : 0 ≤ x j := hx.1 j
      rcases le_or_gt (x j) (1 / 2) with h4 | h4
      · have h5 := hR.cst.mul_le_compl hx j
        have h6 : c / 2 ≤ vv ρ x := by unfold vv; nlinarith
        have h7 : ev ρ (g t0) x ≤ Real.exp (-(c / 2 * θ)) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul h2 h6 (by positivity) (hθ0.le.trans h2)
          linarith
        linarith
      · have := ev_le_one hR.cst (hθ0.le.trans h2) hx
        have := Real.exp_pos (-(c / 2 * θ))
        linarith
    have h4 := hR.ex_add hZ (f := fun _ => Real.exp (-(c / 2 * θ))) (g := fun x => 2 * x j)
      continuous_const (by fun_prop) t0
    have h5 := hR.ex_le_const' hZ (f := fun _ => Real.exp (-(c / 2 * θ))) continuous_const
      (Real.exp_pos _).le (fun _ _ => le_rfl) t0
    rw [h4, ex_const_mul] at h3
    linarith
  intro r hr x hx h0
  have hrT : r ≤ T := hr.2.le
  have hθ := th_pos ha ha.le one_lt_two hrT
  obtain ⟨h1, h2⟩ := hgT r hrT
  rw [hR.cst.gen_ev, h1, h2, div_self ha.ne', one_mul]
  set θ := th (α + 1) (α + 1) 2 T r with hθd
  have hs := hR.cst.freq_pos hx h0
  have h3 := mul_cth_le (mul_pos hα hs)
  have hct := cth_nonneg (mul_pos hα hs).le
  have hs1 := hR.cst.freq_le_one hx
  have hV0 := (vv_bounds hR.cst hx).1
  have h4 := hR.cst.het_le (x := x)
  change het ρ x ≤ weightedFreq ρ x * vv ρ x at h4
  have h5 : α * cth (α * weightedFreq ρ x) * het ρ x ≤ (α + 1) * vv ρ x := by
    calc _ ≤ α * cth (α * weightedFreq ρ x) * (weightedFreq ρ x * vv ρ x) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hα.le hct)
      _ = α * weightedFreq ρ x * cth (α * weightedFreq ρ x) * vv ρ x := by ring
      _ ≤ (α * weightedFreq ρ x + 1) * vv ρ x := mul_le_mul_of_nonneg_right h3 hV0
      _ ≤ (α + 1) * vv ρ x := by
          refine mul_le_mul_of_nonneg_right ?_ hV0
          nlinarith
  have h6 : het ρ x ≤ vv ρ x := by nlinarith
  have h7 : θ * (α * cth (α * weightedFreq ρ x) * het ρ x) + θ ^ 2 / 2 * het ρ x ≤
      (θ * (α + 1) + θ ^ 2 / 2) * vv ρ x := by
    have h8 := mul_le_mul_of_nonneg_left h5 hθ.le
    have h9 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ θ ^ 2 / 2)
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 (ev_pos ρ θ x).le
  linarith

/-- Mean growth of one colony. -/
private theorem Run.mean_le (hR : Run c B α μ b ρ ℱ P X) (j : Fin d)
    {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (ht : t0 ≤ t1) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) :
    Ex P X Z (fun x => x j) t1 ≤
      Real.exp (α * (t1 - t0)) * (Ex P X Z (fun x => x j) t0 + (1 / c + μ * B) / α) := by
  have := hR.prob
  have hα := hR.hα
  have hc := hR.cst.c_pos
  have hB := hR.cst.B_pos
  have hμ := hR.hμ
  have hsm : ContDiff ℝ 2 fun x : Fin d → ℝ => x j := by fun_prop
  have he : 0 ≤ 1 / c + μ * B := by positivity
  have hg : ∀ x : Fin d → ℝ, gen α μ b ρ (fun x => x j) x = conditionedDrift α μ b ρ x j := by
    intro x
    have h1 : (fun x : Fin d → ℝ => x j) = aff 0 (Pi.single j 1) := by
      funext x; simp [aff, Pi.single_apply]
    rw [h1, gen_aff]
    simp [Pi.single_apply]
  have := hR.sol.evolve hR.cst hR.hα hR.hμ hR.ne (TF.const hsm) ht0 ht hZ.sm hZ.nn hZ.le α
    (e := 1 / c + μ * B) (g := fun _ _ => 1 / c + μ * B) (fun _ => continuous_const)
    (fun r _ x hx h0 => by
      rw [hg, zero_add]
      exact hR.cst.drift_le hα hμ hx h0 j)
    (fun r _ => hR.ex_le_const' hZ continuous_const he (fun _ _ => le_rfl) r)
  exact this.trans (gronwall_pos hα he)

end Final

section Founder

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → Fin d → ℝ}

private theorem exp_lt1 {x : ℝ} (h : x < 0) : Real.exp x < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h

private theorem pd_has {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (i : Fin d)
    (x : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ))) (partialDeriv f i x) 0 := by
  have h : DifferentiableAt ℝ (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ))) 0 :=
    (hf _).comp (0 : ℝ) (by fun_prop)
  exact h.hasDerivAt

private theorem diff_pd {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin d) :
    Differentiable ℝ (partialDeriv f i) := by
  rw [MetaMathlibExt.partialDeriv_eq_fderiv_apply_of_differentiable f i
    (hf.differentiable two_ne_zero)]
  exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).clm_apply
    (differentiable_const _)

private theorem pd_mul {f g : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin d) : partialDeriv (fun x => f x * g x) i =
      fun x => partialDeriv f i x * g x + f x * partialDeriv g i x := by
  funext x
  refine pd_of (((pd_has hf i x).mul (pd_has hg i x)).congr_deriv ?_)
  simp

private theorem pd_add {f g : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin d) : partialDeriv (fun x => f x + g x) i =
      fun x => partialDeriv f i x + partialDeriv g i x := by
  funext x
  exact pd_of ((pd_has hf i x).add (pd_has hg i x))

private theorem pd_sum {κ : Type*} (S : Finset κ) {f : κ → (Fin d → ℝ) → ℝ}
    (hf : ∀ m, Differentiable ℝ (f m)) (i : Fin d) :
    partialDeriv (fun x => ∑ m ∈ S, f m x) i = fun x => ∑ m ∈ S, partialDeriv (f m) i x := by
  funext x
  exact pd_of (HasDerivAt.fun_sum fun m _ => pd_has (hf m) i x)

private theorem gen_sum {κ : Type*} (S : Finset κ) {f : κ → (Fin d → ℝ) → ℝ}
    (hf : ∀ m, ContDiff ℝ 2 (f m)) (x : Fin d → ℝ) :
    gen α μ b ρ (fun x => ∑ m ∈ S, f m x) x = ∑ m ∈ S, gen α μ b ρ (f m) x := by
  unfold gen wfGenerator
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_sum S (fun m => (hf m).differentiable two_ne_zero), pd_sum S (fun m => diff_pd (hf m) i),
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

private theorem gen_mul {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : Fin d → ℝ) : gen α μ b ρ (fun x => f x * g x) x =
      f x * gen α μ b ρ g x + g x * gen α μ b ρ f x +
        ∑ i, x i * (1 - x i) / ρ i * (partialDeriv f i x * partialDeriv g i x) := by
  unfold gen wfGenerator
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := hf.differentiable two_ne_zero
  have h2 := hg.differentiable two_ne_zero
  have h3 := diff_pd hf i
  have h4 := diff_pd hg i
  rw [pd_mul h1 h2, pd_add (f := fun x => partialDeriv f i x * g x)
    (g := fun x => f x * partialDeriv g i x) (h3.mul h2) (h1.mul h4), pd_mul h3 h2, pd_mul h1 h4]
  have h5 : x i * (1 - x i) / ρ i = 2 * (x i * (1 - x i) / (2 * ρ i)) := by
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  rw [h5]
  ring

private theorem TF.mul {F Ft G Gt : ℝ → (Fin d → ℝ) → ℝ} (h : TF F Ft) (h' : TF G Gt) :
    TF (fun t x => F t x * G t x) (fun t x => Ft t x * G t x + F t x * Gt t x) :=
  ⟨fun t => (h.smooth t).mul (h'.smooth t), h.cont.mul h'.cont,
    fun t x => (h.deriv t x).mul (h'.deriv t x),
    (h.deriv_cont.mul h'.cont).add (h.cont.mul h'.deriv_cont)⟩

private theorem TF.aff {k : ℝ} {w w' : ℝ → Fin d → ℝ}
    (hw : ∀ t i, HasDerivAt (fun t => w t i) (w' t i) t) (hw' : ∀ i, Continuous fun t => w' t i) :
    TF (fun t x => StructuredSweepFixationWanted.aff k (w t) x)
      (fun t x => StructuredSweepFixationWanted.aff 0 (w' t) x) := by
  have hwc : ∀ i, Continuous fun t => w t i := fun i =>
    continuous_iff_continuousAt.2 fun t => (hw t i).continuousAt
  have hs : ∀ (k : ℝ) {v : ℝ → Fin d → ℝ}, (∀ i, Continuous fun t => v t i) →
      Continuous (Function.uncurry fun t x => StructuredSweepFixationWanted.aff k (v t) x) := by
    intro k v hv
    refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
    exact ((hv i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  refine ⟨fun t => smooth_aff _ _, hs k hwc, fun t x => ?_, hs 0 hw'⟩
  have := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hw t i).mul_const (x i)).const_add k
  refine this.congr_deriv ?_
  simp [StructuredSweepFixationWanted.aff]

/-- Truncated geometric series replacing `1 / h`. -/
private noncomputable def psi (ρ : Fin d → ℝ) (α : ℝ) (N : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, es ρ 0 (2 * α * m) x

private theorem es_pow (ρ : Fin d → ℝ) (α : ℝ) (m : ℕ) (x : Fin d → ℝ) :
    es ρ 0 (2 * α * m) x = Real.exp (-(2 * (α * weightedFreq ρ x))) ^ m := by
  unfold es
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private theorem smooth_es (ρ : Fin d → ℝ) (a l : ℝ) : ContDiff ℝ 2 (es ρ a l) := by
  rw [es_eq]; exact smooth_lexp _ _

private theorem smooth_psi (ρ : Fin d → ℝ) (α : ℝ) (N : ℕ) : ContDiff ℝ 2 (psi ρ α N) := by
  unfold psi
  exact ContDiff.sum fun m _ => smooth_es _ _ _

private theorem geo1 (q : ℝ) (N : ℕ) :
    q * ∑ m ∈ Finset.range N, q ^ m - (1 - q) * ∑ m ∈ Finset.range N, (m : ℝ) * q ^ m =
      N * q ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast
    rw [pow_succ]
    linear_combination ih

private theorem geo2 (q : ℝ) (N : ℕ) :
    (1 - q) * ∑ m ∈ Finset.range N, (m : ℝ) ^ 2 * q ^ m -
      (1 + q) * ∑ m ∈ Finset.range N, (m : ℝ) * q ^ m = -(N * (N - 1) * q ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast
    rw [pow_succ]
    linear_combination ih

private theorem cth_eq (u : ℝ) : cth u = (1 + Real.exp (-(2 * u))) / (1 - Real.exp (-(2 * u))) := by
  unfold cth
  have h : Real.exp (-(2 * u)) = (Real.exp (2 * u))⁻¹ := Real.exp_neg _
  have h0 := (Real.exp_pos (2 * u)).ne'
  rw [h]
  rw [← mul_div_mul_left (1 + (Real.exp (2 * u))⁻¹) _ h0]
  congr 1 <;> field_simp

private theorem Cst.gen_psi (hc : Cst b ρ c B) {x : Fin d → ℝ} (hs : 0 < α * weightedFreq ρ x)
    (N : ℕ) : gen α μ b ρ (psi ρ α N) x = -(2 * α ^ 2 * het ρ x * (N * (N - 1) *
      Real.exp (-(2 * (α * weightedFreq ρ x))) ^ N /
        (1 - Real.exp (-(2 * (α * weightedFreq ρ x)))))) := by
  unfold psi
  rw [gen_sum _ fun m => smooth_es _ _ _]
  simp only [hc.gen_es, es_pow]
  rw [cth_eq]
  set q := Real.exp (-(2 * (α * weightedFreq ρ x))) with hq
  have hq1 : 1 - q ≠ 0 := by
    have : q < 1 := exp_lt1 (by linarith)
    exact (sub_pos.2 this).ne'
  have h2 := geo2 q N
  have h3 : ∑ m ∈ Finset.range N, q ^ m * (-(2 * α * m * (α * ((1 + q) / (1 - q)) * het ρ x)) +
      (2 * α * m) ^ 2 / 2 * het ρ x) = 2 * α ^ 2 * het ρ x / (1 - q) *
        ((1 - q) * ∑ m ∈ Finset.range N, (m : ℝ) ^ 2 * q ^ m -
          (1 + q) * ∑ m ∈ Finset.range N, (m : ℝ) * q ^ m) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
    ring
  rw [h3, h2]
  field_simp

private theorem pd_psi (ρ : Fin d → ℝ) (α : ℝ) (N : ℕ) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv (psi ρ α N) i x = -(2 * α * ρ i * ∑ m ∈ Finset.range N,
      (m : ℝ) * Real.exp (-(2 * (α * weightedFreq ρ x))) ^ m) := by
  unfold psi
  rw [pd_sum _ fun m => (smooth_es _ _ _).differentiable two_ne_zero]
  simp only
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := congrFun (pd_lexp 0 (fun i => 2 * α * m * ρ i) i) x
  rw [es_eq, h, ← es_eq, es_pow]
  ring

private theorem gen_zero (f : (Fin d → ℝ) → ℝ) : gen α μ b ρ f 0 = 0 := by
  unfold gen wfGenerator
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [conditionedDrift]

private theorem Cst.gen_psi_le (hc : Cst b ρ c B) (hα : 0 < α) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (N : ℕ) : gen α μ b ρ (psi ρ α N) x ≤ 0 := by
  by_cases h0 : x = 0
  · rw [h0, gen_zero]
  have hs := mul_pos hα (hc.freq_pos hx h0)
  rw [hc.gen_psi hs]
  have hq1 : Real.exp (-(2 * (α * weightedFreq ρ x))) < 1 := exp_lt1 (by linarith)
  have hq2 := sub_pos.2 hq1
  have hR0 := hc.het_nonneg hx
  have hN : 0 ≤ (N : ℝ) * (N - 1) := by
    rcases N with _ | N
    · simp
    · push_cast; rw [add_sub_cancel_right]; positivity
  have := Real.exp_pos (-(2 * (α * weightedFreq ρ x)))
  have : 0 ≤ 2 * α ^ 2 * het ρ x * (N * (N - 1) * Real.exp (-(2 * (α * weightedFreq ρ x))) ^ N /
      (1 - Real.exp (-(2 * (α * weightedFreq ρ x))))) :=
    mul_nonneg (mul_nonneg (by positivity) hR0)
      (div_nonneg (mul_nonneg hN (pow_nonneg this.le _)) hq2.le)
  linarith

private theorem psi_le (_hc : Cst b ρ c B) {x : Fin d → ℝ}
    (hs : 0 < α * weightedFreq ρ x) (N : ℕ) :
    psi ρ α N x ≤ 1 / (1 - Real.exp (-(2 * (α * weightedFreq ρ x)))) := by
  unfold psi
  simp only [es_pow]
  have hq1 : Real.exp (-(2 * (α * weightedFreq ρ x))) < 1 := exp_lt1 (by linarith)
  have hq0 := Real.exp_pos (-(2 * (α * weightedFreq ρ x)))
  rw [one_div]
  exact (Summable.sum_le_tsum _ (fun _ _ => by positivity)
    (summable_geometric_of_lt_one hq0.le hq1)).trans_eq (tsum_geometric_of_lt_one hq0.le hq1)

/-- For each fixed time `t`, a solution started away from `0` is almost surely nonzero at `t`. -/
private theorem Sol.ne_zero [IsProbabilityMeasure P] (hX : Sol α μ b ρ ℱ P X) (hc : Cst b ρ c B)
    (hα : 0 < α) (hμ : 0 ≤ μ) {y : Fin d → ℝ} (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy0 : y ≠ 0)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = y) (t : ℝ≥0) : ∀ᵐ ω ∂P, X t ω ≠ 0 := by
  have hs := mul_pos hα (hc.freq_pos hy hy0)
  set C := 1 / (1 - Real.exp (-(2 * (α * weightedFreq ρ y)))) with hC
  have h1 : ∀ N : ℕ, ∫ ω, psi ρ α N (X t ω) ∂P ≤ C := by
    intro N
    have hsm := smooth_psi ρ α N
    have h2 := hX.wincr hc hα hμ hsm (s := 0) (t := t) bot_le (Z := fun _ => 1)
      stronglyMeasurable_const
      (C := 1) (fun _ => by simp)
    have h3 : ∫ ω, (1 : ℝ) * (∫ r in ((0 : ℝ≥0) : ℝ)..t,
        gen α μ b ρ (psi ρ α N) (X r.toNNReal ω)) ∂P ≤ 0 := by
      refine integral_nonpos fun ω => ?_
      simp only [one_mul, NNReal.coe_zero, Pi.zero_apply]
      have h4 := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := t) t.2
        (hX.gen_ii hc hα hμ hsm ω 0 t) (intervalIntegrable_const (c := (0 : ℝ)))
        fun u _ => hc.gen_psi_le hα (hX.mem _ ω) N
      simpa using h4
    have i1 : ∀ u, Integrable (fun ω => psi ρ α N (X u ω)) P := fun u => by
      simpa using hX.int (Z := fun _ => 1) stronglyMeasurable_const (C := 1) (fun _ => by simp)
        hsm.continuous u
    rw [← h2] at h3
    simp only [one_mul] at h3
    rw [integral_sub (i1 t) (i1 0)] at h3
    have h5 : ∫ ω, psi ρ α N (X 0 ω) ∂P = psi ρ α N y := by
      rw [integral_congr_ae (g := fun _ => psi ρ α N y)]
      · simp
      · filter_upwards [h0] with ω hω using by rw [hω]
    have := psi_le hc hs N
    linarith
  have hms : MeasurableSet {ω | X t ω = 0} := (hX.sm t).measurable (measurableSet_singleton 0)
  have h2 : ∀ N : ℕ, N * P.real {ω | X t ω = 0} ≤ C := by
    intro N
    refine le_trans ?_ (h1 N)
    have h3 : (N : ℝ) * P.real {ω | X t ω = 0} =
        ∫ ω, {ω | X t ω = 0}.indicator (fun _ => (N : ℝ)) ω ∂P := by
      rw [integral_indicator_const _ hms, smul_eq_mul, mul_comm]
    rw [h3]
    refine integral_mono ((integrable_const _).indicator hms) ?_ fun ω => ?_
    · simpa using hX.int (Z := fun _ => 1) stronglyMeasurable_const (C := 1) (fun _ => by simp)
        (smooth_psi ρ α N).continuous t
    · by_cases h4 : X t ω = 0
      · rw [Set.indicator_of_mem (by exact h4), h4]
        simp [psi, es, weightedFreq]
      · rw [Set.indicator_of_notMem (by exact h4)]
        exact Finset.sum_nonneg fun m _ => (Real.exp_pos _).le
  have h3 : P.real {ω | X t ω = 0} = 0 := by
    by_contra h4
    have h5 : 0 < P.real {ω | X t ω = 0} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h4)
    obtain ⟨N, hN⟩ := exists_nat_gt (C / P.real {ω | X t ω = 0})
    rw [div_lt_iff₀ h5] at hN
    exact absurd (h2 N) (not_le.2 hN)
  rw [measureReal_eq_zero_iff] at h3
  exact ae_iff.2 (by simpa using h3)

/-- The pointwise inequality behind the moment bound. -/
private theorem Run.founder_pt (hR : Run c B α μ b ρ ℱ P X) {w w' : Fin d → ℝ} {M : ℝ}
    (hM : 0 ≤ M) {N : ℕ} (hN : 0 < N) (hw0 : ∀ i, 0 ≤ w i ∧ w i ≤ M) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hx0 : x ≠ 0)
    (hle : ∑ i, (w' i * x i + α * (w i * x i) + μ * (w i * mg b x i)) ≤ 0) :
    aff 0 w' x * psi ρ α (N + 1) x + aff (M / (α * c) * (1 / (N : ℝ))) w x * 0 +
      gen α μ b ρ (fun x => aff (M / (α * c) * (1 / (N : ℝ))) w x * psi ρ α (N + 1) x) x ≤ 0 := by
  have hα := hR.hα
  have hc := hR.cst.c_pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set k : ℝ := M / (α * c) * (1 / (N : ℝ)) with hk
  have hs := mul_pos hα (hR.cst.freq_pos hx hx0)
  have hct := cth_eq (α * weightedFreq ρ x)
  rw [gen_mul (smooth_aff _ _) (smooth_psi _ _ _), gen_aff]
  have hG := hR.cst.gen_psi (μ := μ) hs (N + 1)
  set q := Real.exp (-(2 * (α * weightedFreq ρ x))) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : 0 < 1 - q := sub_pos.2 (exp_lt1 (by linarith))
  set S0 := psi ρ α (N + 1) x with hS0
  have hS0' : S0 = ∑ m ∈ Finset.range (N + 1), q ^ m := by
    rw [hS0]; unfold psi; simp only [es_pow, ← hq]
  have hS0p : 0 ≤ S0 := by rw [hS0']; positivity
  set S1 := ∑ m ∈ Finset.range (N + 1), (m : ℝ) * q ^ m with hS1
  have hgeo := geo1 q (N + 1)
  rw [← hS0', ← hS1] at hgeo
  set H := ∑ i, w i * (x i * (1 - x i)) with hH
  have hHR : H ≤ M / c * het ρ x := by
    rw [hH, het, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : 0 ≤ x i * (1 - x i) := mul_nonneg (hx.1 i) (sub_nonneg.2 (hx.2 i))
    have h2 : w i ≤ M / c * ρ i := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      have h3 := (hw0 i).2
      have h4 := hR.cst.c_le i
      nlinarith
    have := mul_le_mul_of_nonneg_right h2 h1
    linarith
  have hE : (∑ i, w i * conditionedDrift α μ b ρ x i) =
      α * cth (α * weightedFreq ρ x) * H + μ * ∑ i, w i * mg b x i := by
    rw [hH, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conditionedDrift_eq]; ring
  have hcr : (∑ i, x i * (1 - x i) / ρ i * (partialDeriv (aff k (w)) i x *
      partialDeriv (psi ρ α (N + 1)) i x)) = -(2 * α * S1 * H) := by
    rw [hH, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_aff, pd_psi, ← hq, ← hS1]
    have := (hR.cst.rho_pos i).ne'
    field_simp
  rw [hE, hcr, mul_zero, add_zero]
  have hdr := hle
  have hdr' : aff 0 (w') x + α * H + μ * ∑ i, w i * mg b x i ≤ 0 := by
    refine le_trans ?_ hdr
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : H ≤ ∑ i, w i * x i := Finset.sum_le_sum fun i _ => by
      have h2 := (hw0 i).1
      have h3 : x i * (1 - x i) ≤ x i := by
        have h4 : 0 ≤ x i := hx.1 i
        nlinarith
      exact mul_le_mul_of_nonneg_left h3 h2
    have h2 := mul_le_mul_of_nonneg_left h1 hα.le
    unfold aff
    linarith
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i).1
    (mul_nonneg (hx.1 i) (sub_nonneg.2 (hx.2 i)))
  have hkaff : k ≤ aff k (w) x := by
    unfold aff
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      mul_nonneg (hw0 i).1 (hx.1 i)
    linarith
  have hsel : S0 * (α * cth (α * weightedFreq ρ x)) - 2 * α * S1 =
      α * S0 + 2 * α * ((N + 1 : ℕ) * q ^ (N + 1) / (1 - q)) := by
    rw [hct, ← hgeo]
    field_simp
    ring
  set E := q ^ (N + 1) / (1 - q) with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hGle : aff k (w) x * gen α μ b ρ (psi ρ α (N + 1)) x ≤
      k * -(2 * α ^ 2 * het ρ x * ((N + 1) * N * E)) := by
    have h1 : gen α μ b ρ (psi ρ α (N + 1)) x =
        -(2 * α ^ 2 * het ρ x * ((N + 1) * N * E)) := by
      rw [hG, hEdef]; push_cast; ring
    rw [h1]
    have h2 : 0 ≤ 2 * α ^ 2 * het ρ x * ((N + 1) * N * E) := by
      have := hR.cst.het_nonneg hx
      positivity
    have h3 := mul_le_mul_of_nonneg_right hkaff h2
    linarith
  have hfin : 2 * α * ((N + 1) * E) * H ≤ k * (2 * α ^ 2 * het ρ x * ((N + 1) * N * E)) := by
    have h1 : k * (2 * α ^ 2 * het ρ x * ((N + 1) * N * E)) =
        2 * α * ((N + 1) * E) * (M / c * het ρ x) := by
      rw [hk]; field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left hHR (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hdr' hS0p
  have h2 : S0 * (α * cth (α * weightedFreq ρ x) * H) - 2 * α * S1 * H =
      α * S0 * H + 2 * α * ((N + 1) * E) * H := by
    have h3 : 2 * α * ((N + 1) * E) = 2 * α * ((N + 1 : ℕ) * q ^ (N + 1) / (1 - q)) := by
      rw [hEdef]; push_cast; ring
    rw [h3]
    linear_combination H * hsel
  linarith

/-- **Moment bound for one founder of positive mass.** -/
private theorem Run.founder (hR : Run c B α μ b ρ ℱ P X) {ι : Fin d} {ε : ℝ} (hε : 0 < ε)
    (_hε1 : ε ≤ 1) (h0 : ∀ᵐ ω ∂P, X 0 ω = Pi.single ι ε) {w w' : ℝ → Fin d → ℝ} {M t : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hw : ∀ t i, HasDerivAt (fun t => w t i) (w' t i) t) (hw' : ∀ i, Continuous fun t => w' t i)
    (hw0 : ∀ r ∈ Set.Icc 0 t, ∀ i, 0 ≤ w r i ∧ w r i ≤ M)
    (hle : ∀ r ∈ Set.Icc 0 t, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
      ∑ i, (w' r i * x i + α * (w r i * x i) + μ * (w r i * mg b x i)) ≤ 0) :
    Ex P X (fun _ => 1) (aff 0 (w t)) t ≤
      w 0 ι * ε / (1 - Real.exp (-(2 * (α * (ε * ρ ι))))) := by
  have := hR.prob
  have hα := hR.hα
  have hc := hR.cst.c_pos
  have hρι := hR.cst.rho_pos ι
  have hαε : 0 < α * (ε * ρ ι) := by positivity
  set y : Fin d → ℝ := Pi.single ι ε with hy
  have hsy : weightedFreq ρ y = ε * ρ ι := by
    simp [weightedFreq, hy, Pi.single_apply]
  set C := 1 / (1 - Real.exp (-(2 * (α * (ε * ρ ι))))) with hC
  have hq1 : Real.exp (-(2 * (α * (ε * ρ ι)))) < 1 := exp_lt1 (by linarith)
  have hC0 : 0 ≤ C := by have := sub_pos.2 hq1; positivity
  have key : ∀ N : ℕ, 0 < N → Ex P X (fun _ => 1) (aff 0 (w t)) t ≤
      (M / (α * c) * (1 / (N : ℝ)) + w 0 ι * ε) * C := by
    intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    set k : ℝ := M / (α * c) * (1 / (N : ℝ)) with hk
    have hk0 : 0 ≤ k := by positivity
    have h1 := hR.evc ((TF.aff (k := k) hw hw').mul (TF.const (smooth_psi ρ α (N + 1)))) le_rfl ht
      (Wt.one 0) (e := 0) le_rfl ?_
    · have h2 : Ex P X (fun _ => 1) (fun x => aff k (w 0) x * psi ρ α (N + 1) x) 0 ≤
          (k + w 0 ι * ε) * C := by
        have h3 : Ex P X (fun _ => 1) (fun x => aff k (w 0) x * psi ρ α (N + 1) x) 0 =
            aff k (w 0) y * psi ρ α (N + 1) y := by
          unfold Ex
          rw [integral_congr_ae (g := fun _ => aff k (w 0) y * psi ρ α (N + 1) y)]
          · simp
          · filter_upwards [h0] with ω hω using by rw [Real.toNNReal_zero, hω, one_mul]
        have h4 : aff k (w 0) y = k + w 0 ι * ε := by simp [aff, hy, Pi.single_apply]
        rw [h3, h4]
        refine mul_le_mul_of_nonneg_left ?_
          (add_nonneg hk0 (mul_nonneg (hw0 0 ⟨le_rfl, ht⟩ ι).1 hε.le))
        have := psi_le (α := α) (x := y) hR.cst (by rw [hsy]; exact hαε) (N + 1)
        rwa [hsy] at this
      have h3 : Ex P X (fun _ => 1) (aff 0 (w t)) t ≤
          Ex P X (fun _ => 1) (fun x => aff k (w t) x * psi ρ α (N + 1) x) t := by
        refine hR.ex_mono (Wt.one (ℱ := ℱ) 0) (smooth_aff _ _).continuous
          ((smooth_aff _ _).continuous.mul (smooth_psi _ _ _).continuous) (fun x hx => ?_) t
        have h4 : 0 ≤ aff 0 (w t) x := by
          unfold aff
          rw [zero_add]
          exact Finset.sum_nonneg fun i _ => mul_nonneg (hw0 t ⟨ht, le_rfl⟩ i).1 (hx.1 i)
        have h5 : aff k (w t) x = k + aff 0 (w t) x := by unfold aff; ring
        have h6 : 1 ≤ psi ρ α (N + 1) x := by
          unfold psi
          rw [Finset.sum_range_succ']
          have h7 : es ρ 0 (2 * α * ((0 : ℕ) : ℝ)) x = 1 := by simp [es]
          rw [h7]
          have := Finset.sum_nonneg fun m (_ : m ∈ Finset.range N) =>
            (Real.exp_pos (-(0 + 2 * α * ((m + 1 : ℕ) : ℝ) * weightedFreq ρ x))).le
          unfold es
          linarith
        change aff 0 (w t) x ≤ aff k (w t) x * psi ρ α (N + 1) x
        rw [h5]
        have h8 := mul_le_mul_of_nonneg_left h6 (add_nonneg hk0 h4)
        linarith
      simp only [zero_mul, add_zero] at h1
      exact h3.trans (h1.trans h2)
    · exact fun r hr x hx hx0 => hR.founder_pt hM hN (hw0 r ⟨hr.1, hr.2.le⟩) hx hx0
        (hle r ⟨hr.1, hr.2.le⟩ x hx)
  have hlim : Tendsto (fun N : ℕ => (M / (α * c) * (1 / (N : ℝ)) + w 0 ι * ε) * C) atTop
      (𝓝 ((M / (α * c) * 0 + w 0 ι * ε) * C)) :=
    ((tendsto_one_div_atTop_nhds_zero_nat.const_mul _).add_const _).mul_const _
  have h1 := ge_of_tendsto hlim (by
    filter_upwards [eventually_gt_atTop 0] with N hN using key N hN)
  refine h1.trans_eq ?_
  rw [hC]
  ring

end Founder

section Levels

/-- Levels of a graph seen from a root: `m k` is the first step at which `k` is reached. -/
private structure Lv (a : Fin d → Fin d → ℝ) (ι : Fin d) (m : Fin d → ℕ) : Prop where
  zero : m ι = 0
  pre : ∀ k, k ≠ ι → ∃ i, i ≠ k ∧ 0 < a i k ∧ m i + 1 = m k
  step : ∀ i k, i ≠ k → 0 < a i k → m k ≤ m i + 1
  reach : ∀ k n, k ∈ reachSet a ι n ↔ m k ≤ n

private theorem exists_lv {a : Fin d → Fin d → ℝ} {ι : Fin d}
    (h : ∀ j, Relation.ReflTransGen (fun k l => k ≠ l ∧ 0 < a k l) ι j) : ∃ m, Lv a ι m := by
  classical
  obtain ⟨N, hN⟩ := exists_reachSet_eq_univ h
  have hex : ∀ k, ∃ n, k ∈ reachSet a ι n := fun k => ⟨N, by rw [hN]; exact Set.mem_univ k⟩
  have hr : ∀ k n, k ∈ reachSet a ι n ↔ Nat.find (hex k) ≤ n := fun k n =>
    ⟨fun hk => Nat.find_min' (hex k) hk,
      fun hk => reachSet_mono a ι hk (Nat.find_spec (hex k))⟩
  have hs : ∀ i k, i ≠ k → 0 < a i k → Nat.find (hex k) ≤ Nat.find (hex i) + 1 :=
    fun i k hik hp => (hr k _).1 (Or.inr ⟨i, Nat.find_spec (hex i), hik, hp⟩)
  refine ⟨fun k => Nat.find (hex k), ?_, ?_, hs, hr⟩
  · exact Nat.le_zero.1 ((hr ι 0).1 rfl)
  · intro k hk
    have h1 := Nat.find_spec (hex k)
    obtain ⟨n, hn⟩ : ∃ n, Nat.find (hex k) = n + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => hk ?_
      rw [h0] at h1
      exact h1
    rw [hn] at h1
    rcases h1 with h1 | ⟨i, hi, hik, hp⟩
    · have := (hr k n).1 h1
      omega
    · refine ⟨i, hik, hp, ?_⟩
      have h2 := (hr i n).1 hi
      have h3 := hs i k hik hp
      simp only [hn] at h3 ⊢
      omega

private theorem Lv.steps {a : Fin d → Fin d → ℝ} {ι : Fin d} {m : Fin d → ℕ} (h : Lv a ι m) :
    (∀ k, m k ≤ percolationSteps a ι) ∧ ∃ j, m j = percolationSteps a ι := by
  have hu : ∀ n, reachSet a ι n = Set.univ ↔ ∀ k, m k ≤ n := fun n => by
    rw [Set.eq_univ_iff_forall]
    exact forall_congr' fun k => h.reach k n
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨ι, Finset.mem_univ ι⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ m hne
  have h1 : IsLeast {n | reachSet a ι n = Set.univ} (m j) :=
    ⟨(hu _).2 fun k => hj k (Finset.mem_univ k), fun n hn => (hu n).1 hn j⟩
  have h2 : percolationSteps a ι = m j := h1.csInf_eq
  exact ⟨fun k => h2 ▸ hj k (Finset.mem_univ k), j, h2.symm⟩

end Levels

section FounderLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → Fin d → ℝ}

/-- One-time marginals pass to the founder limit. -/
private theorem limit_marginal {Ω' : Type} {m' : MeasurableSpace Ω'} {P' : ℝ → Measure Ω'}
    {Y : ℝ → ℝ≥0 → Ω' → Fin d → ℝ}
    (hY : ∀ ε, 0 < ε → ε ≤ 1 → ∀ t ω, Y ε t ω ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hX : ∀ t ω, X t ω ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (h : ∀ (n : ℕ) (τ : Fin n → ℝ≥0) (g : BoundedContinuousFunction (Fin n → Fin d → ℝ) ℝ),
      Tendsto (fun ε => ∫ ω, g (fun k => Y ε (τ k) ω) ∂(P' ε)) (𝓝[>] 0)
        (𝓝 (∫ ω, g (fun k => X (τ k) ω) ∂P)))
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (t : ℝ) :
    Tendsto (fun ε => Ex (P' ε) (Y ε) (fun _ => 1) f t) (𝓝[>] 0)
      (𝓝 (Ex P X (fun _ => 1) f t)) := by
  obtain ⟨M, hM0, hM⟩ := cube_bdd hf
  have hcl : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, max (-M) (min M (f x)) = f x := by
    intro x hx
    have := abs_le.1 (hM x hx)
    rw [min_eq_right this.2, max_eq_right this.1]
  let g : BoundedContinuousFunction (Fin 1 → Fin d → ℝ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y => max (-M) (min M (f (y 0))))
      (continuous_const.max (continuous_const.min (hf.comp (continuous_apply 0)))) M (fun y => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have h1 := h 1 (fun _ => t.toNNReal) g
  have h2 : ∫ ω, g (fun _ => X t.toNNReal ω) ∂P = Ex P X (fun _ => 1) f t := by
    unfold Ex
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [one_mul]
    exact hcl _ (hX _ ω)
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  unfold Ex
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [one_mul]
  exact hcl _ (hY ε hε.1 hε.2 _ ω)

/-- **Moment bound for the solution with founder in colony `ι`.** -/
private theorem Run.founder_limit (hR : Run c B α μ b ρ ℱ P X) {ι : Fin d}
    (hL : IsFounderLimit α μ b ρ ι P X) {w w' : ℝ → Fin d → ℝ} {M t : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hw : ∀ t i, HasDerivAt (fun t => w t i) (w' t i) t) (hw' : ∀ i, Continuous fun t => w' t i)
    (hw0 : ∀ r ∈ Set.Icc 0 t, ∀ i, 0 ≤ w r i ∧ w r i ≤ M)
    (hle : ∀ r ∈ Set.Icc 0 t, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
      ∑ i, (w' r i * x i + α * (w r i * x i) + μ * (w r i * mg b x i)) ≤ 0) :
    Ex P X (fun _ => 1) (aff 0 (w t)) t ≤ w 0 ι / (2 * α * ρ ι) := by
  obtain ⟨Ω', m', P', ℱ', Y, hY, hlim⟩ := hL
  have hρ := hR.cst.rho_pos ι
  have hα := hR.hα
  have h1 := limit_marginal (fun ε h0 h1 => (hY ε h0 h1).2.1.1) hR.sol.1 hlim
    (smooth_aff 0 (w t)).continuous t
  have h2 : Tendsto (fun ε : ℝ => w 0 ι * ((1 + 2 * α * ρ ι * ε) / (2 * α * ρ ι))) (𝓝[>] 0)
      (𝓝 (w 0 ι / (2 * α * ρ ι))) := by
    have : Continuous fun ε : ℝ => w 0 ι * ((1 + 2 * α * ρ ι * ε) / (2 * α * ρ ι)) := by fun_prop
    refine (this.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
    rw [mul_zero, add_zero, mul_one_div]
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  obtain ⟨hp, hs, h0⟩ := hY ε hε.1 hε.2
  have hy : (Pi.single ι ε : Fin d → ℝ) ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    constructor
    · exact Pi.single_nonneg.2 hε.1.le
    · intro i
      by_cases hi : i = ι
      · subst hi; simpa using hε.2
      · simp [hi]
  have hy0 : (Pi.single ι ε : Fin d → ℝ) ≠ 0 := by
    intro h
    have := congrFun h ι
    simp only [Pi.single_eq_same, Pi.zero_apply] at this
    exact hε.1.ne' this
  have hRY : Run c B α μ b ρ (ℱ' ε) (P' ε) (Y ε) :=
    ⟨hp, hs, hR.cst, hα, hR.hμ, fun r _ =>
      Sol.ne_zero hs hR.cst hα hR.hμ hy hy0 h0 _⟩
  refine (hRY.founder hε.1 hε.2 h0 ht hM hw hw' hw0 hle).trans ?_
  have hw00 := (hw0 0 ⟨le_rfl, ht⟩ ι).1
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hw00
  set y := 2 * α * ρ ι * ε with hyd
  have hypos : 0 < y := by have := hε.1; positivity
  have h3 : 2 * (α * (ε * ρ ι)) = y := by rw [hyd]; ring
  rw [h3]
  have h4 : y / (1 + y) ≤ 1 - Real.exp (-y) := by
    have h5 := Real.add_one_le_exp y
    have h6 : Real.exp (-y) ≤ 1 / (1 + y) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h7 : y / (1 + y) = 1 - 1 / (1 + y) := by field_simp; ring
    linarith
  have h8 : 0 < 1 - Real.exp (-y) := lt_of_lt_of_le (by positivity) h4
  rw [div_le_div_iff₀ h8 (by positivity)]
  have h9 : ε * (2 * α * ρ ι) = y / (1 + y) * (1 + y) := by
    rw [div_mul_cancel₀ _ (by positivity)]
    rw [hyd]; ring
  rw [h9, mul_comm (1 + y)]
  exact mul_le_mul_of_nonneg_right h4 (by positivity)

/-- **Mean of the total frequency** for a founder. -/
private theorem Run.founder_total (hR : Run c B α μ b ρ ℱ P X) {ι : Fin d}
    (hL : IsFounderLimit α μ b ρ ι P X) {t : ℝ} (ht : 0 ≤ t) (j : Fin d) :
    c * Ex P X (fun _ => 1) (fun x => x j) t ≤ Real.exp (α * t) / (2 * α) := by
  have hα := hR.hα
  have h1 := hR.founder_limit hL (w := fun r i => ρ i * Real.exp (α * (t - r)))
    (w' := fun r i => ρ i * (Real.exp (α * (t - r)) * (-α))) (M := Real.exp (α * t)) ht
    (Real.exp_pos _).le ?_ ?_ ?_ ?_
  · have h2 : (fun x : Fin d → ℝ => aff 0 (fun i => ρ i * Real.exp (α * (t - t))) x) =
        weightedFreq ρ := by
      funext x
      simp only [aff, sub_self, mul_zero, Real.exp_zero, mul_one, zero_add, weightedFreq]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h3 : ρ ι * Real.exp (α * (t - 0)) / (2 * α * ρ ι) = Real.exp (α * t) / (2 * α) := by
      have := (hR.cst.rho_pos ι).ne'
      rw [sub_zero]
      field_simp
    rw [h3] at h1
    refine le_trans ?_ h1
    rw [← ex_const_mul]
    change _ ≤ Ex P X (fun _ => 1)
      (fun x : Fin d → ℝ => aff 0 (fun i => ρ i * Real.exp (α * (t - t))) x) t
    rw [h2]
    exact hR.ex_mono (Wt.one (ℱ := ℱ) 0) (continuous_const.mul (continuous_apply j))
      (continuous_freq ρ) (fun x hx => hR.cst.mul_le_freq hx j) t
  · intro r i
    have h2 : HasDerivAt (fun r : ℝ => α * (t - r)) (-α) r := by
      simpa using ((hasDerivAt_id r).const_sub t).const_mul α
    exact h2.exp.const_mul (ρ i)
  · intro i
    fun_prop
  · intro r hr i
    have h2 := (hR.cst.rho_pos i).le
    refine ⟨by positivity, ?_⟩
    have h3 : Real.exp (α * (t - r)) ≤ Real.exp (α * t) :=
      Real.exp_le_exp.2 (by have := hr.1; nlinarith)
    calc ρ i * Real.exp (α * (t - r)) ≤ 1 * Real.exp (α * t) :=
          mul_le_mul (hR.cst.rho_le_one i) h3 (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _
  · intro r _ x _
    have h2 : ∀ i, ρ i * (Real.exp (α * (t - r)) * (-α)) * x i +
        α * (ρ i * Real.exp (α * (t - r)) * x i) + μ * (ρ i * Real.exp (α * (t - r)) * mg b x i) =
        μ * Real.exp (α * (t - r)) * (ρ i * mg b x i) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, hR.cst.sum_mg, mul_zero]

/-- **Mean frequency at level `m j`** for a founder. -/
private theorem Run.founder_level (hR : Run c B α μ b ρ ℱ P X) {ι : Fin d}
    (hL : IsFounderLimit α μ b ρ ι P X) {m : Fin d → ℕ} (hm0 : m ι = 0)
    (hm : ∀ i k, i ≠ k → 0 < b k i → m k ≤ m i + 1) {C : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ i, ∑ k ∈ Finset.univ.erase i, b k i ≤ C) {t : ℝ} (ht : 0 ≤ t)
    (hsmall : C * μ * t ≤ 1) (j : Fin d) :
    Ex P X (fun _ => 1) (fun x => x j) t ≤
      Real.exp ((α + C * μ) * t) * (C * μ * t) ^ m j / (2 * α * c) := by
  have hα := hR.hα
  have hμ := hR.hμ
  have hCμ : 0 ≤ C * μ := mul_nonneg hC hμ
  set β := α + C * μ with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hy : ∀ r ∈ Set.Icc 0 t, 0 ≤ C * μ * (t - r) ∧ C * μ * (t - r) ≤ 1 := fun r hr =>
    ⟨mul_nonneg hCμ (by linarith [hr.2]), by nlinarith [hr.1]⟩
  have h1 := hR.founder_limit hL
    (w := fun r i => Real.exp (β * (t - r)) * (C * μ * (t - r)) ^ (m j - m i))
    (w' := fun r i => Real.exp (β * (t - r)) * (-β) * (C * μ * (t - r)) ^ (m j - m i) +
      Real.exp (β * (t - r)) * (((m j - m i : ℕ) : ℝ) * (C * μ * (t - r)) ^ (m j - m i - 1) *
        (-(C * μ)))) (M := Real.exp (β * t)) ht (Real.exp_pos _).le ?_ ?_ ?_ ?_
  · have h3 : Ex P X (fun _ => 1) (fun x => x j) t ≤ Ex P X (fun _ => 1)
        (aff 0 fun i => Real.exp (β * (t - t)) * (C * μ * (t - t)) ^ (m j - m i)) t := by
      refine hR.ex_mono (Wt.one (ℱ := ℱ) 0) (continuous_apply j) (smooth_aff _ _).continuous
        (fun x hx => ?_) t
      unfold aff
      rw [zero_add]
      refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
        Real.exp (β * (t - t)) * (C * μ * (t - t)) ^ (m j - m i) * x i) (fun i _ => ?_)
        (Finset.mem_univ j))
      · simp
      · have := hx.1 i
        have h4 : 0 ≤ C * μ * (t - t) := by simp
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg h4 _)) this
    refine (h3.trans h1).trans ?_
    simp only [sub_zero, hm0]
    have hcι := hR.cst.c_le ι
    have hc := hR.cst.c_pos
    have h5 : 0 ≤ Real.exp (β * t) * (C * μ * t) ^ m j := by positivity
    exact div_le_div_of_nonneg_left h5 (by positivity) (by nlinarith)
  · intro r i
    have h2 : HasDerivAt (fun r : ℝ => β * (t - r)) (-β) r := by
      simpa using ((hasDerivAt_id r).const_sub t).const_mul β
    have h3 : HasDerivAt (fun r : ℝ => C * μ * (t - r)) (-(C * μ)) r := by
      simpa using ((hasDerivAt_id r).const_sub t).const_mul (C * μ)
    exact h2.exp.mul (h3.pow (m j - m i))
  · intro i
    fun_prop
  · intro r hr i
    obtain ⟨h2, h3⟩ := hy r hr
    refine ⟨by positivity, ?_⟩
    calc Real.exp (β * (t - r)) * (C * μ * (t - r)) ^ (m j - m i) ≤ Real.exp (β * t) * 1 :=
          mul_le_mul (Real.exp_le_exp.2 (by nlinarith [hr.1])) (pow_le_one₀ h2 h3)
            (by positivity) (Real.exp_pos _).le
      _ = _ := mul_one _
  · intro r hr x hx
    obtain ⟨hy0, hy1⟩ := hy r hr
    set y := C * μ * (t - r) with hyd
    set E := Real.exp (β * (t - r))
    have hE : 0 < E := Real.exp_pos _
    -- the migration part, reorganised by source colony
    have hmg : ∑ i, E * y ^ (m j - m i) * mg b x i ≤
        ∑ i, x i * ∑ k ∈ Finset.univ.erase i, b k i * (E * y ^ (m j - m k)) := by
      have h2 : ∀ i, E * y ^ (m j - m i) * mg b x i ≤
          ∑ k ∈ Finset.univ.erase i, E * y ^ (m j - m i) * (b i k * x k) := by
        intro i
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mg_eq_sub]
        have h3 : 0 ≤ ∑ k ∈ Finset.univ.erase i, b i k :=
          Finset.sum_nonneg fun k hk => hR.cst.nonneg i k (Finset.ne_of_mem_erase hk).symm
        have h4 := mul_nonneg h3 (hx.1 i)
        linarith
      refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
      have h5 : ∀ (g : Fin d → Fin d → ℝ),
          ∑ i, ∑ k ∈ Finset.univ.erase i, g i k = ∑ k, ∑ i ∈ Finset.univ.erase k, g i k := by
        intro g
        refine Finset.sum_comm' fun i k => ?_
        simp only [Finset.mem_univ, Finset.mem_erase, true_and, and_true]
        exact ne_comm
      rw [h5]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hcol : ∀ i, ∑ k ∈ Finset.univ.erase i, b k i * (E * y ^ (m j - m k)) ≤
        E * (C * (y ^ (m j - m i) + ((m j - m i : ℕ) : ℝ) * y ^ (m j - m i - 1))) := by
      intro i
      have h2 : ∀ k ∈ Finset.univ.erase i, b k i * (E * y ^ (m j - m k)) ≤
          b k i * (E * (y ^ (m j - m i) + ((m j - m i : ℕ) : ℝ) * y ^ (m j - m i - 1))) := by
        intro k hk
        have hki := Finset.ne_of_mem_erase hk
        rcases (hR.cst.nonneg k i hki).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hE.le) h0.le
        have h3 := hm i k hki.symm h0
        rcases Nat.eq_zero_or_pos (m j - m i) with h4 | h4
        · rw [h4]
          simp only [pow_zero, CharP.cast_eq_zero, zero_mul, add_zero]
          exact pow_le_one₀ hy0 hy1
        · have h5 : y ^ (m j - m k) ≤ y ^ (m j - m i - 1) :=
            pow_le_pow_of_le_one hy0 hy1 (by omega)
          have h6 : (1 : ℝ) ≤ ((m j - m i : ℕ) : ℝ) := by exact_mod_cast h4
          have h7 : 0 ≤ y ^ (m j - m i - 1) := pow_nonneg hy0 _
          have h8 : 0 ≤ y ^ (m j - m i) := pow_nonneg hy0 _
          nlinarith
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.sum_mul]
      have h9 : 0 ≤ E * (y ^ (m j - m i) + ((m j - m i : ℕ) : ℝ) * y ^ (m j - m i - 1)) := by
        positivity
      refine (mul_le_mul_of_nonneg_right (hCb i) h9).trans_eq ?_
      ring
    have h10 : ∑ i, E * y ^ (m j - m i) * mg b x i ≤ ∑ i, x i *
        (E * (C * (y ^ (m j - m i) + ((m j - m i : ℕ) : ℝ) * y ^ (m j - m i - 1)))) :=
      hmg.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcol i) (hx.1 i))
    have h11 := mul_le_mul_of_nonneg_left h10 hμ
    rw [Finset.mul_sum, Finset.mul_sum] at h11
    rw [Finset.sum_add_distrib]
    refine (add_le_add le_rfl h11).trans_eq ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hβ]
    ring

end FounderLimit

section Mixing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → Fin d → ℝ}

/-- **Growth of the total frequency.** -/
private theorem Run.grow_s (hR : Run c B α μ b ρ ℱ P X) {δ l0 l1 : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) (h1 : 0 < l1) (h01 : l1 ≤ l0) (hl0 : l0 ≤ 2 * δ * α)
    {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (ht : t0 < t1)
    (hlog : Real.log (l0 / l1) ≤ (1 - 3 * δ) * α * (t1 - t0)) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) :
    Ex P X Z (es ρ 0 l1) t1 ≤ Ex P X Z (es ρ 0 l0) t0 +
      α / c / (c * δ) * Real.exp (-(l1 * (c * δ) / 2)) * (t1 - t0) := by
  have hα := hR.hα
  have hc := hR.cst.c_pos
  have hd : 0 < t1 - t0 := sub_pos.2 ht
  have hl0' : 0 < l0 := h1.trans_le h01
  set g : ℝ := Real.log (l0 / l1) / (t1 - t0) with hg
  have hg0 : 0 ≤ g := div_nonneg (Real.log_nonneg ((one_le_div h1).2 h01)) hd.le
  have hg1 : g ≤ (1 - 3 * δ) * α := by rwa [hg, div_le_iff₀ hd]
  set l : ℝ → ℝ := fun r => l0 * Real.exp (-(g * (r - t0))) with hl
  have hld : ∀ t, HasDerivAt l (-g * l t) t := by
    intro t
    have h2 : HasDerivAt (fun r => -(g * (r - t0))) (-g) t :=
      (((hasDerivAt_id t).sub_const t0).const_mul g).neg.congr_deriv (by simp)
    refine (h2.exp.const_mul l0).congr_deriv ?_
    simp only [hl]
    ring
  have hlc : Continuous fun t => -g * l t := by simp only [hl]; fun_prop
  have hlt0 : l t0 = l0 := by simp [hl]
  have hlt1 : l t1 = l1 := by
    simp only [hl, hg]
    rw [div_mul_cancel₀ _ hd.ne', Real.exp_neg, Real.exp_log (div_pos hl0' h1)]
    field_simp
  have key := hR.evc (TF.es (ρ := ρ) (a := fun _ => 0) (a' := fun _ => 0)
    (fun t => hasDerivAt_const _ _) hld continuous_const hlc) ht0 ht.le hZ
    (e := α / c / (c * δ) * Real.exp (-(l1 * (c * δ) / 2))) (by positivity) ?_
  · simpa only [hlt0, hlt1] using key
  intro r hr x hx h0
  have hs := hR.cst.freq_pos hx h0
  have hs1 := hR.cst.freq_le_one hx
  have hlr1 : l1 ≤ l r := by
    rw [← hlt1]
    simp only [hl]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hl0'.le
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2.le t0) hg0
    linarith
  have hlr0 : l r ≤ l0 := by
    simp only [hl]
    have h3 : Real.exp (-(g * (r - t0))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hg0 (sub_nonneg.2 hr.1); linarith)
    nlinarith
  have hlr : 0 < l r := h1.trans_le hlr1
  rw [hR.cst.gen_es]
  have h3 := one_le_cth (mul_pos hα hs)
  have hR0 := hR.cst.het_nonneg hx
  have h4 := hR.cst.le_het hx
  set s := weightedFreq ρ x with hsd
  have h5 : α * het ρ x ≤ α * cth (α * s) * het ρ x := by
    refine mul_le_mul_of_nonneg_right ?_ hR0
    nlinarith
  have h6 : l r ^ 2 / 2 * het ρ x ≤ l r * (δ * α * het ρ x) := by
    have h7 : l r / 2 ≤ δ * α := by linarith
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7 hR0) hlr.le
    linarith
  have h7 : (1 - δ) * α * (s * (1 - s / c)) ≤ (1 - δ) * α * het ρ x :=
    mul_le_mul_of_nonneg_left h4 (mul_nonneg (by linarith) hα.le)
  have h8 : g * s ≤ (1 - 3 * δ) * α * s := mul_le_mul_of_nonneg_right hg1 hs.le
  have h9 : -(0 + -g * l r * s) + (-(l r * (α * cth (α * s) * het ρ x)) +
      l r ^ 2 / 2 * het ρ x) ≤ l r * s * (α / c * (s - c * δ)) := by
    have h10 := mul_le_mul_of_nonneg_left h5 hlr.le
    have h11 := mul_le_mul_of_nonneg_left h7 hlr.le
    have h12 := mul_le_mul_of_nonneg_left h8 hlr.le
    have h13 : l r * s * (α / c * (s - c * δ)) - (l r * ((1 - 3 * δ) * α * s) -
        l r * ((1 - δ) * α * (s * (1 - s / c)))) = l r * α * s * δ * (1 + s / c) := by
      field_simp
      ring
    have h14 : 0 ≤ l r * α * s * δ * (1 + s / c) := by positivity
    linarith
  have h10 := mul_le_mul_of_nonneg_left h9 (Real.exp_pos (-(0 + l r * s))).le
  have h11 := pt_tail (δ := c * δ) (α := α / c) (x := s) (by positivity) (by positivity) h1 hlr1
    hs.le hs1
  have h12 : es ρ 0 (l r) x = Real.exp (-(0 + l r * s)) := rfl
  have h13 : Real.exp (-(l r * s)) = Real.exp (-(0 + l r * s)) := by rw [zero_add]
  rw [h13] at h11
  rw [h12]
  linarith

/-- **Mixing by migration.** -/
private theorem Run.mix (hR : Run c B α μ b ρ ℱ P X) (hμ : 0 < μ) {η l : ℝ} (hη : 0 < η)
    {j : Fin d} {m : Fin d → ℕ} (hmj : m j = 0)
    (hm : ∀ k, k ≠ j → ∃ i, i ≠ k ∧ m i < m k ∧ m k * η ≤ b i k) (hl : 0 < l)
    (hl0 : l ≤ 2 * c * α) {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (ht : t1 - t0 = 1 / (η * μ)) {Z : Ω → ℝ}
    (hZ : Wt ℱ t0 Z) :
    Ex P X Z (e1 l j) t1 ≤ Ex P X Z (es ρ 0 (l * Real.exp (-(B / η)))) t0 := by
  have hα := hR.hα
  have hc := hR.cst.c_pos
  have hB := hR.cst.B_pos
  have hd : 0 < t1 - t0 := by rw [ht]; positivity
  set w : ℝ → Fin d → ℝ := fun r k => Real.exp (-(μ * B * (t1 - r))) * (η * μ * (t1 - r)) ^ m k
    with hw
  set w' : ℝ → Fin d → ℝ := fun r k => Real.exp (-(μ * B * (t1 - r))) *
    (μ * B * (η * μ * (t1 - r)) ^ m k - m k * (η * μ * (t1 - r)) ^ (m k - 1) * (η * μ)) with hw'
  have hwd : ∀ r k, HasDerivAt (fun r => w r k) (w' r k) r := by
    intro r k
    have h1 : HasDerivAt (fun r => -(μ * B * (t1 - r))) (μ * B) r :=
      (((hasDerivAt_id r).const_sub t1).const_mul (μ * B)).neg.congr_deriv (by simp)
    have h2 : HasDerivAt (fun r => η * μ * (t1 - r)) (-(η * μ)) r :=
      (((hasDerivAt_id r).const_sub t1).const_mul (η * μ)).congr_deriv (by simp)
    refine (h1.exp.mul (h2.pow (m k))).congr_deriv ?_
    simp only [hw', Pi.pow_apply]
    ring
  have hwc : ∀ k, Continuous fun r => w' r k := fun k => by simp only [hw']; fun_prop
  have key := hR.evc (TF.lexp (a := fun _ => 0) (a' := fun _ => 0) (l := fun r k => l * w r k)
    (l' := fun r k => l * w' r k) (fun t => hasDerivAt_const _ _)
    (fun t i => (hwd t i).const_mul l) continuous_const (fun i => continuous_const.mul (hwc i)))
    ht0 (sub_pos.1 hd).le hZ (e := 0) le_rfl ?_
  · rw [zero_mul, add_zero] at key
    have h1 : ∀ x : Fin d → ℝ, x ∈ Set.Icc (0 : Fin d → ℝ) 1 →
        e1 l j x = lexp 0 (fun k => l * w t1 k) x := by
      intro x _
      rw [e1_eq]
      congr 1
      funext k
      simp only [hw, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul]
      by_cases hk : k = j
      · subst hk; simp [hmj]
      · obtain ⟨i, -, h2, -⟩ := hm k hk
        rw [Pi.single_eq_of_ne hk, zero_pow (by omega), mul_zero]
    refine (hR.ex_mono hZ (continuous_e1 l j) (smooth_lexp _ _).continuous
      (fun x hx => (h1 x hx).le) t1).trans (key.trans (hR.ex_mono hZ (smooth_lexp _ _).continuous
      (continuous_es _ _ _) (fun x hx => ?_) t0))
    refine Real.exp_le_exp.2 ?_
    have h2 : ∀ k, w t0 k = Real.exp (-(B / η)) := by
      intro k
      simp only [hw]
      rw [ht]
      have h3 : η * μ * (1 / (η * μ)) = 1 := by field_simp
      rw [h3, one_pow, mul_one]
      congr 2
      field_simp
    simp only [h2, zero_add]
    rw [← Finset.mul_sum]
    have h3 : weightedFreq ρ x ≤ ∑ i, x i := Finset.sum_le_sum fun i _ => by
      have h4 := hR.cst.rho_le_one i
      have h5 : 0 ≤ x i := hx.1 i
      nlinarith
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ l * Real.exp (-(B / η)))
    linarith
  intro r hr x hx h0
  have hτ0 : 0 < t1 - r := sub_pos.2 hr.2
  set z := η * μ * (t1 - r) with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := by
    have h1 : t1 - r ≤ 1 / (η * μ) := by rw [← ht]; linarith [hr.1]
    calc z ≤ η * μ * (1 / (η * μ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := by field_simp
  set e := Real.exp (-(μ * B * (t1 - r))) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ μ * B * (t1 - r) := by positivity
    linarith)
  have hwr : ∀ k, w r k = e * z ^ m k := fun k => rfl
  have hw0 : ∀ k, 0 ≤ w r k := fun k => by rw [hwr]; positivity
  have hw1 : ∀ k, w r k ≤ 1 := fun k => by
    rw [hwr]; exact mul_le1 he1 (by positivity) (pow_le_one₀ hz0.le hz1)
  rw [gen_lexp]
  have hF := lexp_pos 0 (fun k => l * w r k) x
  have hsum : -(0 + ∑ i, l * w' r i * x i) + ∑ i, (-(l * w r i * conditionedDrift α μ b ρ x i) +
      (l * w r i) ^ 2 * (x i * (1 - x i)) / (2 * ρ i)) ≤ 0 := by
    have h1 : ∀ i, -(l * w r i * conditionedDrift α μ b ρ x i) +
        (l * w r i) ^ 2 * (x i * (1 - x i)) / (2 * ρ i) ≤ -(l * μ * (w r i * mg b x i)) := by
      intro i
      have h2 := hR.cst.drift_ge (μ := μ) hα hx h0 i
      have h3 : 0 ≤ x i * (1 - x i) := mul_nonneg (hx.1 i) (sub_nonneg.2 (hx.2 i))
      have h4 := hR.cst.rho_pos i
      have hlw : 0 ≤ l * w r i := mul_nonneg hl.le (hw0 i)
      have h5 : (l * w r i) ^ 2 * (x i * (1 - x i)) / (2 * ρ i) ≤
          l * w r i * (α * (x i * (1 - x i))) := by
        rw [div_le_iff₀ (by positivity)]
        have h6 : l * w r i ≤ 2 * ρ i * α := by
          have h7 : l * w r i ≤ l := mul_le_of_le_one_right hl.le (hw1 i)
          have h8 := mul_le_mul_of_nonneg_right (hR.cst.c_le i) hα.le
          linarith
        have h9 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hlw h3)
        linarith
      have h6 := mul_le_mul_of_nonneg_left h2 hlw
      linarith
    have h2 : ∀ i, 0 ≤ w' r i * x i + μ * (∑ k ∈ Finset.univ.erase i, w r k * b k i) * x i -
        μ * (∑ k ∈ Finset.univ.erase i, b i k) * w r i * x i := by
      intro i
      have hx0 : 0 ≤ x i := hx.1 i
      have h3 : 0 ≤ w' r i + μ * (∑ k ∈ Finset.univ.erase i, w r k * b k i) -
          μ * (∑ k ∈ Finset.univ.erase i, b i k) * w r i := by
        have h4 : μ * (∑ k ∈ Finset.univ.erase i, b i k) * w r i ≤ μ * B * w r i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR.cst.B_sum i) hμ.le) (hw0 i)
        have h5 : e * (m i * z ^ (m i - 1) * (η * μ)) ≤
            μ * (∑ k ∈ Finset.univ.erase i, w r k * b k i) := by
          have h6 : ∀ k ∈ Finset.univ.erase i, 0 ≤ w r k * b k i := fun k hk =>
            mul_nonneg (hw0 k) (hR.cst.nonneg k i (Finset.ne_of_mem_erase hk))
          by_cases hi : i = j
          · rw [hi, hmj]
            simp only [Nat.cast_zero, zero_mul, mul_zero]
            rw [← hi]
            exact mul_nonneg hμ.le (Finset.sum_nonneg h6)
          · obtain ⟨k, hk1, hk2, hk3⟩ := hm i hi
            have h7 := Finset.single_le_sum h6 (Finset.mem_erase.2 ⟨hk1, Finset.mem_univ k⟩)
            have h8 : z ^ (m i - 1) ≤ z ^ m k := pow_le_pow_of_le_one hz0.le hz1 (by omega)
            calc e * (m i * z ^ (m i - 1) * (η * μ)) = μ * (e * z ^ (m i - 1) * (m i * η)) := by
                  ring
              _ ≤ μ * (e * z ^ m k * b k i) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul
                    (mul_le_mul_of_nonneg_left h8 he0.le) hk3 (by positivity) (by positivity)) hμ.le
              _ ≤ _ := mul_le_mul_of_nonneg_left h7 hμ.le
        have h6 : w' r i = e * (μ * B * z ^ m i) - e * (m i * z ^ (m i - 1) * (η * μ)) := by
          simp only [hw', ← hz, ← he]; ring
        rw [h6]
        rw [hwr] at h4 ⊢
        linarith
      have := mul_nonneg h3 hx0
      linarith
    have h3 : ∑ i, w r i * mg b x i = ∑ i, ((∑ k ∈ Finset.univ.erase i, w r k * b k i) * x i -
        (∑ k ∈ Finset.univ.erase i, b i k) * w r i * x i) := by
      have h4 : ∀ i, w r i * mg b x i = ∑ k, w r i * b i k * x k - ∑ k, b i k * w r i * x i := by
        intro i
        unfold mg
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h5 : ∀ i, (∑ k ∈ Finset.univ.erase i, w r k * b k i) * x i -
          (∑ k ∈ Finset.univ.erase i, b i k) * w r i * x i =
          ∑ k, w r k * b k i * x i - ∑ k, b i k * w r i * x i := by
        intro i
        rw [← Finset.add_sum_erase _ (fun k => w r k * b k i * x i) (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun k => b i k * w r i * x i) (Finset.mem_univ i),
          Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        ring
      rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_congr rfl fun i _ => h5 i,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
    have h4 : 0 ≤ ∑ i, (w' r i * x i) + μ * ∑ i, w r i * mg b x i := by
      rw [h3, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun i _ => ?_
      have := h2 i
      linarith
    have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h5
    have h6 : ∑ i, l * w' r i * x i = l * ∑ i, w' r i * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h6]
    have h7 := mul_nonneg hl.le h4
    linarith
  have := mul_nonpos_of_nonneg_of_nonpos hF.le hsum
  linarith

end Mixing

section Asymptotics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B : ℝ} {μ : ℝ → ℝ} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
  {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ}

/-- The time unit `log α / α`. -/
private noncomputable def tu (α : ℝ) : ℝ := Real.log α / α

private theorem lim_pow {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n * Real.exp (-(κ * x))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop hκ)
  have h2 := h1.const_mul ((κ ^ n)⁻¹)
  rw [mul_zero] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp, id, mul_pow]
  field_simp

private theorem lim_log {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Tendsto (fun α : ℝ => Real.log α ^ n * Real.exp (-(κ * Real.log α))) atTop (𝓝 0) :=
  (lim_pow hκ n).comp Real.tendsto_log_atTop

private theorem tendsto_sqrt_log : Tendsto (fun α : ℝ => √(Real.log α)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop

private theorem lim_sqrt {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Tendsto (fun α : ℝ => Real.log α ^ n * Real.exp (-(κ * √(Real.log α)))) atTop (𝓝 0) := by
  refine ((lim_pow hκ (2 * n)).comp tendsto_sqrt_log).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with α hα
  simp only [Function.comp, pow_mul, Real.sq_sqrt (Real.log_nonneg hα)]

private theorem exp_neg_log {α : ℝ} (hα : 0 < α) (κ : ℝ) :
    Real.exp (κ * Real.log α) = α ^ κ := by
  rw [Real.rpow_def_of_pos hα, mul_comm]

private theorem tu_pos {α : ℝ} (hα : 1 < α) : 0 < tu α :=
  div_pos (Real.log_pos hα) (by linarith)

private theorem mul_tu {α : ℝ} (hα : 1 < α) : α * tu α = Real.log α := by
  unfold tu
  field_simp

private theorem delta_ineq {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    1 ≤ (1 - 3 * δ) * (1 + 12 * δ) := by nlinarith

/-- Fixation once every colony is populated by more than `1 / √(log α)`. -/
private theorem fix_of_small (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α)) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {a a' : ℝ} (ha : 0 ≤ a) (ha' : a + 1 + 3 * δ ≤ a')
    {Z : ℝ → Ω → ℝ} (hZ : ∀ᶠ α in atTop, Wt (ℱ α) (a * tu α) (Z α)) {ν : ℝ → ℝ}
    (hν0 : ∀ᶠ α in atTop, 0 ≤ ν α)
    (hν : Tendsto (fun α => Real.log α * ν α) atTop (𝓝 0))
    (h : ∀ᶠ α in atTop, ∀ i, ∀ r ∈ Set.Icc (a * tu α) ((a + δ) * tu α),
      Ex (P α) (X α) (Z α) (e1 √(Real.log α) i) r ≤ ν α) :
    Tendsto (fun α => Ex (P α) (X α) (Z α) (ind {1}ᶜ) (a' * tu α)) atTop (𝓝 0) := by
  obtain ⟨α0, hα0⟩ := hR.exists
  have hc := hα0.cst.c_pos
  set q := a' - (a + δ) with hq
  have hq1 : 1 + 2 * δ ≤ q := by rw [hq]; linarith
  set C := (1 / (c * δ) + 1 / (c * δ) ^ 2) / c * q with hC
  have hC0 : 0 ≤ C := by have : 0 ≤ q := by linarith
                         positivity
  have hlim : Tendsto (fun α => (4 / Real.log α + C) * (Real.log α ^ 1 *
      Real.exp (-(δ * √(Real.log α))) + Real.log α * ν α)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun α => 4 / Real.log α + C) atTop (𝓝 (0 + C)) :=
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add_const C
    have := h1.mul ((lim_sqrt hδ 1).add hν)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hR, hZ] with α h1 h2
    exact h1.ex_nonneg h2 (fun x _ => (ind_bounds _ x).1) _
  filter_upwards [hR, hZ, hν0, h, eventually_ge_atTop (Real.exp 1)] with α hRα hZα hν0α hα hα1
  have hL : 1 ≤ Real.log α := by rwa [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
  have hα2 : 2 ≤ α := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hαp : 0 < α := by linarith
  have ht := tu_pos (α := α) (by linarith)
  have hS : 0 < √(Real.log α) := Real.sqrt_pos.2 (by linarith)
  have hαt := mul_tu (α := α) (by linarith)
  have h1 := hRα.vv_decay (ξ := 1 / √(Real.log α)) (p := ν α) (t0 := a * tu α)
    (t1 := (a + δ) * tu α) (by positivity) hν0α (by positivity)
    (by nlinarith) hZα (fun i r hr => by
      rw [one_div_one_div]; exact hα i r ⟨hr.1.le, hr.2.le⟩)
  have h2 : α * (1 / √(Real.log α)) * ((a + δ) * tu α - a * tu α) = δ * √(Real.log α) := by
    have h3 : √(Real.log α) * √(Real.log α) = Real.log α := Real.mul_self_sqrt (by linarith)
    calc _ = δ * (α * tu α) / √(Real.log α) := by ring
      _ = δ * (√(Real.log α) * √(Real.log α)) / √(Real.log α) := by rw [hαt, h3]
      _ = _ := by field_simp
  rw [h2] at h1
  have h3 := hRα.fix_le hδ (by linarith) (t0 := (a + δ) * tu α) (T := a' * tu α) (by positivity)
    (mul_lt_mul_of_pos_right (by linarith) ht) (hZα.mono (by nlinarith))
  refine h3.trans ?_
  have h4 : a' * tu α - (a + δ) * tu α = q * tu α := by rw [hq]; ring
  rw [h4]
  have h5 : 2 * α / (Real.exp ((1 - δ) * α * (q * tu α)) - 1) ≤ 4 := by
    have h6 : Real.log α ≤ (1 - δ) * α * (q * tu α) := by
      have h7 : (1 - δ) * α * (q * tu α) = (1 - δ) * q * Real.log α := by rw [← hαt]; ring
      rw [h7]
      have h8 : 1 ≤ (1 - δ) * q := by nlinarith
      nlinarith
    have h7 : α ≤ Real.exp ((1 - δ) * α * (q * tu α)) := by
      rw [← Real.log_le_iff_le_exp hαp]; exact h6
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h6 : (α / (c * δ) + 1 / (c * δ) ^ 2) / c * (q * tu α) ≤ C * Real.log α := by
    have h7 : C * Real.log α = (α / (c * δ) + α * (1 / (c * δ) ^ 2)) / c * (q * tu α) := by
      rw [hC, ← hαt]; ring
    rw [h7]
    have h8 : 1 / (c * δ) ^ 2 ≤ α * (1 / (c * δ) ^ 2) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    have : 0 ≤ q * tu α := mul_nonneg (by linarith) ht.le
    gcongr
  have hv0 := hRα.ex_nonneg hZα (fun x hx => (vv_bounds hRα.cst hx).1) ((a + δ) * tu α)
  calc _ ≤ (4 + C * Real.log α) * (Real.exp (-(δ * √(Real.log α))) + ν α) :=
        mul_le_mul (add_le_add h5 h6) h1 hv0 (by positivity)
    _ = _ := by field_simp

/-- Growth of every colony to frequency `1 / √(log α)`, uniformly in time. -/
private theorem grow_unif (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α)) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hμB : ∀ᶠ α in atTop, μ α * B ≤ δ * α) {a A : ℝ} (ha : 0 ≤ a)
    {Z : ℝ → Ω → ℝ} (hZ : ∀ᶠ α in atTop, Wt (ℱ α) (a * tu α) (Z α)) :
    ∀ᶠ α in atTop, ∀ i, ∀ r ∈ Set.Icc ((a + 1 + 12 * δ) * tu α) (A * tu α),
      Ex (P α) (X α) (Z α) (e1 √(Real.log α) i) r ≤
        Ex (P α) (X α) (Z α) (e1 (2 * δ * c * α) i) (a * tu α) +
          |A| / δ * (Real.log α * Real.exp (-(δ / 2 * √(Real.log α)))) := by
  obtain ⟨α0, hα0⟩ := hR.exists
  have hc := hα0.cst.c_pos
  have hs : ∀ᶠ α : ℝ in atTop, √(Real.log α) ≤ 2 * δ * c * α := by
    have h1 : Tendsto (fun α : ℝ => Real.log α ^ 1 * Real.exp (-(1 * Real.log α))) atTop (𝓝 0) :=
      lim_log one_pos 1
    filter_upwards [h1.eventually (Iio_mem_nhds (by positivity : 0 < 2 * δ * c)),
      eventually_ge_atTop (Real.exp 1)] with α h2 hα1
    have hαp : 0 < α := (Real.exp_pos 1).trans_le hα1
    have hL : 1 ≤ Real.log α := by rwa [Real.le_log_iff_exp_le hαp]
    have h3 : √(Real.log α) ≤ Real.log α := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    simp only [one_mul, pow_one, Real.exp_neg, Real.exp_log hαp] at h2
    rw [← div_eq_mul_inv, div_lt_iff₀ hαp] at h2
    linarith
  filter_upwards [hR, hZ, hμB, hs, eventually_ge_atTop (Real.exp 1)] with α hRα hZα hμα hsα hα1
  intro i r hr
  have hαp : 0 < α := (Real.exp_pos 1).trans_le hα1
  have hL : 1 ≤ Real.log α := by rwa [Real.le_log_iff_exp_le hαp]
  have hα2 : 1 < α := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have ht := tu_pos hα2
  have hαt := mul_tu hα2
  have hS1 : 1 ≤ √(Real.log α) := by rw [Real.one_le_sqrt]; exact hL
  have hr1 : (1 + 12 * δ) * tu α ≤ r - a * tu α := by linarith [hr.1]
  have hlt : a * tu α < r := by nlinarith
  have hlog : Real.log (2 * δ * c * α / √(Real.log α)) ≤ (1 - 3 * δ) * α * (r - a * tu α) := by
    have h1 : Real.log (2 * δ * c * α / √(Real.log α)) ≤ Real.log α := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ (by positivity)]
      have h2 : 2 * δ * c ≤ 1 := by have := hRα.cst.c_one i; nlinarith
      nlinarith
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hr1 (by nlinarith : 0 ≤ (1 - 3 * δ) * α)
    have h3 := delta_ineq hδ hδ1
    have h4 : (1 - 3 * δ) * α * ((1 + 12 * δ) * tu α) =
        (1 - 3 * δ) * (1 + 12 * δ) * Real.log α := by rw [← hαt]; ring
    rw [h4] at h2
    nlinarith
  have h1 := hRα.grow (j := i) hδ hδ1 (by positivity) hsα le_rfl hμα (by positivity) hlt hlog hZα
  refine h1.trans (add_le_add le_rfl ?_)
  have h2 : r - a * tu α ≤ |A| * tu α := by
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self A) ht.le
    have : 0 ≤ a * tu α := by positivity
    linarith [hr.2]
  calc α / δ * Real.exp (-(√(Real.log α) * δ / 2)) * (r - a * tu α)
      ≤ α / δ * Real.exp (-(√(Real.log α) * δ / 2)) * (|A| * tu α) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = |A| / δ * (α * tu α * Real.exp (-(δ / 2 * √(Real.log α)))) := by
        rw [show √(Real.log α) * δ / 2 = δ / 2 * √(Real.log α) by ring]; ring
    _ = _ := by rw [hαt]

private theorem ev_tu_lt : ∀ᶠ α : ℝ in atTop, 1 < α ∧ 1 ≤ Real.log α := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with α hα1
  have hαp : 0 < α := (Real.exp_pos 1).trans_le hα1
  exact ⟨by have := Real.add_one_le_exp (1 : ℝ); linarith, by rwa [Real.le_log_iff_exp_le hαp]⟩

private theorem measurable_one_sub_ind {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) :
    Measurable fun x => 1 - ind S x := measurable_const.sub (measurable_ind hS)

private theorem one_sub_ind_abs (S : Set (Fin d → ℝ)) (x : Fin d → ℝ) : |1 - ind S x| ≤ 1 := by
  have := ind_bounds S x
  rw [abs_le]; constructor <;> linarith

/-- **Fixation two time units after every colony is established.** -/
private theorem fix_of_tendsto (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α)) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hμB : ∀ᶠ α in atTop, μ α * B ≤ δ * α) {a a' : ℝ} (ha : 0 ≤ a)
    (ha' : a + 2 + 16 * δ ≤ a') {Z : ℝ → Ω → ℝ}
    (hZ : ∀ᶠ α in atTop, Wt (ℱ α) (a * tu α) (Z α))
    (h : ∀ i, Tendsto (fun α => Ex (P α) (X α) (Z α) (e1 (2 * δ * c * α) i) (a * tu α)) atTop
      (𝓝 0)) :
    Tendsto (fun α => Ex (P α) (X α) (Z α) (ind {1}ᶜ) (a' * tu α)) atTop (𝓝 0) := by
  obtain ⟨α0, hα0⟩ := hR.exists
  have hc := hα0.cst.c_pos
  set G : ℝ → Set (Fin d → ℝ) := fun α => {x | ∀ i, 1 ≤ α / Real.log α ^ 2 * x i} with hG
  have hGm : ∀ α, MeasurableSet (G α) := fun α => by
    simp only [hG, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (by fun_prop)
  set Z1 : ℝ → Ω → ℝ := fun α ω => Z α ω * ind (G α) (X α ((a + δ) * tu α).toNNReal ω) with hZ1
  have hZs : ∀ᶠ α in atTop, Wt (ℱ α) ((a + δ) * tu α) (Z α) := by
    filter_upwards [hZ, ev_tu_lt] with α h1 h2
    exact h1.mono (by have := tu_pos h2.1; nlinarith)
  have hZ1w : ∀ᶠ α in atTop, Wt (ℱ α) ((a + δ) * tu α) (Z1 α) := by
    filter_upwards [hZs, hR] with α h1 h2
    exact h2.wt h1 (measurable_ind (hGm α)) fun x _ => ind_bounds _ x
  -- the discarded part of the weight
  have hloss : Tendsto (fun α => Ex (P α) (X α) (Z α) (fun x => 1 - ind (G α) x)
      ((a + δ) * tu α)) atTop (𝓝 0) := by
    have hl : ∀ᶠ α : ℝ in atTop, α / Real.log α ^ 2 ≤ 2 * δ * c * α ∧
        2 * δ * c * Real.log α ^ 2 ≤ Real.exp ((1 - 3 * δ) * δ * Real.log α) := by
      have h1 := (tendsto_pow_atTop (n := 2) two_ne_zero).comp Real.tendsto_log_atTop
      have hκ : 0 < (1 - 3 * δ) * δ := mul_pos (by linarith) hδ
      have h2 := (lim_log hκ 2).eventually (Iio_mem_nhds (by positivity : 0 < 1 / (2 * δ * c)))
      filter_upwards [h1.eventually_ge_atTop (1 / (2 * δ * c)), h2, ev_tu_lt] with α h3 h4 h5
      constructor
      · have h6 : 0 < Real.log α ^ 2 := by have := h5.2; positivity
        simp only [Function.comp] at h3
        rw [div_le_iff₀ (by positivity)] at h3
        rw [div_le_iff₀ h6]
        nlinarith [h5.1]
      · rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by positivity)] at h4
        linarith
    have hup : ∀ i, Tendsto (fun α => Ex (P α) (X α) (Z α) (e1 (α / Real.log α ^ 2) i)
        ((a + δ) * tu α)) atTop (𝓝 0) := by
      intro i
      have hbd : Tendsto (fun α => Ex (P α) (X α) (Z α) (e1 (2 * δ * c * α) i) (a * tu α) +
          Real.log α * Real.exp (-(δ / 2 * √(Real.log α)))) atTop (𝓝 0) := by
        have := (h i).add (lim_sqrt (half_pos hδ) 1)
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd ?_ ?_
      · filter_upwards [hR, hZ] with α h1 h2
        exact h1.ex_nonneg h2 (fun x _ => (e1_pos _ _ x).le) _
      have hbig : ∀ᶠ α : ℝ in atTop, √(Real.log α) ≤ α / Real.log α ^ 2 := by
        have h1 := (lim_log one_pos 3).eventually (Iio_mem_nhds one_pos)
        filter_upwards [h1, ev_tu_lt] with α h2 h3
        have hαp : 0 < α := by linarith [h3.1]
        simp only [one_mul, Real.exp_neg, Real.exp_log hαp] at h2
        rw [← div_eq_mul_inv, div_lt_iff₀ hαp] at h2
        have h4 : √(Real.log α) ≤ Real.log α := by
          rw [Real.sqrt_le_left (by linarith [h3.2])]; nlinarith [h3.2]
        have h5 : 0 < Real.log α ^ 2 := by have := h3.2; positivity
        rw [le_div_iff₀ h5]
        nlinarith
      filter_upwards [hR, hZ, hμB, hl, hbig, ev_tu_lt] with α hRα hZα hμα hlα hbα hα1
      have hαp : 0 < α := by linarith [hα1.1]
      have ht := tu_pos hα1.1
      have hαt := mul_tu hα1.1
      have hL2 : 0 < Real.log α ^ 2 := by have := hα1.2; positivity
      have h1 := hRα.grow (j := i) (t0 := a * tu α) (t1 := (a + δ) * tu α) hδ hδ1
        (by positivity) hlα.1 le_rfl hμα (by positivity) (by nlinarith) ?_ hZα
      · refine h1.trans (add_le_add le_rfl ?_)
        have h2 : (a + δ) * tu α - a * tu α = δ * tu α := by ring
        rw [h2]
        have h3 : Real.exp (-(α / Real.log α ^ 2 * δ / 2)) ≤
            Real.exp (-(δ / 2 * √(Real.log α))) := Real.exp_le_exp.2 (by nlinarith)
        calc α / δ * Real.exp (-(α / Real.log α ^ 2 * δ / 2)) * (δ * tu α)
            = α * tu α * Real.exp (-(α / Real.log α ^ 2 * δ / 2)) := by field_simp
          _ ≤ α * tu α * Real.exp (-(δ / 2 * √(Real.log α))) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := by rw [hαt]
      · have h2 : 2 * δ * c * α / (α / Real.log α ^ 2) = 2 * δ * c * Real.log α ^ 2 := by
          field_simp
        rw [h2, Real.log_le_iff_le_exp (by positivity)]
        refine hlα.2.trans_eq ?_
        congr 1
        rw [← hαt]; ring
    have hbd : Tendsto (fun α => Real.exp 1 * ∑ i, Ex (P α) (X α) (Z α)
        (e1 (α / Real.log α ^ 2) i) ((a + δ) * tu α)) atTop (𝓝 0) := by
      have := (tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => hup i).const_mul
        (Real.exp 1)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd ?_ ?_
    · filter_upwards [hR, hZ] with α h1 h2
      exact h1.ex_nonneg h2 (fun x _ => sub_nonneg.2 (ind_bounds _ x).2) _
    filter_upwards [hR, hZ, ev_tu_lt] with α hRα hZα hα1
    have hαp : 0 < α := by linarith [hα1.1]
    have hsum : Ex (P α) (X α) (Z α) (fun x => ∑ i, Real.exp 1 * e1 (α / Real.log α ^ 2) i x)
        ((a + δ) * tu α) = Real.exp 1 * ∑ i, Ex (P α) (X α) (Z α)
          (e1 (α / Real.log α ^ 2) i) ((a + δ) * tu α) := by
      unfold Ex
      simp only [Finset.mul_sum]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun ω => by ring)
      · intro i _
        have hci : Continuous fun x : Fin d → ℝ => Real.exp 1 * e1 (α / Real.log α ^ 2) i x :=
          continuous_const.mul (continuous_e1 _ i)
        obtain ⟨M, -, hM⟩ := cube_bdd hci
        exact hRα.int hZα hci.measurable hM _
    rw [← hsum]
    have hci : Continuous fun x : Fin d → ℝ => ∑ i, Real.exp 1 * e1 (α / Real.log α ^ 2) i x :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_e1 _ i)
    obtain ⟨M, -, hM⟩ := cube_bdd hci
    refine hRα.ex_mono' hZα (measurable_one_sub_ind (hGm α)) hci.measurable (M := 1)
      (fun x _ => one_sub_ind_abs _ x) hM (fun x _ => ?_) _
    · have h0 : ∀ i, 0 ≤ Real.exp 1 * e1 (α / Real.log α ^ 2) i x := fun i =>
        mul_nonneg (Real.exp_pos _).le (e1_pos _ _ _).le
      by_cases hx : x ∈ G α
      · have : ind (G α) x = 1 := by simp [ind, hx]
        rw [this, sub_self]
        exact Finset.sum_nonneg fun i _ => h0 i
      · have h1 : ∃ i, α / Real.log α ^ 2 * x i < 1 := by
          simpa [hG] using hx
        obtain ⟨i, hi⟩ := h1
        have h2 : 1 ≤ Real.exp 1 * e1 (α / Real.log α ^ 2) i x := by
          unfold e1
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        have h3 := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => h0 i) (Finset.mem_univ i)
        have h4 := (ind_bounds (G α) x).1
        linarith
  -- the kept part
  have hkeep : Tendsto (fun α => Ex (P α) (X α) (Z1 α) (ind {1}ᶜ) (a' * tu α)) atTop (𝓝 0) := by
    set A := a + δ + 1 + 12 * δ + δ with hA
    have hgr := grow_unif (A := A) hR hδ hδ1 hμB (a := a + δ) (by linarith) hZ1w
    refine fix_of_small hR hδ hδ1 (a := a + δ + 1 + 12 * δ) (by linarith) (by linarith)
      (ν := fun α => Real.exp (-(2 * δ * c * Real.log α ^ 2)) +
        |A| / δ * (Real.log α * Real.exp (-(δ / 2 * √(Real.log α))))) ?_ ?_ ?_ ?_
    · filter_upwards [hZ1w, ev_tu_lt] with α h1 h2
      exact h1.mono (by have := tu_pos h2.1; nlinarith)
    · filter_upwards [ev_tu_lt] with α h2
      have := h2.2
      positivity
    · have h1 : Tendsto (fun α => Real.log α * Real.exp (-(2 * δ * c * Real.log α ^ 2))) atTop
          (𝓝 0) := by
        have h2 := lim_log (by positivity : 0 < 2 * δ * c) 1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
        · filter_upwards [ev_tu_lt] with α h3
          have := h3.2
          positivity
        · filter_upwards [ev_tu_lt] with α h3
          have h4 := h3.2
          rw [pow_one]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
          have : 0 < 2 * δ * c := by positivity
          have : Real.log α ≤ Real.log α ^ 2 := by nlinarith
          nlinarith
      have h2 := h1.add ((lim_sqrt (half_pos hδ) 2).const_mul (|A| / δ))
      simp only [mul_zero, add_zero] at h2
      refine h2.congr fun α => ?_
      ring
    · filter_upwards [hgr, hR, hZ1w, hZs, ev_tu_lt] with α h1 hRα hZ1α hZα hα1 i r hr
      refine (h1 i r ⟨hr.1, hr.2⟩).trans (add_le_add ?_ le_rfl)
      have hαp : 0 < α := by linarith [hα1.1]
      have hL2 : 0 < Real.log α ^ 2 := by have := hα1.2; positivity
      have h2 : Ex (P α) (X α) (Z1 α) (e1 (2 * δ * c * α) i) ((a + δ) * tu α) =
          Ex (P α) (X α) (Z α) (fun x => ind (G α) x * e1 (2 * δ * c * α) i x)
            ((a + δ) * tu α) := by
        unfold Ex
        exact integral_congr_ae (ae_of_all _ fun ω => by simp only [hZ1]; ring)
      rw [h2]
      have h3 : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ind (G α) x * e1 (2 * δ * c * α) i x ≤
          Real.exp (-(2 * δ * c * Real.log α ^ 2)) := by
        intro x _
        by_cases hx : x ∈ G α
        · have h4 : ind (G α) x = 1 := by simp [ind, hx]
          rw [h4, one_mul]
          refine Real.exp_le_exp.2 ?_
          have h5 : 1 ≤ α / Real.log α ^ 2 * x i := hx i
          have h6 : Real.log α ^ 2 ≤ α * x i := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hL2] at h5
            linarith
          have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * δ * c)
          linarith
        · have h4 : ind (G α) x = 0 := by simp [ind, hx]
          rw [h4, zero_mul]
          exact (Real.exp_pos _).le
      refine hRα.ex_le_const hZα ((measurable_ind (hGm α)).mul (continuous_e1 _ i).measurable)
        (Real.exp_pos _).le (M := 1) (fun x hx => ?_) h3 _
      have h4 := ind_bounds (G α) x
      have h5 := e1_le_one (l := 2 * δ * c * α) (by positivity) i hx
      have h6 := (e1_pos (2 * δ * c * α) i x).le
      change |ind (G α) x * e1 (2 * δ * c * α) i x| ≤ 1
      rw [abs_of_nonneg (mul_nonneg h4.1 h6)]
      exact mul_le1 h4.2 h6 h5
  have hsum := hkeep.add hloss
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [hR, hZ] with α h1 h2
    exact h1.ex_nonneg h2 (fun x _ => (ind_bounds _ x).1) _
  filter_upwards [hR, hZ, hZ1w] with α hRα hZα hZ1α
  have := hRα.prob
  have hi : Measurable (ind ({1}ᶜ : Set (Fin d → ℝ))) :=
    measurable_ind (measurableSet_singleton _).compl
  unfold Ex
  rw [← integral_add (hRα.int hZ1α hi (fun x _ => ind_abs _ x) _)
    (hRα.int hZα (measurable_one_sub_ind (hGm α)) (fun x _ => one_sub_ind_abs _ x) _)]
  refine integral_mono (hRα.int hZα hi (fun x _ => ind_abs _ x) _)
    ((hRα.int hZ1α hi (fun x _ => ind_abs _ x) _).add
      (hRα.int hZα (measurable_one_sub_ind (hGm α)) (fun x _ => one_sub_ind_abs _ x) _))
      fun ω => ?_
  simp only [hZ1]
  have h1 := ind_bounds (G α) (X α ((a + δ) * tu α).toNNReal ω)
  have h2 := ind_bounds {1}ᶜ (X α (a' * tu α).toNNReal ω)
  have h3 := hZα.nn ω
  have h4 : 0 ≤ Z α ω * ((1 - ind (G α) (X α ((a + δ) * tu α).toNNReal ω)) *
      (1 - ind {1}ᶜ (X α (a' * tu α).toNNReal ω))) :=
    mul_nonneg h3 (mul_nonneg (by linarith) (by linarith))
  linarith

end Asymptotics

section Epidemic1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B : ℝ} {μ : ℝ → ℝ} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
  {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ} {ι : Fin d}

/-- Migration of order at most `α ^ γ`, on the time scale `log α / α`. -/
private theorem mig_small {γ C0 : ℝ} (_hγ : γ < 1)
    (hμu : ∀ᶠ α in atTop, μ α ≤ C0 * Real.exp (γ * Real.log α)) (C a : ℝ) (hC : 0 ≤ C)
    (ha : 0 ≤ a) : ∀ᶠ α in atTop, C * μ α * (a * tu α) ≤ C * C0 * a *
      (Real.log α * Real.exp (-((1 - γ) * Real.log α))) := by
  filter_upwards [hμu, ev_tu_lt] with α h1 h2
  have hα : 0 < α := by linarith [h2.1]
  have ht := (tu_pos h2.1).le
  have h3 := mul_le_mul_of_nonneg_left h1 hC
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg ha ht)
  refine h4.trans_eq ?_
  have h5 : Real.exp (-((1 - γ) * Real.log α)) = Real.exp (γ * Real.log α) / α := by
    rw [show -((1 - γ) * Real.log α) = γ * Real.log α - Real.log α by ring, Real.exp_sub,
      Real.exp_log hα]
  rw [h5]
  unfold tu
  ring

private theorem exists_col (b : Fin d → Fin d → ℝ) (hb : ∀ i j, i ≠ j → 0 ≤ b i j) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∑ k ∈ Finset.univ.erase i, b k i ≤ C := by
  have h0 : ∀ i, 0 ≤ ∑ k ∈ Finset.univ.erase i, b k i := fun i =>
    Finset.sum_nonneg fun k hk => hb k i (Finset.ne_of_mem_erase hk)
  exact ⟨∑ i, ∑ k ∈ Finset.univ.erase i, b k i, Finset.sum_nonneg fun i _ => h0 i,
    fun i => Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)⟩

/-- **Mean frequency on the logarithmic time scale** for a founder. -/
private theorem mean_level (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hL : ∀ᶠ α in atTop, IsFounderLimit α (μ α) b ρ ι (P α) (X α)) {m : Fin d → ℕ}
    (hm0 : m ι = 0) (hm : ∀ i k, i ≠ k → 0 < b k i → m k ≤ m i + 1) {γ C0 : ℝ} (hγ : γ < 1)
    (hC0 : 0 ≤ C0) (hμu : ∀ᶠ α in atTop, μ α ≤ C0 * Real.exp (γ * Real.log α)) {a : ℝ}
    (ha : 0 ≤ a) (j : Fin d) : ∃ K, 0 ≤ K ∧ ∀ᶠ α in atTop,
      Ex (P α) (X α) (fun _ => 1) (fun x => x j) (a * tu α) ≤
        K * (Real.log α ^ m j * Real.exp (-((1 + m j * (1 - γ) - a) * Real.log α))) := by
  obtain ⟨α0, hR0⟩ := hR.exists
  have hc := hR0.cst.c_pos
  obtain ⟨C, hC, hCb⟩ := exists_col b hR0.cst.nonneg
  have hs := mig_small hγ hμu C a hC ha
  have h1 : Tendsto (fun α => C * C0 * a * (Real.log α * Real.exp (-((1 - γ) * Real.log α))))
      atTop (𝓝 0) := by
    have := (lim_log (sub_pos.2 hγ) 1).const_mul (C * C0 * a)
    simpa using this
  refine ⟨Real.exp 1 * (C * C0 * a) ^ m j / (2 * c), by positivity, ?_⟩
  filter_upwards [hR, hL, hs, h1.eventually (Iic_mem_nhds one_pos), ev_tu_lt]
    with α hRα hLα hsα h1α h2
  have hα : 0 < α := by linarith [h2.1]
  have ht := (tu_pos h2.1).le
  have hat : 0 ≤ a * tu α := mul_nonneg ha ht
  have hsm : C * μ α * (a * tu α) ≤ 1 := hsα.trans h1α
  refine (hRα.founder_level hLα hm0 hm hC hCb hat hsm j).trans ?_
  have h3 : Real.exp ((α + C * μ α) * (a * tu α)) ≤ Real.exp (a * Real.log α) * Real.exp 1 := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_tu h2.1
    have h4 : (α + C * μ α) * (a * tu α) = a * (α * tu α) + C * μ α * (a * tu α) := by ring
    rw [h4, this]
    linarith
  have h5 : (C * μ α * (a * tu α)) ^ m j ≤ (C * C0 * a) ^ m j *
      (Real.log α ^ m j * Real.exp (-(m j * (1 - γ) * Real.log α))) := by
    refine (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC hRα.hμ) hat) hsα _).trans_eq ?_
    rw [mul_pow, mul_pow (Real.log α), ← Real.exp_nat_mul]
    congr 3
    ring
  have h6 : 0 ≤ (C * μ α * (a * tu α)) ^ m j :=
    pow_nonneg (mul_nonneg (mul_nonneg hC hRα.hμ) hat) _
  have h7 := mul_le_mul h3 h5 h6 (by positivity)
  rw [div_le_iff₀ (by positivity)]
  refine h7.trans_eq ?_
  have h8 : Real.exp (-((1 + m j * (1 - γ) - a) * Real.log α)) =
      Real.exp (a * Real.log α) * Real.exp (-(m j * (1 - γ) * Real.log α)) / α := by
    rw [show -((1 + m j * (1 - γ) - a) * Real.log α) =
      a * Real.log α + -(m j * (1 - γ) * Real.log α) - Real.log α by ring, Real.exp_sub,
      Real.exp_add, Real.exp_log hα]
  rw [h8]
  field_simp

/-- **The founder colony is established at once.** -/
private theorem estab_founder (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hL : ∀ᶠ α in atTop, IsFounderLimit α (μ α) b ρ ι (P α) (X α)) {m : Fin d → ℕ}
    (hm0 : m ι = 0) (hm1 : ∀ k, k ≠ ι → 1 ≤ m k)
    (hm : ∀ i k, i ≠ k → 0 < b k i → m k ≤ m i + 1) {γ C0 : ℝ} (hγ : γ < 1)
    (hC0 : 0 ≤ C0) (hμu : ∀ᶠ α in atTop, μ α ≤ C0 * Real.exp (γ * Real.log α)) {a : ℝ}
    (ha : 0 < a) (haγ : a < 1 - γ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (e1 (κ * α) ι) (a * tu α)) atTop (𝓝 0) := by
  obtain ⟨α0, hR0⟩ := hR.exists
  have hcst := hR0.cst
  have hc := hcst.c_pos
  set κ' := min κ 1 with hκ'
  have hκp : 0 < κ' := lt_min hκ one_pos
  -- the other colonies are still empty
  have hoth : ∀ j, j ≠ ι → Tendsto (fun α => α *
      Ex (P α) (X α) (fun _ => 1) (fun x => x j) (a * tu α)) atTop (𝓝 0) := by
    intro j hj
    obtain ⟨K, hK, hKb⟩ := mean_level hR hL hm0 hm hγ hC0 hμu ha.le j
    have hmj : (1 : ℝ) ≤ m j := by exact_mod_cast hm1 j hj
    have hexp : 0 < m j * (1 - γ) - a := by nlinarith
    have h1 := (lim_log hexp (m j)).const_mul K
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [hR] with α h2
      exact mul_nonneg h2.hα.le (h2.ex_nonneg (Wt.one (ℱ := ℱ α) 0) (fun x hx => hx.1 j) _)
    · filter_upwards [hKb, ev_tu_lt] with α h2 h3
      have hα : 0 < α := by linarith [h3.1]
      refine (mul_le_mul_of_nonneg_left h2 hα.le).trans_eq ?_
      have h4 : Real.exp (-((1 + m j * (1 - γ) - a) * Real.log α)) =
          Real.exp (-((m j * (1 - γ) - a) * Real.log α)) / α := by
        rw [show -((1 + m j * (1 - γ) - a) * Real.log α) =
          -((m j * (1 - γ) - a) * Real.log α) - Real.log α by ring, Real.exp_sub,
          Real.exp_log hα]
      rw [h4]
      field_simp
  have hsum : Tendsto (fun α => 3 * (Real.exp (-(κ' * a / 4 * Real.log α)) +
      Real.exp (-(κ' * c / 2 * α))) + ∑ j ∈ Finset.univ.erase ι, κ' * (α *
        Ex (P α) (X α) (fun _ => 1) (fun x => x j) (a * tu α))) atTop (𝓝 0) := by
    have h1 := lim_log (by positivity : 0 < κ' * a / 4) 0
    have h2 := lim_pow (by positivity : 0 < κ' * c / 2) 0
    simp only [pow_zero, one_mul] at h1 h2
    have h3 := tendsto_finsetSum (Finset.univ.erase ι) fun j hj =>
      (hoth j (Finset.ne_of_mem_erase hj)).const_mul κ'
    have h4 := ((h1.add h2).const_mul 3).add h3
    simpa using h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [hR] with α h1
    exact h1.ex_nonneg (Wt.one (ℱ := ℱ α) 0) (fun x _ => (e1_pos _ _ x).le) _
  filter_upwards [hR, ev_tu_lt] with α hRα h2
  have hα := hRα.hα
  have ht := (tu_pos h2.1).le
  have hW : Wt (ℱ α) 0 fun _ : Ω => (1 : ℝ) := Wt.one 0
  have hest := hRα.estab (l := κ' * α) (by positivity)
    (by have := min_le_right κ 1; nlinarith) le_rfl (mul_nonneg ha.le ht) hW
  have h3 : κ' * α / 4 * (a * tu α - 0) = κ' * a / 4 * Real.log α := by
    rw [← mul_tu h2.1]; ring
  have h4 : κ' * α * c / 2 = κ' * c / 2 * α := by ring
  rw [h3, h4] at hest
  have hci : ∀ j : Fin d, Continuous fun x : Fin d → ℝ => κ' * (α * x j) := fun j => by fun_prop
  have hcs : Continuous fun x : Fin d → ℝ => ∑ j ∈ Finset.univ.erase ι, κ' * (α * x j) :=
    continuous_finsetSum _ fun j _ => hci j
  have hpt : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, e1 (κ * α) ι x ≤
      3 * es ρ 0 (κ' * α) x + ∑ j ∈ Finset.univ.erase ι, κ' * (α * x j) := by
    intro x hx
    set y := ∑ j ∈ Finset.univ.erase ι, κ' * (α * x j) with hy
    have hy0 : 0 ≤ y := Finset.sum_nonneg fun j _ => by
      have h : 0 ≤ x j := hx.1 j
      positivity
    have hle1 : e1 (κ * α) ι x ≤ Real.exp (-(κ' * α * x ι)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have := hx.1 ι
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hα.le) this
    rcases le_or_gt 1 y with h5 | h5
    · have h6 : Real.exp (-(κ' * α * x ι)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h : 0 ≤ x ι := hx.1 ι
        have : 0 ≤ κ' * α * x ι := by positivity
        linarith
      have h7 : 0 ≤ es ρ 0 (κ' * α) x := (Real.exp_pos _).le
      linarith
    · have h6 : κ' * α * weightedFreq ρ x ≤ κ' * α * x ι + y := by
        unfold weightedFreq
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ι), mul_add, Finset.mul_sum, hy]
        refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
        · have h8 := hx.1 ι
          have h9 : x ι * ρ ι ≤ x ι * 1 := mul_le_mul_of_nonneg_left (hcst.rho_le_one ι) h8
          rw [mul_one] at h9
          exact mul_le_mul_of_nonneg_left h9 (by positivity)
        · have h8 := hx.1 j
          have h9 : x j * ρ j ≤ x j * 1 := mul_le_mul_of_nonneg_left (hcst.rho_le_one j) h8
          rw [mul_one] at h9
          rw [← mul_assoc κ' α (x j)]
          exact mul_le_mul_of_nonneg_left h9 (by positivity)
      have h7 : Real.exp (-(κ' * α * x ι)) ≤ 3 * es ρ 0 (κ' * α) x := by
        unfold es
        have h8 : Real.exp (-(κ' * α * x ι)) ≤
            Real.exp 1 * Real.exp (-(0 + κ' * α * weightedFreq ρ x)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
        have h9 := Real.exp_one_lt_three.le
        exact h8.trans (mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le)
      linarith
  have hce : Continuous fun x : Fin d → ℝ => 3 * es ρ 0 (κ' * α) x :=
    continuous_const.mul (continuous_es ρ 0 (κ' * α))
  have h5 := hRα.ex_mono hW (g := fun x => 3 * es ρ 0 (κ' * α) x +
    ∑ j ∈ Finset.univ.erase ι, κ' * (α * x j)) (continuous_e1 _ ι) (hce.add hcs) hpt (a * tu α)
  rw [hRα.ex_add hW hce hcs, ex_const_mul] at h5
  refine h5.trans (add_le_add (mul_le_mul_of_nonneg_left hest (by norm_num)) (le_of_eq ?_))
  unfold Ex
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  · intro j _
    obtain ⟨M, -, hM⟩ := cube_bdd (hci j)
    exact hRα.int hW (hci j).measurable hM _

/-- **No fixation within one time unit** of a time at which some colony is nearly empty. -/
private theorem nofix_lim (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α)) {a : ℝ}
    (ha : 0 ≤ a) {Z : ℝ → Ω → ℝ} (hZ : ∀ᶠ α in atTop, Wt (ℱ α) (a * tu α) (Z α)) (j : Fin d)
    (h : Tendsto (fun α => Ex (P α) (X α) (Z α) (fun x => x j) (a * tu α)) atTop (𝓝 0)) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Tendsto (fun α => Ex (P α) (X α) (Z α) (ind {1}) ((a + 1 - δ) * tu α)) atTop (𝓝 0) := by
  obtain ⟨α0, hR0⟩ := hR.exists
  have hc := hR0.cst.c_pos
  have h2 : Tendsto (fun α : ℝ => Real.exp (-(c / (2 * Real.exp 1) * Real.exp (δ * Real.log α))))
      atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    refine Tendsto.const_mul_atTop (by positivity) (Real.tendsto_exp_atTop.comp ?_)
    exact Real.tendsto_log_atTop.const_mul_atTop hδ
  have h3 := h2.add (h.const_mul 2)
  rw [mul_zero, add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
  · filter_upwards [hR, hZ] with α h h'
    exact h.ex_nonneg h' (fun x _ => (ind_bounds _ x).1) _
  filter_upwards [hR, hZ, ev_tu_lt] with α hRα hZα h4
  have hα := hRα.hα
  have ht := (tu_pos h4.1).le
  have h6 := hRα.nofix j (t0 := a * tu α) (T := (a + 1 - δ) * tu α) (mul_nonneg ha ht)
    (mul_le_mul_of_nonneg_right (by linarith) ht) hZα
  refine h6.trans (add_le_add (Real.exp_le_exp.2 (neg_le_neg ?_)) le_rfl)
  have h7 : (α + 1) * ((a + 1 - δ) * tu α - a * tu α) ≤ (1 - δ) * Real.log α + 1 := by
    have h8 : (α + 1) * ((a + 1 - δ) * tu α - a * tu α) =
        (1 - δ) * (α * tu α) + (1 - δ) * tu α := by ring
    rw [h8, mul_tu h4.1]
    have h9 : tu α ≤ 1 := by
      unfold tu
      rw [div_le_one hα]
      exact (Real.log_le_sub_one_of_pos hα).trans (by linarith)
    nlinarith
  have h10 : Real.exp (δ * Real.log α) / Real.exp 1 ≤
      (α + 1) * Real.exp (-((α + 1) * ((a + 1 - δ) * tu α - a * tu α))) := by
    have h11 : Real.exp (δ * Real.log α) / Real.exp 1 =
        α * Real.exp (-((1 - δ) * Real.log α + 1)) := by
      rw [show δ * Real.log α = Real.log α - (1 - δ) * Real.log α by ring, Real.exp_sub,
        Real.exp_log hα, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
      field_simp
    rw [h11]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg h7)) (Real.exp_pos _).le
      (by linarith)
  calc c / (2 * Real.exp 1) * Real.exp (δ * Real.log α)
      = c / 2 * (Real.exp (δ * Real.log α) / Real.exp 1) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h10 (by positivity)

/-- **No fixation before the last colony is populated.** -/
private theorem lower_lt (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hL : ∀ᶠ α in atTop, IsFounderLimit α (μ α) b ρ ι (P α) (X α)) {m : Fin d → ℕ}
    (hm0 : m ι = 0) (hm : ∀ i k, i ≠ k → 0 < b k i → m k ≤ m i + 1) {γ C0 : ℝ} (hγ : γ < 1)
    (hC0 : 0 ≤ C0) (hμu : ∀ᶠ α in atTop, μ α ≤ C0 * Real.exp (γ * Real.log α)) (j : Fin d)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (ind {1})
      ((m j * (1 - γ) + 1 - δ + 1 - δ) * tu α)) atTop (𝓝 0) := by
  have ha : 0 ≤ m j * (1 - γ) + 1 - δ := by
    have : 0 ≤ (m j : ℝ) * (1 - γ) := mul_nonneg (Nat.cast_nonneg _) (sub_pos.2 hγ).le
    linarith
  obtain ⟨K, hK, hKb⟩ := mean_level hR hL hm0 hm hγ hC0 hμu ha j
  refine nofix_lim hR ha (Eventually.of_forall fun α => Wt.one _) j ?_ hδ hδ1
  have h1 := (lim_log hδ (m j)).const_mul K
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hR] with α h
    exact h.ex_nonneg (Wt.one (ℱ := ℱ α) 0) (fun x hx => hx.1 j) _
  filter_upwards [hKb] with α h2
  refine h2.trans_eq ?_
  congr 3
  ring

/-- **No fixation before two time units.** -/
private theorem lower_one (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hL : ∀ᶠ α in atTop, IsFounderLimit α (μ α) b ρ ι (P α) (X α)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (ind {1}) ((1 - δ + 1 - δ) * tu α)) atTop
      (𝓝 0) := by
  obtain ⟨α0, hR0⟩ := hR.exists
  have hc := hR0.cst.c_pos
  refine nofix_lim hR (sub_nonneg.2 hδ1) (Eventually.of_forall fun α => Wt.one _) ι ?_ hδ hδ1
  have h1 := (lim_log hδ 0).const_mul (1 / (2 * c))
  simp only [pow_zero, one_mul, mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hR] with α h
    exact h.ex_nonneg (Wt.one (ℱ := ℱ α) 0) (fun x hx => hx.1 ι) _
  filter_upwards [hR, hL, ev_tu_lt] with α hRα hLα h2
  have hα := hRα.hα
  have h3 := hRα.founder_total hLα (t := (1 - δ) * tu α)
    (mul_nonneg (sub_nonneg.2 hδ1) (tu_pos h2.1).le) ι
  have h4 : Real.exp (α * ((1 - δ) * tu α)) / (2 * α) = Real.exp (-(δ * Real.log α)) / 2 := by
    rw [show α * ((1 - δ) * tu α) = (1 - δ) * (α * tu α) by ring, mul_tu h2.1,
      show (1 - δ) * Real.log α = -(δ * Real.log α) + Real.log α by ring, Real.exp_add,
      Real.exp_log hα]
    field_simp
  rw [h4] at h3
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

end Epidemic1

section Absorb

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → Fin d → ℝ}

/-- No visit to small resident mass at the times in `S`. -/
private noncomputable def nov (ρ : Fin d → ℝ) (X : ℝ≥0 → Ω → Fin d → ℝ) (e : ℝ) (S : Finset ℝ)
    (ω : Ω) : ℝ :=
  ∏ s ∈ S, ind {x | e < vv ρ x} (X s.toNNReal ω)

private theorem measurableSet_gt (ρ : Fin d → ℝ) (e : ℝ) : MeasurableSet {x | e < vv ρ x} :=
  measurableSet_lt measurable_const (continuous_vv ρ).measurable

private theorem Run.nov_wt (hR : Run c B α μ b ρ ℱ P X) (e : ℝ) (S : Finset ℝ) {t : ℝ}
    (hS : ∀ s ∈ S, s ≤ t) : Wt ℱ t (nov ρ X e S) := by
  refine ⟨?_, fun ω => Finset.prod_nonneg fun s _ => (ind_bounds _ _).1, fun ω =>
    Finset.prod_le_one₀ (fun s _ => (ind_bounds _ _).1) fun s _ => (ind_bounds _ _).2⟩
  unfold nov
  refine Finset.stronglyMeasurable_fun_prod _ fun s hs => ?_
  have h1 : StronglyMeasurable[ℱ t.toNNReal] (X s.toNNReal) :=
    (hR.sol.2.2.1 _).mono (ℱ.mono (Real.toNNReal_le_toNNReal (hS s hs)))
  exact ((measurable_ind (measurableSet_gt ρ e)).comp h1.measurable).stronglyMeasurable

/-- After a visit to resident mass at most `e`, the mean resident mass stays at most `e`. -/
private theorem Run.grid (hR : Run c B α μ b ρ ℱ P X) {e : ℝ} (S : Finset ℝ) :
    (∀ s ∈ S, 0 ≤ s) → ∀ t, (∀ s ∈ S, s ≤ t) →
      ∫ ω, (1 - nov ρ X e S ω) * (vv ρ (X t.toNNReal ω) - e) ∂P ≤ 0 := by
  classical
  have := hR.prob
  induction S using Finset.induction_on_max with
  | empty => intro _ t _; simp [nov]
  | insert a S ha ih =>
    intro h0 t ht
    have ha0 : 0 ≤ a := h0 a (Finset.mem_insert_self a S)
    have hat : a ≤ t := ht a (Finset.mem_insert_self a S)
    have hnot : a ∉ S := fun h => lt_irrefl _ (ha a h)
    have hih := ih (fun s hs => h0 s (Finset.mem_insert_of_mem hs)) t
      fun s hs => ht s (Finset.mem_insert_of_mem hs)
    set Z : Ω → ℝ := fun ω => nov ρ X e S ω * (1 - ind {x | e < vv ρ x} (X a.toNNReal ω)) with hZ
    have hZw : Wt ℱ a Z := by
      refine hR.wt (f := fun x => 1 - ind {x | e < vv ρ x} x)
        (hR.nov_wt e S fun s hs => (ha s hs).le)
        (measurable_const.sub (measurable_ind (measurableSet_gt ρ e))) fun x _ => ?_
      have := ind_bounds {x | e < vv ρ x} x
      constructor <;> linarith
    have hsplit : ∀ ω, (1 - nov ρ X e (insert a S) ω) * (vv ρ (X t.toNNReal ω) - e) =
        (1 - nov ρ X e S ω) * (vv ρ (X t.toNNReal ω) - e) +
          Z ω * (vv ρ (X t.toNNReal ω) - e) := by
      intro ω
      have : nov ρ X e (insert a S) ω =
          ind {x | e < vv ρ x} (X a.toNNReal ω) * nov ρ X e S ω := by
        unfold nov
        rw [Finset.prod_insert hnot]
      rw [this, hZ]
      ring
    have hcv : Continuous fun x : Fin d → ℝ => vv ρ x - e := (continuous_vv ρ).sub continuous_const
    obtain ⟨M, hM0, hM⟩ := cube_bdd hcv
    have hZ' : Wt ℱ a fun ω => 1 - nov ρ X e S ω := by
      have h1 := hR.nov_wt e S (t := a) fun s hs => (ha s hs).le
      refine ⟨stronglyMeasurable_const.sub h1.sm, fun ω => ?_, fun ω => ?_⟩
      · have := h1.le ω; linarith
      · have := h1.nn ω; linarith
    have hi1 := hR.int hZ' hcv.measurable hM t
    have hi2 := hR.int hZw hcv.measurable hM t
    rw [integral_congr_ae (ae_of_all _ hsplit), integral_add hi1 hi2]
    have hi3 : Integrable Z P := by
      have := hR.int hZw measurable_const (f := fun _ => (1 : ℝ)) (M := 1)
        (fun _ _ => by simp) t
      simpa using this
    have h2 : ∫ ω, Z ω * (vv ρ (X t.toNNReal ω) - e) ∂P ≤ 0 := by
      have h3 := hR.vv_le ha0 hat hZw
      have hv : ∀ s : ℝ, Integrable (fun ω => Z ω * vv ρ (X s.toNNReal ω)) P := fun s =>
        hR.int hZw (continuous_vv ρ).measurable (M := 1) (fun x hx => by
          have := vv_bounds hR.cst hx
          rw [abs_of_nonneg this.1]; exact this.2) s
      have h4 : ∀ s : ℝ, ∫ ω, Z ω * (vv ρ (X s.toNNReal ω) - e) ∂P =
          Ex P X Z (vv ρ) s - (∫ ω, Z ω ∂P) * e := by
        intro s
        unfold Ex
        rw [← integral_mul_const, ← integral_sub (hv s) (hi3.mul_const e)]
        exact integral_congr_ae (ae_of_all _ fun ω => by ring)
      have h5 : ∫ ω, Z ω * (vv ρ (X a.toNNReal ω) - e) ∂P ≤ 0 := by
        refine integral_nonpos fun ω => ?_
        change Z ω * (vv ρ (X a.toNNReal ω) - e) ≤ 0
        by_cases hω : e < vv ρ (X a.toNNReal ω)
        · have : ind {x | e < vv ρ x} (X a.toNNReal ω) = 1 := by simp [ind, hω]
          rw [hZ]
          simp [this]
        · exact mul_nonpos_of_nonneg_of_nonpos (hZw.nn ω) (by linarith [not_lt.1 hω])
      rw [h4] at h5 ⊢
      linarith
    linarith

private theorem Run.path (hR : Run c B α μ b ρ ℱ P X) (ω : Ω) :
    Continuous fun r : ℝ => X r.toNNReal ω := Sol.path hR.sol ω

private theorem Run.mem (hR : Run c B α μ b ρ ℱ P X) (t : ℝ≥0) (ω : Ω) :
    X t ω ∈ Set.Icc (0 : Fin d → ℝ) 1 := Sol.mem hR.sol t ω

private theorem Run.meas (hR : Run c B α μ b ρ ℱ P X) (t : ℝ≥0) : Measurable (X t) :=
  (Sol.sm hR.sol t).measurable

/-- Visits to `1` followed by resident mass at least `η` have small probability. -/
private theorem Run.visit (hR : Run c B α μ b ρ ℱ P X) {t e η : ℝ} (ht : 0 ≤ t) (he : 0 < e)
    (hη : 0 < η) : P {ω | ∃ s, 0 ≤ s ∧ s ≤ t ∧ X s.toNNReal ω = 1 ∧
      η ≤ vv ρ (X t.toNNReal ω)} ≤ ENNReal.ofReal (e / η) := by
  classical
  have := hR.prob
  set pr : ℝ → ℝ := fun r => max 0 (min r t) with hpr
  have hprc : Continuous pr := continuous_const.max (continuous_id.min continuous_const)
  have hpr0 : ∀ r, 0 ≤ pr r := fun r => le_max_left _ _
  have hprt : ∀ r, pr r ≤ t := fun r => max_le ht (min_le_right _ _)
  set q := TopologicalSpace.denseSeq ℝ
  set A : ℕ → Set Ω := fun n => {ω | ∃ i < n, vv ρ (X (pr (q i)).toNNReal ω) ≤ e ∧
    η ≤ vv ρ (X t.toNNReal ω)} with hA
  have hmono : Monotone A := fun n m hnm ω ⟨i, hi, h⟩ => ⟨i, hi.trans_le hnm, h⟩
  have hAn : ∀ n, P (A n) ≤ ENNReal.ofReal (e / η) := by
    intro n
    set S : Finset ℝ := (Finset.range n).image fun i => pr (q i) with hS
    have hS0 : ∀ s ∈ S, 0 ≤ s := fun s hs => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs; exact hpr0 _
    have hSt : ∀ s ∈ S, s ≤ t := fun s hs => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs; exact hprt _
    have hw := hR.nov_wt e S hSt
    have hw' : Wt ℱ t fun ω => 1 - nov ρ X e S ω := by
      refine ⟨stronglyMeasurable_const.sub hw.sm, fun ω => ?_, fun ω => ?_⟩
      · have := hw.le ω; linarith
      · have := hw.nn ω; linarith
    have hint : Integrable (fun ω => (1 - nov ρ X e S ω) * vv ρ (X t.toNNReal ω)) P :=
      hR.int hw' (continuous_vv ρ).measurable (M := 1) (fun x hx => by
        have := vv_bounds hR.cst hx
        rw [abs_of_nonneg this.1]; exact this.2) t
    have hi3 : Integrable (fun ω => 1 - nov ρ X e S ω) P := by
      have := hR.int hw' measurable_const (f := fun _ => (1 : ℝ)) (M := 1) (fun _ _ => by simp) t
      simpa using this
    have h1 := hR.grid (e := e) S hS0 t hSt
    have h2 : ∫ ω, (1 - nov ρ X e S ω) * vv ρ (X t.toNNReal ω) ∂P ≤ e := by
      have h3 : ∫ ω, (1 - nov ρ X e S ω) * (vv ρ (X t.toNNReal ω) - e) ∂P =
          ∫ ω, (1 - nov ρ X e S ω) * vv ρ (X t.toNNReal ω) ∂P -
            (∫ ω, (1 - nov ρ X e S ω) ∂P) * e := by
        rw [← integral_mul_const, ← integral_sub hint (hi3.mul_const e)]
        exact integral_congr_ae (ae_of_all _ fun ω => by ring)
      have h4 : ∫ ω, (1 - nov ρ X e S ω) ∂P ≤ 1 := by
        have := integral_mono hi3 (integrable_const (1 : ℝ)) fun ω => hw'.le ω
        simpa using this
      rw [h3] at h1
      nlinarith
    have h5 := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω =>
      mul_nonneg (hw'.nn ω) (vv_bounds hR.cst (hR.mem t.toNNReal ω)).1) hint η
    have h6 : A n ⊆ {ω | η ≤ (1 - nov ρ X e S ω) * vv ρ (X t.toNNReal ω)} := by
      rintro ω ⟨i, hi, h7, h8⟩
      have h9 : nov ρ X e S ω = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)) ?_
        simp [ind, h7]
      change η ≤ (1 - nov ρ X e S ω) * vv ρ (X t.toNNReal ω)
      rw [h9, sub_zero, one_mul]
      exact h8
    refine (measure_mono h6).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hη, mul_comm]
    exact h5.trans h2
  have hsub : {ω | ∃ s, 0 ≤ s ∧ s ≤ t ∧ X s.toNNReal ω = 1 ∧ η ≤ vv ρ (X t.toNNReal ω)} ⊆
      ⋃ n, A n := by
    rintro ω ⟨s, hs0, hst, hs1, hsη⟩
    have hc : Continuous fun r => vv ρ (X (pr r).toNNReal ω) :=
      (continuous_vv ρ).comp ((hR.path ω).comp hprc)
    have hs : pr s = s := by rw [hpr]; simp [hs0, hst]
    have h0 : vv ρ (X (pr s).toNNReal ω) < e := by
      rw [hs, hs1]
      have : weightedFreq ρ (1 : Fin d → ℝ) = 1 :=
        (hR.cst.freq_eq_one_iff ⟨zero_le_one, le_rfl⟩).2 rfl
      unfold vv
      rw [this, sub_self]
      exact he
    obtain ⟨i, hr⟩ := (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open
      (isOpen_Iio.preimage hc) ⟨s, h0⟩
    exact Set.mem_iUnion.2 ⟨i + 1, i, Nat.lt_succ_self i, le_of_lt hr, hsη⟩
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le hAn

/-- **Fixation is absorbing.** -/
private theorem Run.absorb (hR : Run c B α μ b ρ ℱ P X) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → X s.toNNReal ω = 1 → X t.toNNReal ω = 1 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → ∀ᵐ ω ∂P, ∀ s, 0 ≤ s → s ≤ t → X s.toNNReal ω = 1 →
      X t.toNNReal ω = 1 := by
    intro t ht
    have h2 : ∀ m : ℕ, P {ω | ∃ s, 0 ≤ s ∧ s ≤ t ∧ X s.toNNReal ω = 1 ∧
        1 / ((m : ℝ) + 1) ≤ vv ρ (X t.toNNReal ω)} = 0 := by
      intro m
      have hη : 0 < 1 / ((m : ℝ) + 1) := by positivity
      have hlim : Tendsto (fun e : ℝ => ENNReal.ofReal (e / (1 / ((m : ℝ) + 1)))) (𝓝[>] 0)
          (𝓝 0) := by
        have h3 : Continuous fun e : ℝ => ENNReal.ofReal (e / (1 / ((m : ℝ) + 1))) :=
          ENNReal.continuous_ofReal.comp (continuous_id.div_const _)
        refine (h3.tendsto' 0 0 ?_).mono_left nhdsWithin_le_nhds
        simp
      refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
      filter_upwards [self_mem_nhdsWithin] with e he
      exact hR.visit ht he hη
    have h3 := measure_iUnion_null h2
    rw [ae_iff]
    refine measure_mono_null ?_ h3
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨s, hs0, hst, hs1, hne⟩ := hω
    have hv : 0 < vv ρ (X t.toNNReal ω) := by
      have hb := vv_bounds hR.cst (hR.mem t.toNNReal ω)
      refine lt_of_le_of_ne hb.1 fun h => hne ?_
      refine (hR.cst.freq_eq_one_iff (hR.mem _ ω)).1 ?_
      unfold vv at h
      linarith
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hv
    exact Set.mem_iUnion.2 ⟨m, s, hs0, hst, hs1, hm.le⟩
  have h2 : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ (q : ℝ) → ∀ s : ℝ, 0 ≤ s → s ≤ q → X s.toNNReal ω = 1 →
      X (q : ℝ).toNNReal ω = 1 := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 ≤ (q : ℝ)
    · filter_upwards [h1 q hq] with ω h _ using h
    · exact ae_of_all _ fun ω h => absurd h hq
  filter_upwards [h2] with ω h s t hs hst hs1
  rcases hst.eq_or_lt with h3 | h3
  · rw [← h3]; exact hs1
  by_contra hne
  have ho : IsOpen {r : ℝ | X r.toNNReal ω ≠ 1} := isOpen_ne.preimage (hR.path ω)
  obtain ⟨u, hu, hsub⟩ := Metric.isOpen_iff.1 ho t hne
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt h3 (by linarith : t - u < t))
  refine hsub (show (q : ℝ) ∈ Metric.ball t u from ?_)
    (h q (hs.trans ((le_max_left _ _).trans hq1.le)) s hs ((le_max_left _ _).trans hq1.le) hs1)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [(le_max_right s (t - u)).trans_lt hq1]

/-- Probabilities as weighted expectations. -/
private theorem Run.prob_ind (hR : Run c B α μ b ρ ℱ P X) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) (t : ℝ) :
    P {ω | X t.toNNReal ω ∈ S} = ENNReal.ofReal (Ex P X (fun _ => 1) (ind S) t) := by
  have := hR.prob
  have h1 : Ex P X (fun _ => 1) (ind S) t = P.real {ω | X t.toNNReal ω ∈ S} := by
    have h2 := integral_indicator_one (μ := P) ((hR.meas t.toNNReal) hS)
    refine Eq.trans ?_ h2
    unfold Ex
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [one_mul, ind]
    rfl
  rw [h1, ofReal_measureReal]

/-- Deviations of the rescaled fixation time, in terms of the state at two times. -/
private theorem Run.dev (hR : Run c B α μ b ρ ℱ P X) {u r ε : ℝ} (hu : 0 < u) (hr : 0 < r)
    (hε : 0 < ε) : P {ω | ε ≤ |u⁻¹ * fixationTime X ω - r|} ≤
      ENNReal.ofReal (Ex P X (fun _ => 1) (ind {1}ᶜ) ((r + ε / 2) * u)) +
        ENNReal.ofReal (Ex P X (fun _ => 1) (ind {1}) ((r - ε / 2) * u)) := by
  rw [← hR.prob_ind (measurableSet_singleton _).compl, ← hR.prob_ind (measurableSet_singleton _)]
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hR.absorb] with ω habs hω
  change ε ≤ |u⁻¹ * fixationTime X ω - r| at hω
  by_cases h1 : X ((r + ε / 2) * u).toNNReal ω = 1
  · right
    change X ((r - ε / 2) * u).toNNReal ω = 1
    have h2 : 0 < (r + ε / 2) * u := by positivity
    have hmem : ((r + ε / 2) * u).toNNReal ∈ {t | 0 < t ∧ X t ω = 1} :=
      ⟨Real.toNNReal_pos.2 h2, h1⟩
    have h3 : (fixationTime X ω : ℝ) ≤ (r + ε / 2) * u := by
      have : fixationTime X ω ≤ ((r + ε / 2) * u).toNNReal := csInf_le (OrderBot.bddBelow _) hmem
      have h4 : (fixationTime X ω : ℝ) ≤ (((r + ε / 2) * u).toNNReal : ℝ) := by exact_mod_cast this
      rwa [Real.coe_toNNReal _ h2.le] at h4
    have h4 : u⁻¹ * fixationTime X ω ≤ r + ε / 2 := by
      rw [inv_mul_le_iff₀ hu]; linarith
    have h5 : u⁻¹ * fixationTime X ω ≤ r - ε := by
      rcases le_abs.1 hω with h | h <;> linarith
    rw [inv_mul_le_iff₀ hu] at h5
    have h6 : (fixationTime X ω : ℝ) < (r - ε / 2) * u := by nlinarith
    have h7 : 0 ≤ (r - ε / 2) * u := (fixationTime X ω).2.trans h6.le
    have h8 : fixationTime X ω < ((r - ε / 2) * u).toNNReal := by
      rw [Real.lt_toNNReal_iff_coe_lt]; exact h6
    obtain ⟨s, ⟨-, hs1⟩, hs2⟩ := exists_lt_of_csInf_lt ⟨_, hmem⟩ h8
    refine habs s _ s.2 ?_ (by rwa [Real.toNNReal_coe])
    have : (s : ℝ) < (((r - ε / 2) * u).toNNReal : ℝ) := by exact_mod_cast hs2
    rw [Real.coe_toNNReal _ h7] at this
    exact this.le
  · left
    exact h1

end Absorb

section Chain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B : ℝ} {μ : ℝ → ℝ} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
  {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ} {ι : Fin d}

private theorem mig_le (hμu : ∃ γ C0 : ℝ, γ < 1 ∧ ∀ᶠ α in atTop,
    μ α ≤ C0 * Real.exp (γ * Real.log α)) {B : ℝ} (hB : 0 < B) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ α in atTop, μ α * B ≤ δ * α := by
  obtain ⟨γ, C0, hγ, h⟩ := hμu
  have h1 := ((lim_log (sub_pos.2 hγ) 0).const_mul (C0 * B)).eventually
    (Iic_mem_nhds (by simpa using hδ : C0 * B * 0 < δ))
  filter_upwards [h, h1, ev_tu_lt] with α h2 h3 h4
  have hα : 0 < α := by linarith [h4.1]
  simp only [pow_zero, one_mul] at h3
  have h5 : Real.exp (-((1 - γ) * Real.log α)) = Real.exp (γ * Real.log α) / α := by
    rw [show -((1 - γ) * Real.log α) = γ * Real.log α - Real.log α by ring, Real.exp_sub,
      Real.exp_log hα]
  rw [h5, ← mul_div_assoc, div_le_iff₀ hα] at h3
  have := mul_le_mul_of_nonneg_right h2 hB.le
  linarith

/-- **An established colony establishes its neighbours.** -/
private theorem chain_step (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    {γ C0 c0 : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1) (hc0 : 0 < c0)
    (hμu : ∀ᶠ α in atTop, μ α ≤ C0 * Real.exp (γ * Real.log α))
    (hμl : ∀ᶠ α in atTop, c0 * Real.exp (γ * Real.log α) ≤ μ α) {j k : Fin d} (hkj : k ≠ j)
    (hb : 0 < b j k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {a : ℝ} (ha : 0 ≤ a)
    (h : Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (e1 (2 * δ * c * α) k) (a * tu α)) atTop
      (𝓝 0)) :
    Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (e1 (2 * δ * c * α) j)
      ((a + (1 - γ) * (1 + 12 * δ) + δ) * tu α)) atTop (𝓝 0) := by
  obtain ⟨α0, hR0⟩ := hR.exists
  have hc := hR0.cst.c_pos
  have hc1 := hR0.cst.c_one j
  set Δ := (1 - γ) * (1 + 12 * δ) with hΔ
  have hΔ0 : 0 < Δ := mul_pos (sub_pos.2 hγ) (by positivity)
  have hμB := mig_le ⟨γ, C0, hγ, hμu⟩ hR0.cst.B_pos hδ
  set K := 2 * δ ^ 2 * c * c0 * b j k with hK
  have hKp : 0 < K := by positivity
  -- all error terms
  have hlim : Tendsto (fun α => Real.exp (-(K * √(Real.log α))) +
      (Ex (P α) (X α) (fun _ => 1) (e1 (2 * δ * c * α) k) (a * tu α) +
        (Δ + δ) / δ * (Real.log α * Real.exp (-(δ / 2 * √(Real.log α))))) +
      1 / K * (Real.log α * Real.exp (-(δ ^ 2 * c * Real.log α)))) atTop (𝓝 0) := by
    have h1 := lim_sqrt hKp 0
    have h2 := (lim_sqrt (half_pos hδ) 1).const_mul ((Δ + δ) / δ)
    have h3 := (lim_log (by positivity : 0 < δ ^ 2 * c) 1).const_mul (1 / K)
    have h4 := (h1.add (h.add h2)).add h3
    simpa using h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hR] with α h1
    exact h1.ex_nonneg (Wt.one (ℱ := ℱ α) 0) (fun x _ => (e1_pos _ _ x).le) _
  have hbig : ∀ᶠ α : ℝ in atTop, √(Real.log α) * Real.exp (γ * Real.log α) ≤ 2 * δ * c * α := by
    have h1 := (lim_log (sub_pos.2 hγ) 1).eventually (Iic_mem_nhds
      (by positivity : 0 < 2 * δ * c))
    filter_upwards [h1, ev_tu_lt] with α h2 h3
    have hα : 0 < α := by linarith [h3.1]
    simp only [pow_one] at h2
    have h5 : Real.exp (-((1 - γ) * Real.log α)) = Real.exp (γ * Real.log α) / α := by
      rw [show -((1 - γ) * Real.log α) = γ * Real.log α - Real.log α by ring, Real.exp_sub,
        Real.exp_log hα]
    rw [h5, ← mul_div_assoc, div_le_iff₀ hα] at h2
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) h2
    rw [Real.sqrt_le_left (by linarith [h3.2])]
    nlinarith [h3.2]
  filter_upwards [hR, hμB, hμl, hbig, ev_tu_lt] with α hRα hμBα hμlα hbα hα1
  have hα := hRα.hα
  have ht := tu_pos hα1.1
  have hαt := mul_tu hα1.1
  have hL := hα1.2
  have hW : Wt (ℱ α) 0 fun _ : Ω => (1 : ℝ) := Wt.one 0
  set L := Real.log α with hLd
  set E := Real.exp (γ * L) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hsq1 : 1 ≤ √L := by rw [Real.one_le_sqrt]; exact hL
  have hsqs : √L * √L = L := Real.mul_self_sqrt (by linarith)
  set l1 := √L * E with hl1
  have hl1p : 0 < l1 := by positivity
  have hl1s : √L ≤ l1 := le_mul_of_one_le_right (by positivity) hE1
  have hαL : L ≤ α := (Real.log_le_sub_one_of_pos hα).trans (by linarith)
  have hμp : 0 < μ α := lt_of_lt_of_le (by positivity) hμlα
  -- the neighbour is populated by more than `1 / l1`
  have hgr : ∀ r ∈ Set.Ioo ((a + Δ) * tu α) ((a + Δ + δ) * tu α),
      Ex (P α) (X α) (fun _ => 1) (e1 (1 / (1 / l1)) k) r ≤
        Ex (P α) (X α) (fun _ => 1) (e1 (2 * δ * c * α) k) (a * tu α) +
          (Δ + δ) / δ * (L * Real.exp (-(δ / 2 * √L))) := by
    intro r hr
    rw [one_div_one_div]
    have h1 : a * tu α < r := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by linarith) ht.le) hr.1
    refine (hRα.grow (j := k) hδ hδ1 hl1p hbα le_rfl hμBα (mul_nonneg ha ht.le) h1 ?_
      (hW.mono (mul_nonneg ha ht.le))).trans (add_le_add le_rfl ?_)
    · have h2 : Real.log (2 * δ * c * α / l1) ≤ (1 - γ) * L := by
        rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hl1p]
        have h3 : Real.exp ((1 - γ) * L) * E = α := by
          rw [hE, ← Real.exp_add, show (1 - γ) * L + γ * L = L by ring, hLd, Real.exp_log hα]
        have h4 : 2 * δ * c * α ≤ 1 * α := by
          refine mul_le_mul_of_nonneg_right ?_ hα.le
          nlinarith
        calc 2 * δ * c * α ≤ 1 * α := h4
          _ ≤ √L * α := mul_le_mul_of_nonneg_right hsq1 hα.le
          _ = Real.exp ((1 - γ) * L) * l1 := by rw [hl1, ← h3]; ring
      refine h2.trans ?_
      have h5 : Δ * tu α ≤ r - a * tu α := by
        have h := hr.1
        have h' : (a + Δ) * tu α = a * tu α + Δ * tu α := by ring
        linarith
      have h6 : 0 ≤ (1 - 3 * δ) * α := mul_nonneg (by linarith) hα.le
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 h6)
      have h7 : (1 - 3 * δ) * α * (Δ * tu α) = (1 - 3 * δ) * (1 + 12 * δ) * ((1 - γ) * L) := by
        rw [← hαt, hΔ]; ring
      rw [h7]
      have h8 := delta_ineq hδ hδ1
      have h9 : 0 ≤ (1 - γ) * L := mul_nonneg (sub_pos.2 hγ).le (by linarith)
      exact le_mul_of_one_le_left h9 h8
    · have h2 : r - a * tu α ≤ (Δ + δ) * tu α := by
        have h := hr.2
        have h' : (a + Δ + δ) * tu α = a * tu α + (Δ + δ) * tu α := by ring
        linarith
      have h3 : Real.exp (-(l1 * δ / 2)) ≤ Real.exp (-(δ / 2 * √L)) := by
        have h := mul_le_mul_of_nonneg_left hl1s (half_pos hδ).le
        exact Real.exp_le_exp.2 (by linarith)
      have h4 : 0 ≤ r - a * tu α := by linarith
      calc α / δ * Real.exp (-(l1 * δ / 2)) * (r - a * tu α)
          ≤ α / δ * Real.exp (-(δ / 2 * √L)) * ((Δ + δ) * tu α) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h2 h4 (by positivity)
        _ = (Δ + δ) / δ * (α * tu α * Real.exp (-(δ / 2 * √L))) := by ring
        _ = _ := by rw [hαt]
  have hp0 : 0 ≤ Ex (P α) (X α) (fun _ => 1) (e1 (2 * δ * c * α) k) (a * tu α) +
      (Δ + δ) / δ * (L * Real.exp (-(δ / 2 * √L))) := by
    have := hRα.ex_nonneg hW (f := e1 (2 * δ * c * α) k) (fun x _ => (e1_pos _ _ x).le) (a * tu α)
    positivity
  have hadd : 0 ≤ a + Δ := by linarith
  have hinf := hRα.infect (l := 2 * δ * c * α) (ξ := 1 / l1) hδ hδ1 (by positivity) le_rfl hμBα
    hμp hkj hb (by positivity) (mul_nonneg hadd ht.le)
    (mul_le_mul_of_nonneg_right (by linarith) ht.le) (hW.mono (mul_nonneg hadd ht.le)) hp0 hgr
  refine hinf.trans ?_
  -- the infection rate
  have hrate : K / δ * (α / √L) ≤ 2 * δ * c * α * μ α * b j k * (1 / l1) := by
    have h1 : 2 * δ * c * α * (c0 * E) * b j k * (1 / l1) = K / δ * (α / √L) := by
      rw [hl1, hK]
      have : E ≠ 0 := by positivity
      have : √L ≠ 0 := by positivity
      field_simp
    rw [← h1]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hμlα (by positivity)) hb.le) (by positivity)
  refine add_le_add (add_le_add (Real.exp_le_exp.2 (neg_le_neg ?_)) le_rfl) ?_
  · have h1 : (a + Δ + δ) * tu α - (a + Δ) * tu α = δ * tu α := by ring
    rw [h1]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hrate (by positivity))
    have h2 : K / δ * (α / √L) * (δ * tu α) = K * ((α * tu α) / √L) := by
      field_simp
    rw [h2, hαt]
    congr 1
    rw [eq_div_iff (by positivity)]
    exact hsqs
  · have h1 : 0 < K / δ * (α / √L) := by positivity
    refine (div_le_div_of_nonneg_left (by positivity) h1 hrate).trans ?_
    have h2 : α / δ * Real.exp (-(2 * δ * c * α * δ / 2)) / (K / δ * (α / √L)) =
        1 / K * (√L * Real.exp (-(δ ^ 2 * c * α))) := by
      rw [show 2 * δ * c * α * δ / 2 = δ ^ 2 * c * α by ring]
      field_simp
    rw [h2]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (by linarith)) (by positivity)
    · calc √L = √L * 1 := (mul_one _).symm
        _ ≤ √L * √L := mul_le_mul_of_nonneg_left hsq1 (by positivity)
        _ = L := hsqs
    · exact neg_le_neg (mul_le_mul_of_nonneg_left hαL (by positivity))

/-- An established colony stays established. -/
private theorem persist_est (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α)) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hμB : ∀ᶠ α in atTop, μ α * B ≤ δ * α) {a a' : ℝ} (ha : 0 ≤ a)
    (haa : a ≤ a') {j : Fin d}
    (h : Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (e1 (2 * δ * c * α) j) (a * tu α)) atTop
      (𝓝 0)) :
    Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (e1 (2 * δ * c * α) j) (a' * tu α)) atTop
      (𝓝 0) := by
  rcases haa.eq_or_lt with h0 | h0
  · rw [← h0]; exact h
  obtain ⟨α0, hR0⟩ := hR.exists
  have hc := hR0.cst.c_pos
  have hlim : Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (e1 (2 * δ * c * α) j) (a * tu α) +
      (a' - a) / δ * (Real.log α * Real.exp (-(δ ^ 2 * c * Real.log α)))) atTop (𝓝 0) := by
    have h3 := (lim_log (by positivity : 0 < δ ^ 2 * c) 1).const_mul ((a' - a) / δ)
    have h4 := h.add h3
    simpa using h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hR] with α h1
    exact h1.ex_nonneg (Wt.one (ℱ := ℱ α) 0) (fun x _ => (e1_pos _ _ x).le) _
  filter_upwards [hR, hμB, ev_tu_lt] with α hRα hμBα hα1
  have hα := hRα.hα
  have ht := tu_pos hα1.1
  have hl : 0 < 2 * δ * c * α := by positivity
  have hαL : Real.log α ≤ α := (Real.log_le_sub_one_of_pos hα).trans (by linarith)
  have h1 : a * tu α < a' * tu α := mul_lt_mul_of_pos_right h0 ht
  refine (hRα.grow (j := j) hδ hδ1 hl le_rfl le_rfl hμBα (mul_nonneg ha ht.le) h1 ?_
    (Wt.one (ℱ := ℱ α) _)).trans (add_le_add le_rfl ?_)
  · rw [div_self hl.ne', Real.log_one]
    have : 0 ≤ (1 - 3 * δ) := by linarith
    have := sub_pos.2 h1
    positivity
  · have h2 : α / δ * Real.exp (-(2 * δ * c * α * δ / 2)) * (a' * tu α - a * tu α) =
        (a' - a) / δ * (α * tu α * Real.exp (-(δ ^ 2 * c * α))) := by
      rw [show 2 * δ * c * α * δ / 2 = δ ^ 2 * c * α by ring]; ring
    rw [h2, mul_tu hα1.1]
    have h3 : 0 ≤ (a' - a) / δ := div_nonneg (sub_nonneg.2 haa) hδ.le
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (by linarith [hα1.2])) h3
    have : 0 ≤ δ ^ 2 * c := by positivity
    nlinarith

/-- **Fixation for subcritical migration.** -/
private theorem upper_lt (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hL : ∀ᶠ α in atTop, IsFounderLimit α (μ α) b ρ ι (P α) (X α)) {a : Fin d → Fin d → ℝ}
    (hab : ∀ i k, i ≠ k → (0 < a i k ↔ 0 < b k i)) {m : Fin d → ℕ} (hm : Lv a ι m)
    {γ C0 c0 : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1) (hc0 : 0 < c0) (hC0 : 0 ≤ C0)
    (hμu : ∀ᶠ α in atTop, μ α ≤ C0 * Real.exp (γ * Real.log α))
    (hμl : ∀ᶠ α in atTop, c0 * Real.exp (γ * Real.log α) ≤ μ α) {N : ℕ} (hN : ∀ k, m k ≤ N)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (ind {1}ᶜ)
      ((N * (1 - γ) + 2 + ε) * tu α)) atTop (𝓝 0) := by
  obtain ⟨α0, hR0⟩ := hR.exists
  have hc := hR0.cst.c_pos
  -- choice of the small parameter
  obtain ⟨δ, hδ, hδ1, hδγ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ < 1 - γ ∧
      (N * 13 + 17) * δ ≤ ε := by
    refine ⟨min (1 / 4) (min ((1 - γ) / 2) (ε / (N * 13 + 17))), ?_, min_le_left _ _, ?_, ?_⟩
    · have := sub_pos.2 hγ
      positivity
    · refine (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt ?_)
      linarith
    · have h1 : min (1 / 4) (min ((1 - γ) / 2) (ε / (N * 13 + 17))) ≤ ε / (N * 13 + 17) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
  have hμB := mig_le ⟨γ, C0, hγ, hμu⟩ hR0.cst.B_pos hδ
  set s := (1 - γ) * (1 + 12 * δ) + δ with hs
  have hs0 : 0 ≤ s := by have := sub_pos.2 hγ; positivity
  have hstep : ∀ i k, i ≠ k → 0 < b k i → m k ≤ m i + 1 := fun i k hik hb =>
    hm.step i k hik ((hab i k hik).2 hb)
  have hpos : ∀ k, k ≠ ι → 1 ≤ m k := fun k hk => by
    obtain ⟨i, -, -, hi⟩ := hm.pre k hk; omega
  have hest : ∀ n : ℕ, ∀ k, m k = n → Tendsto (fun α => Ex (P α) (X α) (fun _ => 1)
      (e1 (2 * δ * c * α) k) ((δ + n * s) * tu α)) atTop (𝓝 0) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hkι : k = ι := by
        by_contra h
        have := hpos k h
        omega
      subst hkι
      have := estab_founder hR hL hm.zero hpos hstep hγ hC0 hμu hδ hδγ
        (κ := 2 * δ * c) (by positivity)
      simpa using this
    | succ n ih =>
      intro k hk
      have hkι : k ≠ ι := by
        rintro rfl
        have := hm.zero
        omega
      obtain ⟨i, hik, hai, hi⟩ := hm.pre k hkι
      have h1 := ih i (by omega)
      have h2 := chain_step hR hγ0 hγ hc0 hμu hμl hik ((hab i k hik).1 hai) hδ hδ1
        (by positivity) h1
      refine h2.congr fun α => ?_
      congr 2
      push_cast
      rw [hs]; ring
  have hall : ∀ k, Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (e1 (2 * δ * c * α) k)
      ((δ + N * s) * tu α)) atTop (𝓝 0) := fun k =>
    persist_est hR hδ hδ1 hμB (by positivity) (by
      have : (m k : ℝ) ≤ N := by exact_mod_cast hN k
      have := mul_le_mul_of_nonneg_right this hs0
      linarith) (hest (m k) k rfl)
  refine fix_of_tendsto hR hδ hδ1 hμB (a := δ + N * s) (by positivity) ?_
    (Eventually.of_forall fun α => Wt.one _) hall
  have h1 : (N : ℝ) * s ≤ N * (1 - γ) + N * (13 * δ) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hs]
    nlinarith
  linarith

end Chain

section Fast

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B : ℝ} {μ : ℝ → ℝ} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
  {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ} {ι : Fin d}

private theorem exists_eta {j : Fin d} {m : Fin d → ℕ} (hm : Lv b j m) : ∃ η, 0 < η ∧
    ∀ k, k ≠ j → ∃ i, i ≠ k ∧ m i < m k ∧ m k * η ≤ b i k := by
  have h1 : ∀ k, ∃ η, 0 < η ∧ (k ≠ j → ∃ i, i ≠ k ∧ m i < m k ∧ m k * η ≤ b i k) := by
    intro k
    by_cases hk : k = j
    · exact ⟨1, one_pos, fun h => absurd hk h⟩
    · obtain ⟨i, hik, hb, hi⟩ := hm.pre k hk
      have hmk : (0 : ℝ) < m k := by exact_mod_cast (by omega : 0 < m k)
      refine ⟨b i k / m k, by positivity, fun _ => ⟨i, hik, by omega, ?_⟩⟩
      rw [mul_div_cancel₀ _ hmk.ne']
  choose η hη0 hη using h1
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image Finset.univ η hne
  refine ⟨η k0, hη0 k0, fun k hk => ?_⟩
  obtain ⟨i, h2, h3, h4⟩ := hη k hk
  refine ⟨i, h2, h3, le_trans ?_ h4⟩
  exact mul_le_mul_of_nonneg_left (hk0 k (Finset.mem_univ k)) (Nat.cast_nonneg _)

/-- **Every colony is populated after one time unit** when migration is of order `α`. -/
private theorem mixed (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α)) {c0 : ℝ}
    (hc0 : 0 < c0) (hμl : ∀ᶠ α in atTop, c0 * α ≤ μ α) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {j : Fin d} {m : Fin d → ℕ} (hm : Lv b j m) :
    ∃ ν : ℝ → ℝ, (∀ᶠ α in atTop, 0 ≤ ν α) ∧
      Tendsto (fun α => Real.log α * ν α) atTop (𝓝 0) ∧
      ∀ᶠ α in atTop, ∀ r ∈ Set.Icc ((1 + 14 * δ) * tu α) ((1 + 14 * δ + δ) * tu α),
        Ex (P α) (X α) (fun _ => 1) (e1 √(Real.log α) j) r ≤ ν α := by
  obtain ⟨α0, hR0⟩ := hR.exists
  have hc := hR0.cst.c_pos
  obtain ⟨η, hη, hηm⟩ := exists_eta hm
  set q := Real.exp (-(B / η)) with hq
  have hqp : 0 < q := Real.exp_pos _
  set κ := q * (c * δ) / 2 with hκ
  have hκp : 0 < κ := by positivity
  set K := (1 + 15 * δ) / (c * (c * δ)) with hK
  have hKp : 0 < K := by positivity
  refine ⟨fun α => Real.exp (-(δ ^ 2 / 2 * Real.log α)) + Real.exp (-(δ * c * α)) +
    K * (Real.log α * Real.exp (-(κ * √(Real.log α)))), ?_, ?_, ?_⟩
  · filter_upwards [ev_tu_lt] with α h
    have := h.2
    positivity
  · have h1 := lim_log (by positivity : 0 < δ ^ 2 / 2) 1
    have h2 : Tendsto (fun α => Real.log α * Real.exp (-(δ * c * α))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (lim_pow (by positivity : 0 < δ * c) 1) ?_ ?_
      · filter_upwards [ev_tu_lt] with α h
        have := h.2
        positivity
      · filter_upwards [ev_tu_lt] with α h
        have hα : 0 < α := by linarith [h.1]
        rw [pow_one]
        exact mul_le_mul_of_nonneg_right ((Real.log_le_sub_one_of_pos hα).trans (by linarith))
          (Real.exp_pos _).le
    have h3 := (lim_sqrt hκp 2).const_mul K
    have h4 := (h1.add h2).add h3
    simp only [mul_zero, add_zero] at h4
    refine h4.congr fun α => ?_
    ring
  have hev1 := (tendsto_sqrt_log.eventually_ge_atTop (2 * δ / q))
  have hev2 : ∀ᶠ α : ℝ in atTop, √(Real.log α) ≤ min (2 * c) (2 * δ) * α := by
    have hmin : 0 < min (2 * c) (2 * δ) := lt_min (by positivity) (by positivity)
    have h1 := (lim_log one_pos 1).eventually (Iic_mem_nhds hmin)
    filter_upwards [h1, ev_tu_lt] with α h2 h3
    have hα : 0 < α := by linarith [h3.1]
    simp only [pow_one, one_mul, Real.exp_neg, Real.exp_log hα] at h2
    rw [← div_eq_mul_inv, div_le_iff₀ hα] at h2
    refine le_trans ?_ h2
    rw [Real.sqrt_le_left (by linarith [h3.2])]
    nlinarith [h3.2]
  have hev3 := Real.tendsto_log_atTop.eventually_ge_atTop (1 / (η * c0 * δ))
  filter_upwards [hR, hμl, hev1, hev2, hev3, ev_tu_lt] with α hRα hμα h1 h2 h3 h4 r hr
  have hα := hRα.hα
  have ht := tu_pos h4.1
  have hαt := mul_tu h4.1
  have hL := h4.2
  set L := Real.log α with hLd
  have hμp : 0 < μ α := lt_of_lt_of_le (by positivity) hμα
  have hsq1 : 1 ≤ √L := by rw [Real.one_le_sqrt]; exact hL
  have hW : ∀ t, Wt (ℱ α) t fun _ : Ω => (1 : ℝ) := fun t => Wt.one t
  have hmix : 1 / (η * μ α) ≤ δ * tu α := by
    have h5 : 1 / (η * μ α) ≤ 1 / (η * (c0 * α)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hμα hη.le)
    refine h5.trans ?_
    rw [div_le_iff₀ (by positivity)] at h3 ⊢
    have h6 : δ * tu α * (η * (c0 * α)) = α * tu α * (η * c0 * δ) := by ring
    rw [h6, hαt]
    exact h3
  set t0 := r - 1 / (η * μ α) with ht0
  have ht0l : (1 + 13 * δ) * tu α ≤ t0 := by
    have h5 := hr.1
    have h6 : (1 + 14 * δ) * tu α = (1 + 13 * δ) * tu α + δ * tu α := by ring
    linarith
  have ht0u : t0 ≤ (1 + 15 * δ) * tu α := by
    have h5 := hr.2
    have h6 : 0 < 1 / (η * μ α) := by positivity
    have h7 : (1 + 14 * δ + δ) * tu α = (1 + 15 * δ) * tu α := by ring
    linarith
  have ht00 : 0 ≤ t0 := le_trans (by positivity) ht0l
  have h5 := hRα.mix hμp hη hm.zero hηm (l := √L) (by positivity)
    (h2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hα.le)) ht00
    (by rw [ht0]; ring : r - t0 = 1 / (η * μ α)) (hW t0)
  refine h5.trans ?_
  have hδt : δ * tu α < t0 := lt_of_lt_of_le (by
    refine mul_lt_mul_of_pos_right ?_ ht
    linarith) ht0l
  have hl1 : √L * q ≤ 2 * δ * α := by
    have hq1 : q ≤ 1 := by
      rw [hq, Real.exp_le_one_iff]
      have := hR0.cst.B_pos
      have : 0 ≤ B / η := by positivity
      linarith
    calc √L * q ≤ √L * 1 := mul_le_mul_of_nonneg_left hq1 (by positivity)
      _ = √L := mul_one _
      _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hα.le)
  have h6 := hRα.grow_s hδ hδ1 (l0 := 2 * δ * α) (l1 := √L * q) (by positivity) hl1 le_rfl
    (by positivity) hδt ?_ (hW (δ * tu α))
  · refine h6.trans (add_le_add ?_ ?_)
    · have h7 := hRα.estab (l := 2 * δ * α) (by positivity) (by nlinarith) le_rfl
        (by positivity : 0 ≤ δ * tu α) (hW 0)
      refine h7.trans_eq ?_
      congr 2
      · rw [← hαt]; ring
      · ring
    · have h7 : t0 - δ * tu α ≤ (1 + 15 * δ) * tu α := by
        have : 0 < δ * tu α := by positivity
        linarith
      have h8 : 0 ≤ t0 - δ * tu α := by linarith
      calc α / c / (c * δ) * Real.exp (-(√L * q * (c * δ) / 2)) * (t0 - δ * tu α)
          ≤ α / c / (c * δ) * Real.exp (-(√L * q * (c * δ) / 2)) * ((1 + 15 * δ) * tu α) :=
            mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = K * (α * tu α * Real.exp (-(κ * √L))) := by
            rw [show √L * q * (c * δ) / 2 = κ * √L by rw [hκ]; ring, hK]
            field_simp
        _ = _ := by rw [hαt]
  · have h7 : Real.log (2 * δ * α / (√L * q)) ≤ L := by
      rw [Real.log_le_iff_le_exp (by positivity), hLd, Real.exp_log hα,
        div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hqp] at h1
      have := mul_le_mul_of_nonneg_right h1 hα.le
      linarith
    refine h7.trans ?_
    have h8 : (1 + 12 * δ) * tu α ≤ t0 - δ * tu α := by
      have h9 : (1 + 13 * δ) * tu α = (1 + 12 * δ) * tu α + δ * tu α := by ring
      linarith
    have h9 : 0 ≤ (1 - 3 * δ) * α := mul_nonneg (by linarith) hα.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h8 h9)
    have h10 : (1 - 3 * δ) * α * ((1 + 12 * δ) * tu α) = (1 - 3 * δ) * (1 + 12 * δ) * L := by
      rw [← hαt]; ring
    rw [h10]
    exact le_mul_of_one_le_left (by linarith) (delta_ineq hδ hδ1)

/-- **Fixation for migration of order `α`.** -/
private theorem upper_one (hm : IsMigrationModel b ρ)
    (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α)) {c0 : ℝ}
    (hc0 : 0 < c0) (hμl : ∀ᶠ α in atTop, c0 * α ≤ μ α) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (ind {1}ᶜ) ((2 + ε) * tu α)) atTop (𝓝 0) := by
  set δ := min (1 / 4) (ε / 17) with hδd
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδε : 17 * δ ≤ ε := by
    have : δ ≤ ε / 17 := min_le_right _ _
    linarith
  have h1 : ∀ j : Fin d, ∃ ν : ℝ → ℝ, (∀ᶠ α in atTop, 0 ≤ ν α) ∧
      Tendsto (fun α => Real.log α * ν α) atTop (𝓝 0) ∧
      ∀ᶠ α in atTop, ∀ r ∈ Set.Icc ((1 + 14 * δ) * tu α) ((1 + 14 * δ + δ) * tu α),
        Ex (P α) (X α) (fun _ => 1) (e1 √(Real.log α) j) r ≤ ν α := fun j => by
    obtain ⟨m, hmj⟩ := exists_lv (a := b) (ι := j) fun k => hm.irreducible j k
    exact mixed hR hc0 hμl hδ hδ1 hmj
  choose ν hν0 hν1 hν2 using h1
  refine fix_of_small hR hδ hδ1 (a := 1 + 14 * δ) (by positivity) (by linarith)
    (Eventually.of_forall fun α => Wt.one _) (ν := fun α => ∑ j, ν j α) ?_ ?_ ?_
  · filter_upwards [eventually_all.2 hν0] with α h
    exact Finset.sum_nonneg fun j _ => h j
  · have h2 := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => hν1 j
    simp only [Finset.sum_const_zero] at h2
    refine h2.congr fun α => ?_
    rw [Finset.mul_sum]
  · filter_upwards [eventually_all.2 hν0, eventually_all.2 hν2] with α h h' i r hr
    exact (h' i r hr).trans (Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i))

end Fast

section Slow

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → Fin d → ℝ}

/-- Exponential state functional `exp (-2 α ρ_j x_j)` approximating non-establishment of `j`. -/
private noncomputable def qq (α : ℝ) (ρ : Fin d → ℝ) (j : Fin d) : (Fin d → ℝ) → ℝ :=
  e1 (2 * α * ρ j) j

private theorem qq_pos (α : ℝ) (ρ : Fin d → ℝ) (j : Fin d) (x : Fin d → ℝ) : 0 < qq α ρ j x :=
  e1_pos _ _ _

private theorem continuous_qq (α : ℝ) (ρ : Fin d → ℝ) (j : Fin d) : Continuous (qq α ρ j) :=
  continuous_e1 _ _

private theorem Cst.qq_le_one (hc : Cst b ρ c B) (hα : 0 < α) (j : Fin d) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) : qq α ρ j x ≤ 1 :=
  e1_le_one (by have := hc.rho_pos j; positivity) j hx

private theorem smooth_e1 (l : ℝ) (j : Fin d) : ContDiff ℝ 2 (e1 l j) := by
  rw [e1_eq]; exact smooth_lexp _ _

/-- The excess `coth - 1` is only felt while the total frequency is of order `1 / α`. -/
private theorem mul_cth_sub_le {u : ℝ} (hu : 0 < u) : u * (cth u - 1) ≤ Real.exp (-u) := by
  have h1 := expm_pos hu
  have h2 : cth u - 1 = 2 / (Real.exp (2 * u) - 1) := by
    unfold cth
    field_simp
    ring
  rw [h2, ← mul_div_assoc, div_le_iff₀ h1]
  have h3 : Real.exp (-u) * (Real.exp (2 * u) - 1) = Real.exp u - Real.exp (-u) := by
    rw [mul_sub, ← Real.exp_add, mul_one]
    congr 2
    ring
  rw [h3]
  have h4 := Real.self_le_sinh_iff.2 hu.le
  rw [Real.sinh_eq] at h4
  linarith

private theorem Cst.excess (hc : Cst b ρ c B) (hα : 0 < α) (j : Fin d) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (h0 : x ≠ 0) :
    0 ≤ (α * cth (α * weightedFreq ρ x) - α) * (x j * (1 - x j)) ∧
      (α * cth (α * weightedFreq ρ x) - α) * (x j * (1 - x j)) ≤ es ρ 0 α x / c := by
  have hs := hc.freq_pos hx h0
  have h1 := one_le_cth (mul_pos hα hs)
  have h2 := mul_cth_sub_le (mul_pos hα hs)
  have hx0 : 0 ≤ x j := hx.1 j
  have hx1 : x j ≤ 1 := hx.2 j
  have h3 : 0 ≤ α * cth (α * weightedFreq ρ x) - α := by nlinarith
  refine ⟨mul_nonneg h3 (mul_nonneg hx0 (by linarith)), ?_⟩
  rw [le_div_iff₀ hc.c_pos]
  have h4 := hc.mul_le_freq hx j
  have h5 : x j * (1 - x j) * c ≤ weightedFreq ρ x := by nlinarith [hc.c_pos]
  calc (α * cth (α * weightedFreq ρ x) - α) * (x j * (1 - x j)) * c
      = (α * cth (α * weightedFreq ρ x) - α) * (x j * (1 - x j) * c) := by ring
    _ ≤ (α * cth (α * weightedFreq ρ x) - α) * weightedFreq ρ x :=
        mul_le_mul_of_nonneg_left h5 h3
    _ = α * weightedFreq ρ x * (cth (α * weightedFreq ρ x) - 1) := by ring
    _ ≤ Real.exp (-(α * weightedFreq ρ x)) := h2
    _ = es ρ 0 α x := by unfold es; rw [zero_add]

/-- The generator on `e^{-2 α ρ_j x_j}`. -/
private theorem Cst.gen_qq (hc : Cst b ρ c B) (j : Fin d) (x : Fin d → ℝ) :
    gen α μ b ρ (qq α ρ j) x = -(qq α ρ j x * (2 * α * ρ j) *
      ((α * cth (α * weightedFreq ρ x) - α) * (x j * (1 - x j)) + μ * mg b x j)) := by
  unfold qq
  rw [gen_e1, conditionedDrift_eq]
  have := (hc.rho_pos j).ne'
  field_simp
  ring

private theorem Cst.lq_le (hc : Cst b ρ c B) (hα : 0 < α) (j : Fin d) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    0 ≤ qq α ρ j x * (2 * α * ρ j) * x j ∧ qq α ρ j x * (2 * α * ρ j) * x j ≤ 1 := by
  have h0 : 0 ≤ x j := hx.1 j
  have h1 := hc.rho_pos j
  have h2 := mul_exp_neg_le_one (y := 2 * α * ρ j * x j) (by positivity)
  refine ⟨by have := qq_pos α ρ j x; positivity, ?_⟩
  unfold qq e1
  linarith

/-- Establishment is lost at rate at most `μ B`. -/
private theorem Cst.gen_qq_le (hc : Cst b ρ c B) (hα : 0 < α) (hμ : 0 ≤ μ) (j : Fin d)
    {x : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (h0 : x ≠ 0) :
    gen α μ b ρ (qq α ρ j) x ≤ μ * B := by
  rw [hc.gen_qq]
  have h1 := (hc.excess hα j hx h0).1
  have h2 := hc.mg_ge hx j
  have h3 := hc.lq_le hα j hx
  have h4 : 0 ≤ qq α ρ j x * (2 * α * ρ j) := by
    have := qq_pos α ρ j x
    have := hc.rho_pos j
    positivity
  have h5 : -(μ * (B * x j)) ≤ (α * cth (α * weightedFreq ρ x) - α) * (x j * (1 - x j)) +
      μ * mg b x j := by
    have := mul_le_mul_of_nonneg_left h2 hμ
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 h4
  have h7 : qq α ρ j x * (2 * α * ρ j) * (μ * (B * x j)) =
      μ * B * (qq α ρ j x * (2 * α * ρ j) * x j) := by ring
  have h8 := mul_le_mul_of_nonneg_left h3.2 (mul_nonneg hμ hc.B_pos.le)
  linarith

/-- **Persistence of establishment.** -/
private theorem Run.qq_persist (hR : Run c B α μ b ρ ℱ P X) (j : Fin d) {t0 t1 : ℝ}
    (ht0 : 0 ≤ t0) (ht : t0 ≤ t1) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z) :
    Ex P X Z (qq α ρ j) t1 ≤ Ex P X Z (qq α ρ j) t0 + μ * B * (t1 - t0) := by
  refine hR.evc (TF.const (smooth_e1 _ j)) ht0 ht hZ
    (mul_nonneg hR.hμ hR.cst.B_pos.le) fun r _ x hx h0 => ?_
  rw [zero_add]
  exact hR.cst.gen_qq_le hR.hα hR.hμ j hx h0

private theorem dich_real {α c Y l z : ℝ} (hα : 0 < α) (hcp : 0 < c) (hlc : 2 * α * c ≤ l)
    (hYα : Y ≤ α * c) (hx0 : 0 ≤ z) (hx1 : z ≤ 1) :
    -(2 * α * (l * z) * (1 - z) * (Real.exp (-(l * z)) * Real.exp (-(l * z)))) ≤
      -(α * Real.exp (-Y)) * (Real.exp (-(l * z)) * (1 - Real.exp (-(l * z)))) +
        α * Real.exp (-Y) * Real.exp (-Y) := by
  have hlp : 0 < l := lt_of_lt_of_le (by positivity) hlc
  set q := Real.exp (-(l * z)) with hq
  have hqp : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hlp.le hx0; linarith)
  have hEp := Real.exp_pos (-Y)
  have hq1' : 0 ≤ 1 - q := by linarith
  have hlx : 0 ≤ l * z := by positivity
  have hx2 : 0 ≤ 1 - z := by linarith
  rcases le_or_gt (l * z) Y with hy | hy
  · -- moderately small frequency
    have h8 : Real.exp (-Y) ≤ q := Real.exp_le_exp.2 (by linarith)
    have h9 : 1 - q ≤ l * z := by
      have := Real.add_one_le_exp (-(l * z))
      have : q = Real.exp (-(l * z)) := rfl
      linarith
    have h10 : z ≤ 1 / 2 := by
      have h11 : 2 * α * c * z ≤ l * z := mul_le_mul_of_nonneg_right hlc hx0
      have h12 : 2 * (α * c) * z ≤ α * c := by linarith
      have h13 : 0 < α * c := by positivity
      nlinarith
    have h14 : Real.exp (-Y) * (1 - q) ≤ 2 * (l * z) * (1 - z) * q := by
      calc Real.exp (-Y) * (1 - q) ≤ q * (l * z) :=
            mul_le_mul h8 h9 hq1' hqp.le
        _ ≤ q * (l * z) * (2 * (1 - z)) :=
            le_mul_of_one_le_right (by positivity) (by linarith)
        _ = _ := by ring
    have h15 := mul_le_mul_of_nonneg_left h14 (mul_nonneg hα.le hqp.le)
    have h16 : 0 ≤ α * Real.exp (-Y) * Real.exp (-Y) := by positivity
    have h17 : α * q * (Real.exp (-Y) * (1 - q)) = α * Real.exp (-Y) * (q * (1 - q)) := by
      ring
    have h18 : α * q * (2 * (l * z) * (1 - z) * q) =
      2 * α * (l * z) * (1 - z) * (q * q) := by ring
    linarith
  · have h8 : q ≤ Real.exp (-Y) := Real.exp_le_exp.2 (by linarith)
    have h9 : q * (1 - q) ≤ Real.exp (-Y) := by nlinarith
    have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ α * Real.exp (-Y))
    have h11 : 0 ≤ 2 * α * (l * z) * (1 - z) * (q * q) := by positivity
    linarith

/-- **Dichotomy**: colonies are established or empty after a short time. -/
private theorem Run.dich (hR : Run c B α μ b ρ ℱ P X) (j : Fin d) {Y e t0 t1 : ℝ} (_hY : 0 ≤ Y)
    (hYα : Y ≤ α * c) (ht0 : 0 ≤ t0) (ht : t0 ≤ t1) (he : 0 ≤ e)
    (hs : ∀ r ∈ Set.Ioo t0 t1, Ex P X (fun _ => 1) (es ρ 0 α) r ≤ e) :
    Ex P X (fun _ => 1) (fun x => qq α ρ j x * (1 - qq α ρ j x)) t1 ≤
      Real.exp (-(α * Real.exp (-Y) * (t1 - t0))) + Real.exp (-Y) +
        Real.exp Y * (2 / c * e + 2 * (μ * B)) := by
  have hc := hR.cst
  have hα := hR.hα
  have hμ := hR.hμ
  have hcp := hc.c_pos
  have hBp := hc.B_pos
  have hρ := hc.rho_pos j
  have hW : Wt ℱ t0 fun _ : Ω => (1 : ℝ) := Wt.one t0
  set l := 2 * α * ρ j with hl
  have hlp : 0 < l := by positivity
  have hff : (fun x : Fin d → ℝ => qq α ρ j x * (1 - qq α ρ j x)) =
      fun x => e1 l j x + -(e1 (2 * l) j x) := by
    funext x
    unfold qq e1
    have : Real.exp (-(2 * l * x j)) = Real.exp (-(l * x j)) * Real.exp (-(l * x j)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have hsm2 : ContDiff ℝ 2 fun x : Fin d → ℝ => -(e1 (2 * l) j x) := (smooth_e1 _ j).neg
  have hgen : ∀ x, gen α μ b ρ (fun x => e1 l j x + -(e1 (2 * l) j x)) x =
      gen α μ b ρ (e1 l j) x - gen α μ b ρ (e1 (2 * l) j) x := by
    intro x
    have h1 := gen_sum (α := α) (μ := μ) (b := b) (ρ := ρ) (Finset.univ : Finset (Fin 2))
      (f := fun m => if m = 0 then e1 l j else fun x => -(e1 (2 * l) j x)) (fun m => by
        by_cases hm : m = 0
        · simp only [hm, ite_true]; exact smooth_e1 _ j
        · simp only [hm, ite_false]; exact hsm2) x
    simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false] at h1
    rw [h1, gen_neg]
    ring
  have hpt : ∀ r ∈ Set.Ico t0 t1, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, x ≠ 0 →
      (0 : ℝ) + gen α μ b ρ (fun x => qq α ρ j x * (1 - qq α ρ j x)) x ≤
        -(α * Real.exp (-Y)) * (qq α ρ j x * (1 - qq α ρ j x)) +
          (2 * α / c * es ρ 0 α x +
            (α * Real.exp (-Y) * Real.exp (-Y) + 2 * α * (μ * B))) := by
    intro r _ x hx h0
    rw [zero_add, hff, hgen, gen_e1, gen_e1, conditionedDrift_eq]
    set q := e1 l j x with hq
    have hqq : qq α ρ j x = q := rfl
    have hq2 : e1 (2 * l) j x = q * q := by
      rw [hq]; unfold e1; rw [← Real.exp_add]; congr 1; ring
    rw [hq2, hqq]
    have hqp : 0 < q := e1_pos _ _ _
    have hq1 : q ≤ 1 := e1_le_one hlp.le j hx
    have hx0 : 0 ≤ x j := hx.1 j
    have hx1 : x j ≤ 1 := hx.2 j
    obtain ⟨hex0, hex⟩ := hc.excess hα j hx h0
    set A := (α * cth (α * weightedFreq ρ x) - α) * (x j * (1 - x j)) with hA
    have hdr : α * cth (α * weightedFreq ρ x) * (x j * (1 - x j)) =
        A + α * (x j * (1 - x j)) := by rw [hA]; ring
    rw [hdr]
    set M := μ * mg b x j with hM
    have hM1 : |M| ≤ μ * B := by
      rw [hM, abs_mul, abs_of_nonneg hμ]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, hc.mg_le hx j⟩) hμ
      have h2 := hc.mg_ge hx j
      nlinarith
    have hid : q * (-(l * (A + α * (x j * (1 - x j)) + M)) +
        l ^ 2 * (x j * (1 - x j)) / (2 * ρ j)) - q * q * (-(2 * l * (A + α * (x j * (1 - x j)) +
          M)) + (2 * l) ^ 2 * (x j * (1 - x j)) / (2 * ρ j)) =
        -(2 * α * (l * x j) * (1 - x j) * (q * q)) + l * (A * (q * (2 * q - 1))) +
          l * (M * (q * (2 * q - 1))) := by
      rw [hl]
      field_simp
      ring
    rw [hid]
    have hl2 : l ≤ 2 * α := by
      rw [hl]; nlinarith [hc.rho_le_one j]
    have hq3 : |q * (2 * q - 1)| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have hq4 : q * (2 * q - 1) ≤ 1 := (abs_le.1 hq3).2
    have hes : 0 ≤ es ρ 0 α x := (Real.exp_pos _).le
    have h1 : l * (A * (q * (2 * q - 1))) ≤ 2 * α / c * es ρ 0 α x := by
      have h2 : A * (q * (2 * q - 1)) ≤ es ρ 0 α x / c :=
        (mul_le_of_le_one_right hex0 hq4).trans hex
      have h3 : 0 ≤ es ρ 0 α x / c := by positivity
      calc l * (A * (q * (2 * q - 1))) ≤ l * (es ρ 0 α x / c) :=
            mul_le_mul_of_nonneg_left h2 hlp.le
        _ ≤ 2 * α * (es ρ 0 α x / c) := mul_le_mul_of_nonneg_right hl2 h3
        _ = _ := by ring
    have h4 : l * (M * (q * (2 * q - 1))) ≤ 2 * α * (μ * B) := by
      have h5 : M * (q * (2 * q - 1)) ≤ μ * B := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) hq3).trans hM1
      have h6 : 0 ≤ μ * B := by positivity
      exact (mul_le_mul_of_nonneg_left h5 hlp.le).trans (mul_le_mul_of_nonneg_right hl2 h6)
    have h7 : -(2 * α * (l * x j) * (1 - x j) * (q * q)) ≤
        -(α * Real.exp (-Y)) * (q * (1 - q)) + α * Real.exp (-Y) * Real.exp (-Y) :=
      dich_real hα hcp (by rw [hl]; exact mul_le_mul_of_nonneg_left (hc.c_le j) (by positivity))
        hYα hx0 hx1
    linarith
  have hk : 0 < α * Real.exp (-Y) := by positivity
  have hsmf : ContDiff ℝ 2 fun x : Fin d → ℝ => qq α ρ j x * (1 - qq α ρ j x) := by
    rw [hff]; exact (smooth_e1 _ j).add hsm2
  have hcs : Continuous fun x : Fin d → ℝ => 2 * α / c * es ρ 0 α x +
      (α * Real.exp (-Y) * Real.exp (-Y) + 2 * α * (μ * B)) :=
    (continuous_const.mul (continuous_es ρ 0 α)).add continuous_const
  have h1 := hR.evk (TF.const hsmf) ht0 ht hW hk
    (e := 2 * α / c * e + (α * Real.exp (-Y) * Real.exp (-Y) + 2 * α * (μ * B)))
    (by positivity) hcs hpt (fun r hr => ?_)
  · refine h1.trans ?_
    have h2 : Ex P X (fun _ => 1) (fun x => qq α ρ j x * (1 - qq α ρ j x)) t0 ≤ 1 := by
      refine hR.ex_le_const' hW hsmf.continuous zero_le_one (fun x hx => ?_) t0
      have h3 := qq_pos α ρ j x
      have h4 := hc.qq_le_one hα j hx
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(α * Real.exp (-Y) * (t1 - t0)))).le
    rw [mul_one] at h3
    have h4 : (2 * α / c * e + (α * Real.exp (-Y) * Real.exp (-Y) + 2 * α * (μ * B))) /
        (α * Real.exp (-Y)) = Real.exp (-Y) + Real.exp Y * (2 / c * e + 2 * (μ * B)) := by
      have h5 : Real.exp Y = 1 / Real.exp (-Y) := by rw [Real.exp_neg, one_div, inv_inv]
      rw [h5]
      field_simp
      ring
    rw [h4]
    linarith
  · have hce : Continuous fun x : Fin d → ℝ => 2 * α / c * es ρ 0 α x :=
      continuous_const.mul (continuous_es ρ 0 α)
    rw [hR.ex_add hW hce continuous_const, ex_const_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (hs r hr) (by positivity)) ?_
    exact hR.ex_le_const' hW continuous_const (by positivity) (fun x _ => le_rfl) r

/-- **Saturation of one colony.** -/
private theorem Run.x_decay (hR : Run c B α μ b ρ ℱ P X) {ξ p : ℝ} (hξ : 0 < ξ) (hp : 0 ≤ p)
    (j : Fin d) {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (ht : t0 ≤ t1) {Z : Ω → ℝ} (hZ : Wt ℱ t0 Z)
    (hk : ∀ r ∈ Set.Ioo t0 t1, Ex P X Z (e1 (1 / ξ) j) r ≤ p) :
    Ex P X Z (fun x => 1 - x j) t1 ≤ Real.exp (-(α * ξ * (t1 - t0))) + p + μ * B / (α * ξ) := by
  have hc := hR.cst
  have hα := hR.hα
  have hμ := hR.hμ
  have hBp := hc.B_pos
  have hfe : (fun x : Fin d → ℝ => 1 - x j) = aff 1 fun i => if i = j then -1 else 0 := by
    funext x
    simp [aff, sub_eq_add_neg]
  have hsm : ContDiff ℝ 2 fun x : Fin d → ℝ => 1 - x j := by rw [hfe]; exact smooth_aff _ _
  have hcg : Continuous fun x : Fin d → ℝ => α * ξ * e1 (1 / ξ) j x + μ * B :=
    (continuous_const.mul (continuous_e1 _ j)).add continuous_const
  have h1 := hR.evk (TF.const hsm) ht0 ht hZ (by positivity : 0 < α * ξ)
    (e := α * ξ * p + μ * B) (by positivity) hcg (fun r _ x hx h0 => ?_) (fun r hr => ?_)
  · refine h1.trans ?_
    have h2 : Ex P X Z (fun x => 1 - x j) t0 ≤ 1 :=
      hR.ex_le_const' hZ hsm.continuous zero_le_one (fun x hx => by
        have : 0 ≤ x j := hx.1 j
        linarith) t0
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(α * ξ * (t1 - t0)))).le
    have h4 : (α * ξ * p + μ * B) / (α * ξ) = p + μ * B / (α * ξ) := by field_simp
    rw [h4]
    linarith
  · have h2 := hc.drift_ge (μ := μ) hα hx h0 j
    have h3 := mul_le_mul_of_nonneg_left (hc.mg_ge hx j) hμ
    have hx0 : 0 ≤ x j := hx.1 j
    have hx1 : x j ≤ 1 := hx.2 j
    have h4 : ξ * (1 - e1 (1 / ξ) j x) ≤ x j := by
      have h5 := Real.add_one_le_exp (-(1 / ξ * x j))
      have h6 : e1 (1 / ξ) j x = Real.exp (-(1 / ξ * x j)) := rfl
      rw [h6]
      have h7 : ξ * (1 / ξ * x j) = x j := by field_simp
      nlinarith
    have h8 : gen α μ b ρ (fun x : Fin d → ℝ => 1 - x j) x = -conditionedDrift α μ b ρ x j := by
      rw [hfe, gen_aff]
      simp
    rw [zero_add, h8]
    have h9 : 0 < e1 (1 / ξ) j x := e1_pos _ _ _
    have h10 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hα.le (by linarith : 0 ≤ 1 - x j))
    have h11 : μ * (B * x j) ≤ μ * B := by
      have : B * x j ≤ B := by nlinarith
      exact mul_le_mul_of_nonneg_left this hμ
    have h12 : 0 ≤ α * ξ * e1 (1 / ξ) j x * x j := by positivity
    nlinarith
  · have hce : Continuous fun x : Fin d → ℝ => α * ξ * e1 (1 / ξ) j x :=
      continuous_const.mul (continuous_e1 _ j)
    rw [hR.ex_add hZ hce continuous_const, ex_const_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (hk r hr) (by positivity)) ?_
    exact hR.ex_le_const' hZ continuous_const (by positivity) (fun x _ => le_rfl) r

end Slow

section Limits

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B : ℝ} {μ : ℝ → ℝ} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
  {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ} {ι : Fin d}

private theorem lim_param {f : ℝ → ℝ} (h0 : ∀ᶠ α in atTop, 0 ≤ f α)
    (h : ∀ ε > 0, ∃ g : ℝ → ℝ, ∃ l < ε, Tendsto g atTop (𝓝 l) ∧ ∀ᶠ α in atTop, f α ≤ g α) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun e he => ?_, fun e he => ?_⟩
  · filter_upwards [h0] with α h1 using he.trans_le h1
  · obtain ⟨g, l, hl, hg, hle⟩ := h e he
    filter_upwards [hle, hg.eventually_lt_const hl] with α h1 h2 using h1.trans_lt h2

private theorem lim_zero {f g : ℝ → ℝ} (h0 : ∀ᶠ α in atTop, 0 ≤ f α)
    (hg : Tendsto g atTop (𝓝 0)) (h : ∀ᶠ α in atTop, f α ≤ g α) : Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg h0 h

private theorem lim_mu (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) : Tendsto μ atTop (𝓝 0) := by
  refine Tendsto.congr' (hμ.mono fun α h => h.symm) ?_
  exact Real.tendsto_log_atTop.inv_tendsto_atTop.congr fun α => by simp

private theorem lim_tu : Tendsto tu atTop (𝓝 0) := by
  have := lim_pow one_pos 1
  have h2 := this.comp Real.tendsto_log_atTop
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  simp only [Function.comp, one_mul, pow_one, tu]
  rw [Real.exp_neg, Real.exp_log hα, div_eq_mul_inv]

private theorem lim_mut (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) (C a : ℝ) :
    Tendsto (fun α => μ α * C * (a * tu α)) atTop (𝓝 0) := by
  have := ((lim_mu hμ).mul_const C).mul (lim_tu.const_mul a)
  simpa using this

private theorem mu_small (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) (B : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ α in atTop, μ α * B ≤ δ * α := by
  have h1 : Tendsto (fun α => μ α * B) atTop (𝓝 0) := by simpa using (lim_mu hμ).mul_const B
  filter_upwards [h1.eventually_lt_const one_pos, eventually_ge_atTop (1 / δ)] with α h2 h3
  have : 1 ≤ δ * α := by rwa [div_le_iff₀' hδ] at h3
  linarith

/-- Exponential state functional `1 - qq α ρ j x` approximating establishment of colony `j`. -/
private noncomputable def nn (α : ℝ) (ρ : Fin d → ℝ) (j : Fin d) (x : Fin d → ℝ) : ℝ :=
  1 - qq α ρ j x

private theorem continuous_nn (α : ℝ) (ρ : Fin d → ℝ) (j : Fin d) : Continuous (nn α ρ j) :=
  continuous_const.sub (continuous_qq _ _ _)

private theorem Cst.nn_bd (hc : Cst b ρ c B) {α : ℝ} (hα : 0 < α) (j : Fin d) :
    ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ nn α ρ j x ∧ nn α ρ j x ≤ 1 := fun x hx => by
  have h1 := qq_pos α ρ j x
  have h2 := hc.qq_le_one hα j hx
  unfold nn
  constructor <;> linarith

private theorem Cst.qq_bd (hc : Cst b ρ c B) {α : ℝ} (hα : 0 < α) (j : Fin d) :
    ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ qq α ρ j x ∧ qq α ρ j x ≤ 1 := fun _ hx =>
  ⟨(qq_pos α ρ j _).le, hc.qq_le_one hα j hx⟩

/-- Weight by a function of the state at time `t`. -/
private noncomputable def wg (X : ℝ≥0 → Ω → Fin d → ℝ) (t : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : Ω) : ℝ :=
  1 * f (X t.toNNReal ω)

private theorem Run.wg {α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : ℝ≥0 → Ω → Fin d → ℝ} (hR : Run c B α μ b ρ ℱ P X) (t : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : Measurable f) (h01 : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ f x ∧ f x ≤ 1) :
    Wt ℱ t (wg X t f) := hR.wt (Wt.one t) hf h01

private theorem ex_wg (P : Measure Ω) (X : ℝ≥0 → Ω → Fin d → ℝ) (t : ℝ)
    (f g : (Fin d → ℝ) → ℝ) : Ex P X (wg X t f) g t =
      Ex P X (fun _ => 1) (fun x => f x * g x) t := by
  unfold Ex wg
  simp only [one_mul]

private theorem lim_dich (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) (j : Fin d) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (fun x => qq α ρ j x * (1 - qq α ρ j x))
      (a * tu α)) atTop (𝓝 0) := by
  refine lim_param ?_ fun ε hε => ?_
  · filter_upwards [hR] with α h
    refine h.ex_nonneg (Wt.one 0) (fun x hx => ?_) _
    have := h.cst.qq_bd h.hα j x hx
    exact mul_nonneg this.1 (by linarith)
  obtain ⟨Y, hY0, hY⟩ : ∃ Y : ℝ, 0 ≤ Y ∧ Real.exp (-Y) < ε := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hε
    obtain ⟨Y, h1, h2⟩ := (this.and (eventually_ge_atTop 0)).exists
    exact ⟨Y, h2, h1⟩
  obtain ⟨α0, h0⟩ := hR.exists
  have hcp := h0.cst.c_pos
  set e : ℝ → ℝ := fun α => Real.exp (-(a / 8 * Real.log α)) + Real.exp (-(c / 2 * α)) with he
  refine ⟨fun α => Real.exp (-(Real.exp (-Y) * (a / 2) * Real.log α)) + Real.exp (-Y) +
    Real.exp Y * (2 / c * e α + 2 * (μ α * B)), 0 + Real.exp (-Y) +
      Real.exp Y * (2 / c * (0 + 0) + 2 * (0 * B)), by simpa using hY, ?_, ?_⟩
  · have h1 : ∀ κ : ℝ, 0 < κ → Tendsto (fun α : ℝ => Real.exp (-(κ * Real.log α))) atTop (𝓝 0) :=
      fun κ hκ => by simpa using lim_log hκ 0
    have h2 : Tendsto (fun α : ℝ => Real.exp (-(c / 2 * α))) atTop (𝓝 0) := by
      simpa using lim_pow (by positivity : 0 < c / 2) 0
    exact ((h1 _ (by positivity)).add_const _).add
      ((((h1 _ (by positivity)).add h2).const_mul _).add
        (((lim_mu hμ).mul_const B).const_mul 2) |>.const_mul _)
  · filter_upwards [hR, ev_tu_lt, eventually_ge_atTop (Y / c)] with α h h1 h2
    have hu := tu_pos h1.1
    have hmt := mul_tu h1.1
    have hYα : Y ≤ α * c := by rwa [div_le_iff₀ hcp] at h2
    have h3 := h.dich j (e := e α) (t0 := a / 2 * tu α) (t1 := a * tu α) hY0 hYα (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hu.le) (by rw [he]; positivity) fun r hr => ?_
    · refine h3.trans (le_of_eq ?_)
      congr 4
      rw [← hmt]
      ring
    · have hr0 : 0 ≤ r := le_trans (by positivity) hr.1.le
      have h4 := h.estab (l := α) h.hα le_rfl le_rfl hr0 (Wt.one 0)
      refine h4.trans (add_le_add (Real.exp_le_exp.2 ?_) (le_of_eq (by congr 1; ring)))
      have h5 := mul_le_mul_of_nonneg_left hr.1.le (by linarith [h.hα] : 0 ≤ α / 4)
      rw [← hmt]
      nlinarith

/-- An established colony is populated by far more than `1 / α`. -/
private theorem lim_ne (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) (j : Fin d) {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    Tendsto (fun α => Ex (P α) (X α) (wg (X α) (a * tu α) (nn α ρ j)) (e1 (κ * α) j)
      (a * tu α)) atTop (𝓝 0) := by
  refine lim_param ?_ fun ε hε => ?_
  · filter_upwards [hR] with α h
    exact h.ex_nonneg (h.wg _ (continuous_nn _ _ _).measurable (h.cst.nn_bd h.hα j))
      (fun x _ => (e1_pos _ _ _).le) _
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Real.exp (-(κ * Y)) < ε := by
    have h1 : Tendsto (fun Y : ℝ => Real.exp (-(κ * Y))) atTop (𝓝 0) := by
      simpa using lim_pow hκ 0
    exact (h1.eventually_lt_const hε).exists
  refine ⟨fun α => Real.exp (2 * |Y|) * Ex (P α) (X α) (fun _ => 1)
    (fun x => qq α ρ j x * (1 - qq α ρ j x)) (a * tu α) + Real.exp (-(κ * Y)),
    Real.exp (2 * |Y|) * 0 + Real.exp (-(κ * Y)), by simpa using hY,
    ((lim_dich hR hμ j ha).const_mul _).add_const _, ?_⟩
  filter_upwards [hR] with α h
  have hc := h.cst
  have hq := continuous_qq α ρ j
  rw [ex_wg]
  have h1 : Continuous fun x : Fin d → ℝ => Real.exp (2 * |Y|) * (qq α ρ j x * (1 - qq α ρ j x)) :=
    continuous_const.mul (hq.mul (continuous_const.sub hq))
  refine (h.ex_mono (g := fun x => Real.exp (2 * |Y|) * (qq α ρ j x * (1 - qq α ρ j x)) +
    Real.exp (-(κ * Y))) (Wt.one 0) ((continuous_nn _ _ _).mul (continuous_e1 _ _))
    (h1.add continuous_const) (fun x hx => ?_) _).trans ?_
  · have h2 := hc.nn_bd h.hα j x hx
    have h3 := qq_pos α ρ j x
    have hx0 : 0 ≤ x j := hx.1 j
    have h4 : 0 ≤ κ * α * x j := by have := h.hα; positivity
    have h5 : e1 (κ * α) j x ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h6 : 0 < e1 (κ * α) j x := e1_pos _ _ _
    change nn α ρ j x * e1 (κ * α) j x ≤ Real.exp (2 * |Y|) * (qq α ρ j x * nn α ρ j x) +
      Real.exp (-(κ * Y))
    rcases le_or_gt (α * x j) Y with hy | hy
    · have h8 : 1 ≤ Real.exp (2 * |Y|) * qq α ρ j x := by
        unfold qq e1
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have h9 := hc.rho_le_one j
        have h10 := hc.rho_pos j
        have h11 := le_abs_self Y
        have h12 : 0 ≤ α * x j := by have := h.hα; positivity
        nlinarith
      have h9 : nn α ρ j x * e1 (κ * α) j x ≤ nn α ρ j x := mul_le_of_le_one_right h2.1 h5
      have h10 := mul_le_mul_of_nonneg_right h8 h2.1
      have := Real.exp_pos (-(κ * Y))
      nlinarith
    · have h8 : e1 (κ * α) j x ≤ Real.exp (-(κ * Y)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left hy.le hκ.le
        linarith
      have h9 : nn α ρ j x * e1 (κ * α) j x ≤ e1 (κ * α) j x := mul_le_of_le_one_left h6.le h2.2
      have : 0 ≤ Real.exp (2 * |Y|) * (qq α ρ j x * nn α ρ j x) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg h3.le h2.1)
      linarith
  · rw [h.ex_add (Wt.one 0) h1 continuous_const, ex_const_mul]
    exact add_le_add le_rfl (h.ex_le_const' (Wt.one 0) continuous_const (Real.exp_pos _).le
      (fun _ _ => le_rfl) _)

/-- Persistence in the limit. -/
private theorem lim_persist (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) (j : Fin d) {a a' : ℝ} (ha : 0 ≤ a)
    (haa : a ≤ a') {Z : ℝ → Ω → ℝ} (hZ : ∀ᶠ α in atTop, Wt (ℱ α) (a * tu α) (Z α))
    (h : Tendsto (fun α => Ex (P α) (X α) (Z α) (qq α ρ j) (a * tu α)) atTop (𝓝 0)) :
    Tendsto (fun α => Ex (P α) (X α) (Z α) (qq α ρ j) (a' * tu α)) atTop (𝓝 0) := by
  refine lim_zero ?_ (by simpa using h.add (lim_mut hμ B (a' - a))) ?_
  · filter_upwards [hR, hZ] with α h1 h2
    exact h1.ex_nonneg h2 (fun x _ => (qq_pos _ _ _ _).le) _
  · filter_upwards [hR, hZ, ev_tu_lt] with α h1 h2 h3
    have hu := (tu_pos h3.1).le
    refine (h1.qq_persist j (mul_nonneg ha hu) (mul_le_mul_of_nonneg_right haa hu) h2).trans
      (le_of_eq ?_)
    ring

private theorem lim_nq (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) (j : Fin d) {a a' : ℝ} (ha : 0 < a)
    (haa : a ≤ a') : Tendsto (fun α => Ex (P α) (X α) (wg (X α) (a * tu α) (nn α ρ j)) (qq α ρ j)
      (a' * tu α)) atTop (𝓝 0) := by
  refine lim_persist hR hμ j ha.le haa ?_ ?_
  · filter_upwards [hR] with α h
    exact h.wg _ (continuous_nn _ _ _).measurable (h.cst.nn_bd h.hα j)
  · refine (lim_dich hR hμ j ha).congr fun α => ?_
    rw [ex_wg]
    unfold nn
    simp only [mul_comm]

private theorem lim_nx (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) (j : Fin d) {a a' : ℝ} (ha : 0 < a)
    (haa : a + 1 < a') : Tendsto (fun α => Ex (P α) (X α) (wg (X α) (a * tu α) (nn α ρ j))
      (fun x => 1 - x j) (a' * tu α)) atTop (𝓝 0) := by
  obtain ⟨α0, h0⟩ := hR.exists
  have hcp := h0.cst.c_pos
  obtain ⟨δ, hδ, hδ1, hδa⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ a + 1 + 13 * δ ≤ a' := by
    refine ⟨min (1 / 4) ((a' - a - 1) / 13), lt_min (by norm_num) (by linarith),
      min_le_left _ _, ?_⟩
    have := min_le_right (1 / 4) ((a' - a - 1) / 13)
    linarith
  have hZ : ∀ᶠ α in atTop, Wt (ℱ α) (a * tu α) (wg (X α) (a * tu α) (nn α ρ j)) := by
    filter_upwards [hR] with α h
    exact h.wg _ (continuous_nn _ _ _).measurable (h.cst.nn_bd h.hα j)
  have h1 := grow_unif hR hδ hδ1 (mu_small hμ B hδ) (A := a') ha.le hZ
  have h2 := lim_ne hR hμ j ha (by positivity : 0 < 2 * δ * c)
  set p : ℝ → ℝ := fun α => Ex (P α) (X α) (wg (X α) (a * tu α) (nn α ρ j)) (e1 (2 * δ * c * α) j)
    (a * tu α) + |a'| / δ * (Real.log α * Real.exp (-(δ / 2 * √(Real.log α)))) with hp
  have hpl : Tendsto p atTop (𝓝 0) := by
    have h3 := (lim_sqrt (by positivity : 0 < δ / 2) 1).const_mul (|a'| / δ)
    simp only [pow_one] at h3
    simpa using h2.add h3
  have h3 : Tendsto (fun α => Real.exp (-(δ * √(Real.log α)))) atTop (𝓝 0) := by
    simpa using lim_sqrt hδ 0
  have h4 : Tendsto (fun α => μ α * B * tu α) atTop (𝓝 0) := by simpa using lim_mut hμ B 1
  refine lim_zero ?_ (by simpa using (h3.add hpl).add h4) ?_
  · filter_upwards [hR, hZ] with α h5 h6
    refine h5.ex_nonneg h6 (fun x hx => ?_) _
    have : x j ≤ 1 := hx.2 j
    linarith
  · filter_upwards [hR, hZ, h1, ev_tu_lt] with α h5 h6 h7 h8
    have hu := tu_pos h8.1
    have hα := h5.hα
    have hL : 0 < Real.log α := by linarith
    have hsq := Real.sqrt_pos.2 hL
    have hss := Real.mul_self_sqrt hL.le
    have hb0 : 0 ≤ a + 1 + 12 * δ := by positivity
    have hba : a + 1 + 12 * δ ≤ a' := by linarith
    have hpp : 0 ≤ p α := add_nonneg (h5.ex_nonneg h6 (fun x _ => (e1_pos _ _ _).le) _)
      (by positivity)
    have h9 := h5.x_decay (ξ := 1 / √(Real.log α)) (p := p α) (by positivity) hpp j
      (t0 := (a + 1 + 12 * δ) * tu α) (t1 := a' * tu α) (by positivity)
      (mul_le_mul_of_nonneg_right hba hu.le) (h6.mono
        (mul_le_mul_of_nonneg_right (by linarith) hu.le)) fun r hr => by
          rw [one_div_one_div]
          exact h7 j r ⟨hr.1.le, hr.2.le⟩
    refine h9.trans (add_le_add (add_le_add (Real.exp_le_exp.2 ?_) le_rfl) ?_)
    · have h10 : α * (1 / √(Real.log α)) * (a' * tu α - (a + 1 + 12 * δ) * tu α) =
          (a' - (a + 1 + 12 * δ)) * √(Real.log α) := by
        have h11 : α * tu α = √(Real.log α) * √(Real.log α) := by rw [mul_tu h8.1, hss]
        calc _ = (α * tu α) * (1 / √(Real.log α)) * (a' - (a + 1 + 12 * δ)) := by ring
          _ = _ := by rw [h11]; field_simp
      rw [h10]
      have := mul_le_mul_of_nonneg_right (by linarith : δ ≤ a' - (a + 1 + 12 * δ)) hsq.le
      linarith
    · have hBp := h5.cst.B_pos
      have hμ0 := h5.hμ
      have h10 : √(Real.log α) ≤ Real.log α := by
        have h11 : 1 ≤ √(Real.log α) := Real.one_le_sqrt.2 h8.2
        nlinarith
      have h11 : μ α * B / (α * (1 / √(Real.log α))) = μ α * B * (√(Real.log α) / α) := by
        field_simp
      rw [h11]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h10 hα.le) (by positivity)

/-- A colony that is not established stays small for one time unit. -/
private theorem lim_qx (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) (j : Fin d) {a a' : ℝ} (ha : 0 ≤ a)
    (haa : a ≤ a') (ha1 : a' < a + 1) :
    Tendsto (fun α => Ex (P α) (X α) (wg (X α) (a * tu α) (qq α ρ j)) (fun x => x j)
      (a' * tu α)) atTop (𝓝 0) := by
  obtain ⟨α0, h0⟩ := hR.exists
  have hcp := h0.cst.c_pos
  have hBp := h0.cst.B_pos
  have h1 : Tendsto (fun α : ℝ => Real.exp (-((1 - (a' - a)) * Real.log α))) atTop (𝓝 0) := by
    simpa using lim_log (by linarith : 0 < 1 - (a' - a)) 0
  refine lim_zero ?_ (by simpa using h1.mul_const (1 / (2 * c) + (1 / c + 1 * B))) ?_
  · filter_upwards [hR] with α h
    exact h.ex_nonneg (h.wg _ (continuous_qq _ _ _).measurable (h.cst.qq_bd h.hα j))
      (fun x hx => hx.1 j) _
  · filter_upwards [hR, hμ, ev_tu_lt] with α h h2 h3
    have hu := tu_pos h3.1
    have hα := h.hα
    have hZ := h.wg (a * tu α) (continuous_qq α ρ j).measurable (h.cst.qq_bd h.hα j)
    have hμ1 : μ α ≤ 1 := by rw [h2, div_le_one (by linarith)]; exact h3.2
    refine (h.mean_le j (mul_nonneg ha hu.le) (mul_le_mul_of_nonneg_right haa hu.le) hZ).trans ?_
    have h4 : Ex (P α) (X α) (wg (X α) (a * tu α) (qq α ρ j)) (fun x => x j) (a * tu α) ≤
        1 / (2 * c) / α := by
      rw [ex_wg]
      refine h.ex_le_const' (Wt.one 0) ((continuous_qq _ _ _).mul (continuous_apply j))
        (by positivity) (fun x hx => ?_) _
      have h5 := (h.cst.lq_le hα j hx).2
      have h6 := h.cst.c_le j
      have h7 : 0 ≤ qq α ρ j x * x j := mul_nonneg (qq_pos _ _ _ _).le (hx.1 j)
      change qq α ρ j x * x j ≤ _
      rw [div_div, le_div_iff₀ (by positivity)]
      have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg h7 hα.le)
      nlinarith
    have h5 : Real.exp (α * (a' * tu α - a * tu α)) =
        Real.exp (-((1 - (a' - a)) * Real.log α)) * α := by
      have h9 : Real.exp (α * (a' * tu α - a * tu α)) =
          Real.exp (-((1 - (a' - a)) * Real.log α)) * Real.exp (Real.log α) := by
        rw [← Real.exp_add]
        congr 1
        linear_combination (a' - a) * mul_tu h3.1
      rwa [Real.exp_log hα] at h9
    rw [h5, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h6 : (1 / c + μ α * B) / α ≤ (1 / c + 1 * B) / α := by
      refine div_le_div_of_nonneg_right ?_ hα.le
      have := mul_le_mul_of_nonneg_right hμ1 hBp.le
      linarith
    calc α * _ ≤ α * (1 / (2 * c) / α + (1 / c + 1 * B) / α) :=
          mul_le_mul_of_nonneg_left (add_le_add h4 h6) hα.le
      _ = _ := by field_simp

private theorem coord_bd (j : Fin d) :
    ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ x j ∧ x j ≤ 1 := fun _ hx => ⟨hx.1 j, hx.2 j⟩

/-- A populated colony is established. -/
private theorem lim_xq (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) (j : Fin d) {a a' : ℝ} (ha : 0 ≤ a)
    (haa : a ≤ a') : Tendsto (fun α => Ex (P α) (X α) (wg (X α) (a * tu α) fun x => x j)
      (qq α ρ j) (a' * tu α)) atTop (𝓝 0) := by
  refine lim_persist hR hμ j ha haa ?_ ?_
  · filter_upwards [hR] with α h
    exact h.wg _ (continuous_apply j).measurable (coord_bd j)
  · refine (lim_qx hR hμ j ha le_rfl (by linarith)).congr fun α => ?_
    rw [ex_wg, ex_wg]
    simp only [mul_comm]

private theorem prod_bd (hc : Cst b ρ c B) {α : ℝ} (hα : 0 < α) :
    ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ ∏ j, nn α ρ j x ∧ ∏ j, nn α ρ j x ≤ 1 := fun x hx =>
  ⟨Finset.prod_nonneg fun j _ => (hc.nn_bd hα j x hx).1,
    Finset.prod_le_one₀ (fun j _ => (hc.nn_bd hα j x hx).1) fun j _ => (hc.nn_bd hα j x hx).2⟩

private theorem continuous_prodn (α : ℝ) (ρ : Fin d → ℝ) :
    Continuous fun x : Fin d → ℝ => ∏ j, nn α ρ j x :=
  continuous_finsetProd _ fun j _ => continuous_nn α ρ j

private theorem lim_pf (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) {a a' : ℝ} (ha : 0 < a) (haa : a + 2 < a') :
    Tendsto (fun α => Ex (P α) (X α) (wg (X α) (a * tu α) fun x => ∏ j, nn α ρ j x)
      (ind {1}ᶜ) (a' * tu α)) atTop (𝓝 0) := by
  obtain ⟨α0, h0⟩ := hR.exists
  have hcp := h0.cst.c_pos
  obtain ⟨δ, hδ, hδ1, hδa⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ a + 2 + 16 * δ ≤ a' := by
    refine ⟨min (1 / 4) ((a' - a - 2) / 16), lt_min (by norm_num) (by linarith),
      min_le_left _ _, ?_⟩
    have := min_le_right (1 / 4) ((a' - a - 2) / 16)
    linarith
  have hZ : ∀ᶠ α in atTop, Wt (ℱ α) (a * tu α) (wg (X α) (a * tu α) fun x => ∏ j, nn α ρ j x) := by
    filter_upwards [hR] with α h
    exact h.wg _ (continuous_prodn _ _).measurable (prod_bd h.cst h.hα)
  refine fix_of_tendsto hR hδ hδ1 (mu_small hμ B hδ) ha.le hδa hZ fun i => ?_
  refine lim_zero ?_ (lim_ne hR hμ i ha (by positivity : 0 < 2 * δ * c)) ?_
  · filter_upwards [hR, hZ] with α h5 h6
    exact h5.ex_nonneg h6 (fun x _ => (e1_pos _ _ _).le) _
  · filter_upwards [hR] with α h
    rw [ex_wg, ex_wg]
    refine h.ex_mono (Wt.one 0) ((continuous_prodn _ _).mul (continuous_e1 _ _))
      ((continuous_nn _ _ _).mul (continuous_e1 _ _)) (fun x hx => ?_) _
    refine mul_le_mul_of_nonneg_right ?_ (e1_pos _ _ _).le
    change ∏ j, nn α ρ j x ≤ nn α ρ i x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (h.cst.nn_bd h.hα i x hx).1 (Finset.prod_le_one₀
      (fun j _ => (h.cst.nn_bd h.hα j x hx).1) fun j _ => (h.cst.nn_bd h.hα j x hx).2)

private theorem lim_qf (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) (j : Fin d) {a a' : ℝ} (ha : 0 ≤ a)
    (haa : a < a') (ha2 : a' < a + 2) :
    Tendsto (fun α => Ex (P α) (X α) (wg (X α) (a * tu α) (qq α ρ j)) (ind {1})
      (a' * tu α)) atTop (𝓝 0) := by
  set δ := (a + 2 - a') / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  have hδ2 : δ < 1 := by rw [hδ]; linarith
  have h1 := lim_qx hR hμ j ha (by linarith : a ≤ a + 1 - δ) (by linarith)
  have h2 := nofix_lim hR (a := a + 1 - δ) (by linarith) (Z := fun α => wg (X α) (a * tu α)
    (qq α ρ j)) ?_ j h1 hδ0 hδ1
  · have : a + 1 - δ + 1 - δ = a' := by rw [hδ]; ring
    rwa [this] at h2
  · filter_upwards [hR, ev_tu_lt] with α h h3
    exact (h.wg _ (continuous_qq _ _ _).measurable (h.cst.qq_bd h.hα j)).mono
      (mul_le_mul_of_nonneg_right (by linarith) (tu_pos h3.1).le)

private theorem lim_fq (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) (j : Fin d) {a a' : ℝ} (ha : 0 ≤ a)
    (haa : a ≤ a') : Tendsto (fun α => Ex (P α) (X α) (wg (X α) (a * tu α) (ind {1}))
      (qq α ρ j) (a' * tu α)) atTop (𝓝 0) := by
  have hms : MeasurableSet ({1} : Set (Fin d → ℝ)) := measurableSet_singleton _
  have hZ : ∀ᶠ α in atTop, Wt (ℱ α) (a * tu α) (wg (X α) (a * tu α) (ind {1})) := by
    filter_upwards [hR] with α h
    exact h.wg _ (measurable_ind hms) fun x _ => ind_bounds _ x
  refine lim_persist hR hμ j ha haa hZ ?_
  refine lim_zero ?_ (lim_xq hR hμ j ha le_rfl) ?_
  · filter_upwards [hR, hZ] with α h5 h6
    exact h5.ex_nonneg h6 (fun x _ => (qq_pos _ _ _ _).le) _
  · filter_upwards [hR] with α h
    rw [ex_wg, ex_wg]
    have hb1 : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |ind {1} x * qq α ρ j x| ≤ 1 := fun x hx => by
      have h1 := ind_bounds {1} x
      have h2 := h.cst.qq_bd h.hα j x hx
      rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact mul_le1 h1.2 h2.1 h2.2
    have hb2 : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |x j * qq α ρ j x| ≤ 1 := fun x hx => by
      have h1 := coord_bd j x hx
      have h2 := h.cst.qq_bd h.hα j x hx
      rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact mul_le1 h1.2 h2.1 h2.2
    refine h.ex_mono' (Wt.one 0) ((measurable_ind hms).mul (continuous_qq _ _ _).measurable)
      ((continuous_apply j).mul (continuous_qq _ _ _)).measurable hb1 hb2 (fun x hx => ?_) _
    refine mul_le_mul_of_nonneg_right ?_ (qq_pos _ _ _ _).le
    by_cases h1 : x = 1
    · subst h1; simp [ind]
    · simpa [ind, h1] using (hx.1 j)

private theorem lim_iota (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α)
    (hL : ∀ᶠ α in atTop, IsFounderLimit α (μ α) b ρ ι (P α) (X α)) {m : Fin d → ℕ}
    (hm0 : m ι = 0) (hm1 : ∀ k, k ≠ ι → 1 ≤ m k)
    (hm : ∀ i k, i ≠ k → 0 < b k i → m k ≤ m i + 1) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (qq α ρ ι) (a * tu α)) atTop (𝓝 0) := by
  obtain ⟨α0, h0⟩ := hR.exists
  have hr := h0.cst.rho_pos ι
  have hμu : ∀ᶠ α in atTop, μ α ≤ 1 * Real.exp (0 * Real.log α) := by
    filter_upwards [hμ, ev_tu_lt] with α h1 h2
    rw [h1, zero_mul, Real.exp_zero, one_mul, div_le_one (by linarith)]
    exact h2.2
  have h1 := estab_founder hR hL hm0 hm1 hm (γ := 0) (C0 := 1) one_pos zero_le_one hμu
    (a := min a (1 / 2)) (lt_min ha (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num)) (κ := 2 * ρ ι) (by positivity)
  refine lim_persist hR hμ ι (a := min a (1 / 2)) (by positivity) (min_le_left _ _)
    (Z := fun _ _ => 1) (Eventually.of_forall fun α => Wt.one _) (h1.congr fun α => ?_)
  unfold qq
  congr 2
  ring

end Limits

section Paths

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : ℝ → Measure Ω}

/-- **Fixed-time convergence integrates.** -/
private theorem int_time {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
    (hP : ∀ᶠ α in atTop, IsProbabilityMeasure (P α)) {f : ℝ → S → Ω → ℝ} {C : ℝ}
    (hm : ∀ᶠ α in atTop, Measurable (Function.uncurry (f α)))
    (hC : ∀ᶠ α in atTop, ∀ s ω, |f α s ω| ≤ C)
    (h : ∀ᵐ s ∂ν, Tendsto (fun α => ∫ ω, f α s ω ∂(P α)) atTop (𝓝 0)) :
    Tendsto (fun α => ∫ ω, ∫ s, f α s ω ∂ν ∂(P α)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun α => ∫ s, ∫ ω, f α s ω ∂(P α) ∂ν) atTop (𝓝 (∫ _, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrable_const C) h
    · filter_upwards [hP, hm] with α h1 h2
      exact (h2.stronglyMeasurable.integral_prod_right' (ν := P α)).aestronglyMeasurable
    · filter_upwards [hP, hC] with α h1 h2
      refine ae_of_all _ fun s => ?_
      have := norm_integral_le_of_norm_le_const (μ := P α) (f := fun ω => f α s ω) (C := C)
        (ae_of_all _ fun ω => h2 s ω)
      simpa using this
  rw [integral_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hP, hm, hC] with α h1 h2 h3
  refine integral_integral_swap ?_
  exact Integrable.of_bound h2.aestronglyMeasurable C (ae_of_all _ fun p => h3 p.1 p.2)

variable {K : ℝ}

/-- Time integrals over `(-2, K]`. -/
private noncomputable def nu (K : ℝ) : Measure ℝ := volume.restrict (Set.Ioc (-2) K)

private instance instFinNu : IsFiniteMeasure (nu K) := by
  unfold nu
  infer_instance

/-- Integral `∫ (1 - u) d(nu K) - 2`; equals `min θ K` for a step at `θ ≥ -2` (`K ≥ 0`). -/
private noncomputable def stp (K : ℝ) (u : ℝ → ℝ) : ℝ := ∫ a, (1 - u a) ∂(nu K) - 2

/-- The distance of `u` to the step function with jump at `θ`. -/
private noncomputable def dst (K : ℝ) (u : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ a, |u a - (Set.Ici θ).indicator (fun _ => 1) a| ∂(nu K)

private theorem int_nu {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ a, |f a| ≤ C) :
    Integrable f (nu K) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

private theorem step_abs {θ a : ℝ} : |(Set.Ici θ).indicator (fun _ => (1 : ℝ)) a| ≤ 1 := by
  by_cases h : a ∈ Set.Ici θ <;> simp [h]

private theorem meas_step (θ : ℝ) : Measurable ((Set.Ici θ).indicator fun _ => (1 : ℝ)) :=
  measurable_const.indicator measurableSet_Ici

private theorem nu_real (hK : 0 ≤ K) : (nu K).real Set.univ = K + 2 := by
  unfold nu
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by linarith)]
  ring

/-- The integral of a step function. -/
private theorem int_step (_hK : 0 ≤ K) {θ : ℝ} (h0 : -2 ≤ θ) (h1 : θ ≤ K) :
    ∫ a, (1 - (Set.Ici θ).indicator (fun _ => (1 : ℝ)) a) ∂(nu K) = θ + 2 := by
  have h2 : (fun a => 1 - (Set.Ici θ).indicator (fun _ => (1 : ℝ)) a) =
      (Set.Iio θ).indicator fun _ => (1 : ℝ) := by
    funext a
    by_cases h : a < θ
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  rw [h2, integral_indicator_const _ measurableSet_Iio]
  unfold nu
  rw [measureReal_restrict_apply measurableSet_Iio]
  have h3 : Set.Iio θ ∩ Set.Ioc (-2) K = Set.Ioo (-2) θ := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨h4, h5, -⟩; exact ⟨h5, h4⟩
    · rintro ⟨h4, h5⟩; exact ⟨h5, h4, by linarith⟩
  rw [h3, Real.volume_real_Ioo_of_le h0]
  simp

/-- **A nearly monotone path is nearly a step function.** -/
private theorem dst_le (hK : 0 ≤ K) {u : ℝ → ℝ} (hu : Measurable u) (h01 : ∀ a, 0 ≤ u a ∧ u a ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    dst K u (stp K u) ≤ 2 * (η + (∫ p, (if p.1 < p.2 then u p.1 * (1 - u p.2) else 0)
      ∂((nu K).prod (nu K))) / η) := by
  have hub : ∀ a, |u a| ≤ 1 := fun a => by rw [abs_of_nonneg (h01 a).1]; exact (h01 a).2
  have hu1 : ∀ a, |1 - u a| ≤ 1 := fun a => by
    have := h01 a
    rw [abs_le]; constructor <;> linarith
  have hiu := int_nu (K := K) hu hub
  have hi1 : Integrable (fun a => 1 - u a) (nu K) :=
    int_nu (K := K) (measurable_const.sub hu) hu1
  set θ := stp K u with hθ
  have hθ0 : -2 ≤ θ := by
    have : 0 ≤ ∫ a, (1 - u a) ∂(nu K) := integral_nonneg fun a => sub_nonneg.2 (h01 a).2
    rw [hθ]; unfold stp; linarith
  have hθ1 : θ ≤ K := by
    have : ∫ a, (1 - u a) ∂(nu K) ≤ ∫ _, (1 : ℝ) ∂(nu K) :=
      integral_mono hi1 (integrable_const _) fun a => by have := (h01 a).1; simp only; linarith
    rw [integral_const, nu_real hK, smul_eq_mul, mul_one] at this
    rw [hθ]; unfold stp; linarith
  set s : ℝ → ℝ := (Set.Ici θ).indicator fun _ => (1 : ℝ) with hs
  have hsv : ∀ a, (s a = 1 ∧ θ ≤ a) ∨ (s a = 0 ∧ a < θ) := by
    intro a
    by_cases h : θ ≤ a
    · left; exact ⟨by simp [hs, h], h⟩
    · right; exact ⟨by simp [hs, not_le.1 h], not_le.1 h⟩
  have hms : Measurable s := meas_step θ
  -- the two halves of the distance agree
  set f1 : ℝ → ℝ := fun a => (1 - s a) * u a with hf1
  set f2 : ℝ → ℝ := fun a => s a * (1 - u a) with hf2
  have hf1b : ∀ a, |f1 a| ≤ 1 := fun a => by
    rcases hsv a with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [hf1, h, hub a]
  have hf2b : ∀ a, |f2 a| ≤ 1 := fun a => by
    rcases hsv a with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [hf2, h, hu1 a]
  have hf1m : Measurable f1 := (measurable_const.sub hms).mul hu
  have hf2m : Measurable f2 := hms.mul (measurable_const.sub hu)
  have hif1 := int_nu (K := K) hf1m hf1b
  have hif2 := int_nu (K := K) hf2m hf2b
  have heq : ∫ a, f1 a ∂(nu K) = ∫ a, f2 a ∂(nu K) := by
    have h1 : ∫ a, (1 - s a) ∂(nu K) = ∫ a, (1 - u a) ∂(nu K) := by
      rw [int_step hK hθ0 hθ1, hθ]; unfold stp; ring
    have hi2 := int_nu (K := K) (measurable_const.sub hms) (f := fun a => 1 - s a) (C := 1)
      fun a => by rcases hsv a with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    have h2 : ∫ a, (f1 a - f2 a) ∂(nu K) = ∫ a, ((1 - s a) - (1 - u a)) ∂(nu K) :=
      integral_congr_ae (ae_of_all _ fun a => by simp only [hf1, hf2]; ring)
    rw [integral_sub hif1 hif2, integral_sub hi2 hi1, h1, sub_self] at h2
    linarith
  have hdst : dst K u θ = 2 * ∫ a, f1 a ∂(nu K) := by
    have h1 : dst K u θ = ∫ a, (f1 a + f2 a) ∂(nu K) := by
      unfold dst
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      change |u a - s a| = f1 a + f2 a
      have := h01 a
      rcases hsv a with ⟨h, -⟩ | ⟨h, -⟩
      · simp only [hf1, hf2, h]
        rw [abs_of_nonpos (by linarith)]; ring
      · simp only [hf1, hf2, h]
        rw [sub_zero, abs_of_nonneg this.1]; ring
    rw [h1, integral_add hif1 hif2, ← heq]; ring
  set A := ∫ a, f1 a ∂(nu K) with hA
  have hA0 : 0 ≤ A := integral_nonneg fun a => by
    have := h01 a
    rcases hsv a with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [hf1, h, this.1]
  have hAD : A * A ≤ ∫ p, (if p.1 < p.2 then u p.1 * (1 - u p.2) else 0)
      ∂((nu K).prod (nu K)) := by
    have h1 : A * A = ∫ p, f1 p.1 * f2 p.2 ∂((nu K).prod (nu K)) := by
      rw [integral_prod_mul, ← heq]
    rw [h1]
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    refine integral_mono (hif1.mul_prod hif2) ?_ fun p => ?_
    · refine Integrable.of_bound (Measurable.ite hset ((hu.comp measurable_fst).mul
        (measurable_const.sub (hu.comp measurable_snd))) measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun p => ?_)
      split_ifs
      · rw [norm_mul]
        exact mul_le1 (hub _) (norm_nonneg _) (hu1 _)
      · simp
    · change f1 p.1 * f2 p.2 ≤ if p.1 < p.2 then u p.1 * (1 - u p.2) else 0
      have h2 := h01 p.1
      have h3 := h01 p.2
      have h4 : 0 ≤ u p.1 * (1 - u p.2) := mul_nonneg h2.1 (by linarith)
      rcases hsv p.1 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · simp only [hf1, h5, sub_self, zero_mul]
        split_ifs <;> linarith
      · rcases hsv p.2 with ⟨h7, h8⟩ | ⟨h7, h8⟩
        · rw [ite_eq_left (h6.trans_le h8)]
          simp [hf1, hf2, h5, h7]
        · simp only [hf2, h7, zero_mul, mul_zero]
          split_ifs <;> linarith
  rw [hdst]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rcases le_or_gt A η with h | h
  · have : 0 ≤ (∫ p, (if p.1 < p.2 then u p.1 * (1 - u p.2) else 0) ∂((nu K).prod (nu K))) / η :=
      div_nonneg ((mul_nonneg hA0 hA0).trans hAD) hη.le
    linarith
  · have : A ≤ (∫ p, (if p.1 < p.2 then u p.1 * (1 - u p.2) else 0) ∂((nu K).prod (nu K))) / η := by
      rw [le_div_iff₀ hη]
      nlinarith
    linarith

end Paths

section Steps

variable {K : ℝ}

/-- Integration over pairs of times. -/
private noncomputable def nu2 (K : ℝ) : Measure (ℝ × ℝ) := (nu K).prod (nu K)

private instance instFinNu2 : IsFiniteMeasure (nu2 K) := by
  unfold nu2
  infer_instance

/-- The step function with jump at `θ`. -/
private noncomputable def st (θ a : ℝ) : ℝ := (Set.Ici θ).indicator (fun _ => 1) a

private theorem st_cases (θ a : ℝ) : (st θ a = 1 ∧ θ ≤ a) ∨ (st θ a = 0 ∧ a < θ) := by
  by_cases h : θ ≤ a
  · left; exact ⟨by simp [st, h], h⟩
  · right; exact ⟨by simp [st, not_le.1 h], not_le.1 h⟩

private theorem meas_st (θ : ℝ) : Measurable (st θ) := meas_step θ

private theorem st_abs (θ a : ℝ) : |st θ a| ≤ 1 := step_abs

/-- Disordered-pair integrand at one time pair `p` for `v` following `w` with delay `s`. -/
private noncomputable def dis (s : ℝ) (v w : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (if p.2 < p.1 - s then (1 - v p.1) * w p.2 else 0) +
    if p.1 - s < p.2 then v p.1 * (1 - w p.2) else 0

private theorem dis_bd {s : ℝ} {v w : ℝ → ℝ} (hv1 : ∀ a, 0 ≤ v a ∧ v a ≤ 1)
    (hw1 : ∀ a, 0 ≤ w a ∧ w a ≤ 1) (p : ℝ × ℝ) : 0 ≤ dis s v w p ∧ dis s v w p ≤ 2 := by
  have h1 := hv1 p.1
  have h2 := hw1 p.2
  unfold dis
  constructor
  · refine add_nonneg ?_ ?_ <;> split_ifs <;> nlinarith
  · have h3 : (if p.2 < p.1 - s then (1 - v p.1) * w p.2 else 0) ≤ 1 := by
      split_ifs <;> nlinarith
    have h4 : (if p.1 - s < p.2 then v p.1 * (1 - w p.2) else 0) ≤ 1 := by
      split_ifs <;> nlinarith
    linarith

private theorem dis_meas {S : Type*} [MeasurableSpace S] {s : ℝ} {v w : S → ℝ → ℝ}
    (hv : Measurable (Function.uncurry v)) (hw : Measurable (Function.uncurry w)) :
    Measurable fun q : (ℝ × ℝ) × S => dis s (v q.2) (w q.2) q.1 := by
  have h1 : Measurable fun q : (ℝ × ℝ) × S => v q.2 q.1.1 :=
    hv.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have h2 : Measurable fun q : (ℝ × ℝ) × S => w q.2 q.1.2 :=
    hw.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h3 : Measurable fun q : (ℝ × ℝ) × S => q.1.1 - s :=
    (measurable_fst.comp measurable_fst).sub_const s
  have h4 : Measurable fun q : (ℝ × ℝ) × S => q.1.2 := measurable_snd.comp measurable_fst
  unfold dis
  exact (Measurable.ite (measurableSet_lt h4 h3) ((measurable_const.sub h1).mul h2)
    measurable_const).add (Measurable.ite (measurableSet_lt h3 h4)
      (h1.mul (measurable_const.sub h2)) measurable_const)

/-- **A path that follows a step function with delay `s` is close to a step function.** -/
private theorem follow (hK : 0 ≤ K) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) {v w : ℝ → ℝ}
    (hv : Measurable v) (hw : Measurable w) (hv1 : ∀ a, 0 ≤ v a ∧ v a ≤ 1)
    (hw1 : ∀ a, 0 ≤ w a ∧ w a ≤ 1) (hv0 : ∀ a ≤ 0, v a = 0) {θ : ℝ} (h0 : -2 ≤ θ) (h1 : θ ≤ K)
    {η : ℝ} (hη : 0 < η) :
    dst K v (θ + s) ≤ 2 * η + (∫ p, dis s v w p ∂(nu2 K) + (K + 2) * dst K w θ) / η := by
  have hvb : ∀ a, |v a| ≤ 1 := fun a => by rw [abs_of_nonneg (hv1 a).1]; exact (hv1 a).2
  have hwb : ∀ a, |w a| ≤ 1 := fun a => by rw [abs_of_nonneg (hw1 a).1]; exact (hw1 a).2
  have hds : ∀ a, |w a - st θ a| ≤ 1 := fun a => by
    have := hw1 a
    rcases st_cases θ a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, abs_le] <;> constructor <;> linarith
  have hdv : ∀ a, |v a - st (θ + s) a| ≤ 1 := fun a => by
    have := hv1 a
    rcases st_cases (θ + s) a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, abs_le] <;> constructor <;> linarith
  have hiD : Integrable (fun a => |w a - st θ a|) (nu K) :=
    int_nu (hw.sub (meas_st θ)).abs fun a => by rw [abs_abs]; exact hds a
  have hmd : Measurable (dis s v w) := by
    have := dis_meas (S := Unit) (s := s) (v := fun _ => v) (w := fun _ => w)
      (hv.comp measurable_snd) (hw.comp measurable_snd)
    exact this.comp (measurable_id.prodMk (measurable_const (a := ())))
  have hid : Integrable (dis s v w) ((nu K).prod (nu K)) :=
    Integrable.of_bound hmd.aestronglyMeasurable 2 (ae_of_all _ fun p => by
      have := dis_bd (s := s) hv1 hw1 p
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
  have hidl := hid.integral_prod_left
  set δ := dst K w θ with hδ
  have hδe : δ = ∫ a, |w a - st θ a| ∂(nu K) := rfl
  have hδ0 : 0 ≤ δ := integral_nonneg fun a => abs_nonneg _
  -- the distance to the jump is controlled by the disordered mass
  have key : ∀ a ∈ Set.Ioc (-2 : ℝ) K, |v a - st (θ + s) a| * |a - s - θ| ≤
      ∫ a', dis s v w (a, a') ∂(nu K) + δ := by
    intro a ha
    have hI : Integrable (fun a' => dis s v w (a, a')) (nu K) :=
      int_nu (hmd.comp (measurable_const.prodMk measurable_id)) (C := 2) fun a' => by
        have := dis_bd (s := s) hv1 hw1 (a, a')
        rw [abs_of_nonneg this.1]; exact this.2
    have hd0 : 0 ≤ ∫ a', dis s v w (a, a') ∂(nu K) :=
      integral_nonneg fun a' => (dis_bd hv1 hw1 (a, a')).1
    have hva := hv1 a
    rcases st_cases (θ + s) a with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), hδe, ← integral_add hI hiD]
      have h4 : (1 - v a) * (a - s - θ) =
          ∫ a', (Set.Ico θ (a - s)).indicator (fun _ => 1 - v a) a' ∂(nu K) := by
        rw [integral_indicator_const _ measurableSet_Ico]
        unfold nu
        rw [measureReal_restrict_apply measurableSet_Ico]
        have h5 : volume.real (Set.Ico θ (a - s) ∩ Set.Ioc (-2) K) = a - s - θ := by
          have h6 : Set.Ioo θ (a - s) ⊆ Set.Ico θ (a - s) ∩ Set.Ioc (-2) K := fun y hy =>
            ⟨⟨hy.1.le, hy.2⟩, h0.trans_lt hy.1, by linarith [hy.2, ha.2]⟩
          refine le_antisymm ?_ ?_
          · refine (measureReal_mono Set.inter_subset_left (by simp)).trans ?_
            rw [Real.volume_real_Ico_of_le (by linarith)]
          · refine le_trans ?_ (measureReal_mono h6 (measure_ne_top_of_subset
              Set.inter_subset_left (by simp)))
            rw [Real.volume_real_Ioo_of_le (by linarith)]
        rw [h5, smul_eq_mul, mul_comm]
      rw [neg_sub, h4]
      refine integral_mono (int_nu (measurable_const.indicator measurableSet_Ico) (C := 1)
        fun a' => ?_) (hI.add hiD) fun a' => ?_
      · by_cases h : a' ∈ Set.Ico θ (a - s)
        · rw [Set.indicator_of_mem h, abs_le]; constructor <;> linarith
        · rw [Set.indicator_of_notMem h]; simp
      · by_cases h : a' ∈ Set.Ico θ (a - s)
        · rw [Set.indicator_of_mem h]
          rcases st_cases θ a' with ⟨h7, h8⟩ | ⟨h7, h8⟩
          · have h9 := hw1 a'
            simp only [dis, h7]
            rw [ite_eq_left h.2, ite_eq_right (not_lt.2 h.2.le), abs_of_nonpos (by linarith)]
            nlinarith
          · exact absurd h.1 (not_le.2 h8)
        · rw [Set.indicator_of_notMem h]
          exact add_nonneg (dis_bd hv1 hw1 _).1 (abs_nonneg _)
    · rw [h2, sub_zero, abs_of_nonneg hva.1, abs_of_nonpos (by linarith)]
      rcases le_or_gt a 0 with ha0 | ha0
      · rw [hv0 a ha0, zero_mul]
        exact add_nonneg hd0 hδ0
      rw [hδe, ← integral_add hI hiD]
      have h4 : v a * -(a - s - θ) =
          ∫ a', (Set.Ioo (a - s) θ).indicator (fun _ => v a) a' ∂(nu K) := by
        rw [integral_indicator_const _ measurableSet_Ioo]
        unfold nu
        rw [measureReal_restrict_apply measurableSet_Ioo]
        have h5 : Set.Ioo (a - s) θ ∩ Set.Ioc (-2) K = Set.Ioo (a - s) θ :=
          Set.inter_eq_left.2 fun y hy => ⟨by linarith [hy.1], hy.2.le.trans h1⟩
        rw [h5, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
        ring
      rw [h4]
      refine integral_mono (int_nu (measurable_const.indicator measurableSet_Ioo) (C := 1)
        fun a' => ?_) (hI.add hiD) fun a' => ?_
      · by_cases h : a' ∈ Set.Ioo (a - s) θ
        · rw [Set.indicator_of_mem h]; exact hvb a
        · rw [Set.indicator_of_notMem h]; simp
      · by_cases h : a' ∈ Set.Ioo (a - s) θ
        · rw [Set.indicator_of_mem h]
          rcases st_cases θ a' with ⟨h7, h8⟩ | ⟨h7, h8⟩
          · exact absurd h.2 (not_lt.2 h8)
          · have h9 := hw1 a'
            simp only [dis, h7]
            rw [ite_eq_right (not_lt.2 h.1.le), ite_eq_left h.1, sub_zero, abs_of_nonneg h9.1]
            nlinarith
        · rw [Set.indicator_of_notMem h]
          exact add_nonneg (dis_bd hv1 hw1 _).1 (abs_nonneg _)
  -- integrate, splitting at distance `η` from the jump
  have hpt : ∀ᵐ a ∂(nu K), |v a - st (θ + s) a| ≤ (Set.Ioo (θ + s - η) (θ + s + η)).indicator
      (fun _ => 1) a + (∫ a', dis s v w (a, a') ∂(nu K) + δ) / η := by
    unfold nu
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun a ha => ?_)
    have h2 := key a ha
    have h3 : 0 ≤ ∫ a', dis s v w (a, a') ∂(nu K) + δ :=
      add_nonneg (integral_nonneg fun a' => (dis_bd hv1 hw1 (a, a')).1) hδ0
    by_cases h : a ∈ Set.Ioo (θ + s - η) (θ + s + η)
    · rw [Set.indicator_of_mem h]
      have := div_nonneg h3 hη.le
      have := hdv a
      unfold nu at *
      linarith
    · rw [Set.indicator_of_notMem h, zero_add, le_div_iff₀ hη]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) h2
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
  have hi1 : Integrable ((Set.Ioo (θ + s - η) (θ + s + η)).indicator fun _ => (1 : ℝ)) (nu K) :=
    (integrable_const _).indicator measurableSet_Ioo
  have hi2 : Integrable (fun a => (∫ a', dis s v w (a, a') ∂(nu K) + δ) / η) (nu K) :=
    (hidl.add (integrable_const δ)).div_const η
  have h2 : dst K v (θ + s) ≤ ∫ a, ((Set.Ioo (θ + s - η) (θ + s + η)).indicator (fun _ => 1) a +
      (∫ a', dis s v w (a, a') ∂(nu K) + δ) / η) ∂(nu K) :=
    integral_mono_ae (int_nu (hv.sub (meas_st _)).abs fun a => by rw [abs_abs]; exact hdv a)
      (hi1.add hi2) hpt
  refine h2.trans ?_
  rw [integral_add hi1 hi2, integral_div, integral_add hidl (integrable_const δ), integral_const,
    nu_real hK, integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, smul_eq_mul, mul_one]
  have h3 : (nu K).real (Set.Ioo (θ + s - η) (θ + s + η)) ≤ 2 * η := by
    unfold nu
    rw [measureReal_restrict_apply measurableSet_Ioo]
    refine (measureReal_mono Set.inter_subset_left (by simp)).trans ?_
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    linarith
  have h4 : ∫ a, ∫ a', dis s v w (a, a') ∂(nu K) ∂(nu K) = ∫ p, dis s v w p ∂(nu2 K) := by
    unfold nu2
    rw [integral_prod _ hid]
  rw [h4]
  linarith

private theorem stp_bd (hK : 0 ≤ K) {u : ℝ → ℝ} (hu : Measurable u)
    (h01 : ∀ a, 0 ≤ u a ∧ u a ≤ 1) : -2 ≤ stp K u ∧ stp K u ≤ K := by
  have hi1 : Integrable (fun a => 1 - u a) (nu K) :=
    int_nu (measurable_const.sub hu) (C := 1) fun a => by
      have := h01 a
      rw [abs_le]; constructor <;> linarith
  constructor
  · have : 0 ≤ ∫ a, (1 - u a) ∂(nu K) := integral_nonneg fun a => sub_nonneg.2 (h01 a).2
    unfold stp; linarith
  · have : ∫ a, (1 - u a) ∂(nu K) ≤ ∫ _, (1 : ℝ) ∂(nu K) :=
      integral_mono hi1 (integrable_const _) fun a => by have := (h01 a).1; simp only; linarith
    rw [integral_const, nu_real hK, smul_eq_mul, mul_one] at this
    unfold stp; linarith

end Steps

section Hazard

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B : ℝ} {μ : ℝ → ℝ} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
  {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ} {ι : Fin d}

/-- The infection pressure on colony `j`. -/
private noncomputable def prs (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (j : Fin d)
    (x : Fin d → ℝ) : ℝ := 2 * ρ j * ∑ k ∈ Finset.univ.erase j, b j k * x k

private theorem continuous_prs (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (j : Fin d) :
    Continuous (prs b ρ j) :=
  continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))

private theorem Cst.prs_bd (hc : Cst b ρ c B) (j : Fin d) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) : 0 ≤ prs b ρ j x ∧ prs b ρ j x ≤ 2 * B := by
  have h1 := hc.rho_pos j
  have h2 := hc.rho_le_one j
  have h3 : 0 ≤ ∑ k ∈ Finset.univ.erase j, b j k * x k := Finset.sum_nonneg fun k hk =>
    mul_nonneg (hc.nonneg j k (Finset.ne_of_mem_erase hk).symm) (hx.1 k)
  have h4 : ∑ k ∈ Finset.univ.erase j, b j k * x k ≤ B :=
    (Finset.sum_le_sum fun k hk => mul_le_of_le_one_right
      (hc.nonneg j k (Finset.ne_of_mem_erase hk).symm) (hx.2 k)).trans (hc.B_sum j)
  unfold prs
  refine ⟨by positivity, ?_⟩
  nlinarith

/-- **Drift of establishment**: up to small errors a colony is established at the rate given by
the infection pressure, as long as it is not established. -/
private theorem Cst.gen_nn (hc : Cst b ρ c B) {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) (j : Fin d)
    {x : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (h0 : x ≠ 0) :
    |gen α μ b ρ (nn α ρ j) x - α * μ * (qq α ρ j x * prs b ρ j x)| ≤
      2 * α / c * es ρ 0 α x + μ * B := by
  have hf : nn α ρ j = fun x => 1 + -(qq α ρ j x) := by
    funext x; unfold nn; ring
  have hsq : ContDiff ℝ 2 fun x : Fin d → ℝ => -(qq α ρ j x) := (smooth_e1 _ j).neg
  have hg : gen α μ b ρ (nn α ρ j) x = -gen α μ b ρ (qq α ρ j) x := by
    have h1 := gen_sum (α := α) (μ := μ) (b := b) (ρ := ρ) (Finset.univ : Finset (Fin 2))
      (f := fun m => if m = 0 then lexp 0 0 else fun x => -(qq α ρ j x)) (fun m => by
        by_cases hm : m = 0
        · simp only [hm, ite_true]; exact smooth_lexp _ _
        · simp only [hm, ite_false]; exact hsq) x
    simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false] at h1
    have h2 : (fun x : Fin d → ℝ => lexp 0 0 x + -(qq α ρ j x)) = nn α ρ j := by
      rw [hf]; funext x; simp [lexp]
    rw [h2, gen_neg, gen_lexp] at h1
    simpa using h1
  rw [hg, hc.gen_qq, neg_neg, mg_eq_sub]
  obtain ⟨hex0, hex⟩ := hc.excess hα j hx h0
  set A := (α * cth (α * weightedFreq ρ x) - α) * (x j * (1 - x j)) with hA
  set S := ∑ k ∈ Finset.univ.erase j, b j k * x k with hS
  set T := ∑ k ∈ Finset.univ.erase j, b j k with hT
  have hq := hc.qq_bd hα j x hx
  have hlq := hc.lq_le hα j hx
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k hk =>
    hc.nonneg j k (Finset.ne_of_mem_erase hk).symm
  have hT1 : T ≤ B := hc.B_sum j
  have h1 : qq α ρ j x * (2 * α * ρ j) * (A + μ * (S - T * x j)) -
      α * μ * (qq α ρ j x * prs b ρ j x) =
        qq α ρ j x * (2 * α * ρ j) * A - μ * T * (qq α ρ j x * (2 * α * ρ j) * x j) := by
    unfold prs
    rw [← hS]
    ring
  rw [h1]
  have hρ := hc.rho_pos j
  have hρ1 := hc.rho_le_one j
  have h2 : 0 ≤ qq α ρ j x * (2 * α * ρ j) * A :=
    mul_nonneg (mul_nonneg hq.1 (by positivity)) hex0
  have h3 : qq α ρ j x * (2 * α * ρ j) * A ≤ 2 * α / c * es ρ 0 α x := by
    have h4 : qq α ρ j x * (2 * α * ρ j) ≤ 1 * (2 * α * 1) :=
      mul_le_mul hq.2 (mul_le_mul_of_nonneg_left hρ1 (by positivity)) (by positivity)
      zero_le_one
    calc _ ≤ 1 * (2 * α * 1) * (es ρ 0 α x / c) := mul_le_mul h4 hex hex0 (by positivity)
      _ = _ := by ring
  have h5 : 0 ≤ μ * T * (qq α ρ j x * (2 * α * ρ j) * x j) :=
    mul_nonneg (mul_nonneg hμ hT0) hlq.1
  have h6 : μ * T * (qq α ρ j x * (2 * α * ρ j) * x j) ≤ μ * B :=
    mul_le_mul_of_nonneg_left hT1 hμ |> fun h => (mul_le_of_le_one_right
      (mul_nonneg hμ hT0) hlq.2).trans h
  rw [abs_le]
  constructor <;> linarith

/-- The product `∏ (1 + θ_j n_j)`. -/
private noncomputable def fpr (α : ℝ) (ρ θ : Fin d → ℝ) (S : Finset (Fin d)) (x : Fin d → ℝ) : ℝ :=
  ∏ j ∈ S, (1 + θ j * nn α ρ j x)

private theorem smooth_nn (α : ℝ) (ρ : Fin d → ℝ) (j : Fin d) : ContDiff ℝ 2 (nn α ρ j) :=
  contDiff_const.sub (smooth_e1 _ j)

private theorem smooth_fpr (α : ℝ) (ρ θ : Fin d → ℝ) (S : Finset (Fin d)) :
    ContDiff ℝ 2 (fpr α ρ θ S) :=
  contDiff_prod fun j _ => contDiff_const.add (contDiff_const.mul (smooth_nn α ρ j))

private theorem pd_nn (α : ℝ) (ρ : Fin d → ℝ) {i j : Fin d} (h : i ≠ j) (x : Fin d → ℝ) :
    partialDeriv (nn α ρ j) i x = 0 := by
  refine pd_of ?_
  have h1 : (fun t : ℝ => nn α ρ j (x + t • Pi.single i (1 : ℝ))) = fun _ => nn α ρ j x := by
    funext t
    unfold nn qq e1
    simp [Pi.single_eq_of_ne h.symm]
  rw [h1]
  exact hasDerivAt_const _ _

private theorem pd_fpr (α : ℝ) (ρ θ : Fin d → ℝ) {i : Fin d} {S : Finset (Fin d)} (h : i ∉ S)
    (x : Fin d → ℝ) : partialDeriv (fpr α ρ θ S) i x = 0 := by
  refine pd_of ?_
  have h1 : (fun t : ℝ => fpr α ρ θ S (x + t • Pi.single i (1 : ℝ))) = fun _ => fpr α ρ θ S x := by
    funext t
    unfold fpr
    refine Finset.prod_congr rfl fun j hj => ?_
    have h2 : j ≠ i := fun h3 => h (h3 ▸ hj)
    unfold nn qq e1
    simp [Pi.single_eq_of_ne h2]
  rw [h1]
  exact hasDerivAt_const _ _

/-- The generator on the product, colony by colony. -/
private theorem gen_fpr (α μ : ℝ) (b : Fin d → Fin d → ℝ) (ρ θ : Fin d → ℝ) (S : Finset (Fin d))
    (x : Fin d → ℝ) : gen α μ b ρ (fpr α ρ θ S) x =
      ∑ j ∈ S, fpr α ρ θ (S.erase j) x * (θ j * gen α μ b ρ (nn α ρ j) x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h1 : fpr α ρ θ (∅ : Finset (Fin d)) = lexp 0 0 := by
      funext x; simp [fpr, lexp]
    rw [h1, gen_lexp]
    simp
  | insert i S hi ih =>
    have h1 : fpr α ρ θ (insert i S) = fun x => (1 + θ i * nn α ρ i x) * fpr α ρ θ S x := by
      funext x; unfold fpr; rw [Finset.prod_insert hi]
    have hs1 : ContDiff ℝ 2 fun x : Fin d → ℝ => 1 + θ i * nn α ρ i x :=
      contDiff_const.add (contDiff_const.mul (smooth_nn α ρ i))
    have hg1 : gen α μ b ρ (fun x => 1 + θ i * nn α ρ i x) x =
        θ i * gen α μ b ρ (nn α ρ i) x := by
      have h2 : (fun x : Fin d → ℝ => 1 + θ i * nn α ρ i x) =
          fun x => ∑ m : Fin 2, (if m = 0 then lexp 0 0 else fun x => θ i * nn α ρ i x) x := by
        funext x; simp [lexp]
      rw [h2, gen_sum _ (fun m => by
        by_cases hm : m = 0
        · simp only [hm, ite_true]; exact smooth_lexp _ _
        · simp only [hm, ite_false]; exact contDiff_const.mul (smooth_nn α ρ i))]
      simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false]
      rw [gen_lexp]
      have h3 : gen α μ b ρ (fun x => θ i * nn α ρ i x) x = θ i * gen α μ b ρ (nn α ρ i) x := by
        unfold gen wfGenerator
        simp only [pd_const_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h3]
      simp
    have hd : Differentiable ℝ (nn α ρ i) := (smooth_nn α ρ i).differentiable (by norm_num)
    have hcross : ∑ k, x k * (1 - x k) / ρ k * (partialDeriv (fun x => 1 + θ i * nn α ρ i x) k x *
        partialDeriv (fpr α ρ θ S) k x) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i
      · rw [hk, pd_fpr α ρ θ hi, mul_zero, mul_zero]
      · have h4 : partialDeriv (fun x => 1 + θ i * nn α ρ i x) k x = 0 := by
          rw [pd_add (differentiable_const _) (hd.const_mul _), pd_const_mul, pd_const]
          simp [pd_nn α ρ hk]
        rw [h4, zero_mul, mul_zero]
    rw [h1, gen_mul hs1 (smooth_fpr α ρ θ S), hcross, hg1, ih, add_zero, Finset.sum_insert hi,
      Finset.erase_insert hi, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    have h5 : (insert i S).erase j = insert i (S.erase j) := by
      rw [Finset.erase_insert_of_ne hji.symm]
    have h6 : i ∉ S.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    rw [h5]
    unfold fpr
    rw [Finset.prod_insert h6]
    ring

end Hazard

section Relations

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B : ℝ} {μ : ℝ → ℝ} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
  {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ} {ι : Fin d} {K : ℝ}

/-- The rescaled path `X α (a * tu α).toNNReal`; for `α > 1` it rests at `X α 0` for `a ≤ 0`. -/
private noncomputable def pa (X : ℝ → ℝ≥0 → Ω → Fin d → ℝ) (α : ℝ) (ω : Ω) (a : ℝ) : Fin d → ℝ :=
  X α (a * tu α).toNNReal ω

private theorem pa_nonpos {α : ℝ} (hα : 1 < α) {a : ℝ} (ha : a ≤ 0) (ω : Ω) :
    pa X α ω a = pa X α ω 0 := by
  unfold pa
  rw [Real.toNNReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha (tu_pos hα).le), zero_mul,
    Real.toNNReal_zero]

private theorem pa_meas {α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hR : Run c B α μ b ρ ℱ P (X α)) : Measurable (Function.uncurry (pa X α)) := by
  have h1 : Measurable (Function.uncurry fun (a : ℝ) (ω : Ω) => pa X α ω a) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => (hR.path ω).comp (continuous_id.mul continuous_const)) fun a => hR.meas _
  exact h1.comp measurable_swap

/-- Joint measurability of `f (pa X α ω a)` in the sample `ω` and one rescaled time `a`. -/
private theorem pair_meas {α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hR : Run c B α μ b ρ ℱ P (X α)) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry fun ω a => f (pa X α ω a)) := hf.comp (pa_meas hR)

private theorem ex_pair (α : ℝ) (f g : (Fin d → ℝ) → ℝ) (a a' : ℝ) :
    Ex (P α) (X α) (wg (X α) (a * tu α) f) g (a' * tu α) =
      ∫ ω, f (pa X α ω a) * g (pa X α ω a') ∂(P α) := by
  unfold Ex wg pa
  simp only [one_mul]

private theorem lim_ae {F : ℝ → Ω → ℝ} (h : ∀ᶠ α in atTop, ∀ᵐ ω ∂(P α), F α ω = 0) :
    Tendsto (fun α => ∫ ω, F α ω ∂(P α)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with α h1
  rw [integral_congr_ae h1, integral_zero]

private theorem nn_zero (α : ℝ) (ρ : Fin d → ℝ) (j : Fin d) : nn α ρ j 0 = 0 := by
  simp [nn, qq, e1]

/-- The hypotheses of the slow regime. -/
private structure Slow (c B : ℝ) (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (μ : ℝ → ℝ)
    (ℱ : ℝ → Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω) (X : ℝ → ℝ≥0 → Ω → Fin d → ℝ) : Prop where
  run : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α)
  mu : ∀ᶠ α in atTop, μ α = 1 / Real.log α
  zero : ∀ᶠ α in atTop, ∀ᵐ ω ∂(P α), X α 0 ω = 0

private theorem Slow.pa0 (h : Slow c B b ρ μ ℱ P X) {a : ℝ} (ha : a ≤ 0) :
    ∀ᶠ α in atTop, ∀ᵐ ω ∂(P α), pa X α ω a = 0 := by
  filter_upwards [h.zero, ev_tu_lt] with α h1 h2
  filter_upwards [h1] with ω h3
  rw [pa_nonpos h2.1 ha]
  unfold pa
  rw [zero_mul, Real.toNNReal_zero, h3]

private theorem Slow.nq (h : Slow c B b ρ μ ℱ P X) (j : Fin d) {a a' : ℝ} (haa : a ≤ a') :
    Tendsto (fun α => ∫ ω, nn α ρ j (pa X α ω a) * (1 - nn α ρ j (pa X α ω a')) ∂(P α)) atTop
      (𝓝 0) := by
  rcases le_or_gt a 0 with ha | ha
  · refine lim_ae ((h.pa0 ha).mono fun α h1 => h1.mono fun ω h2 => ?_)
    rw [h2, nn_zero, zero_mul]
  · refine (lim_nq h.run h.mu j ha haa).congr fun α => ?_
    rw [ex_pair]
    simp only [nn, sub_sub_cancel]

private theorem Slow.dx (h : Slow c B b ρ μ ℱ P X) (j : Fin d) (p : ℝ × ℝ) :
    Tendsto (fun α => ∫ ω, dis 1 (fun a => pa X α ω a j) (fun a => nn α ρ j (pa X α ω a)) p
      ∂(P α)) atTop (𝓝 0) := by
  obtain ⟨a, a'⟩ := p
  unfold dis
  simp only
  rcases lt_trichotomy a' (a - 1) with h1 | h1 | h1
  · simp only [ite_eq_left h1, ite_eq_right (not_lt.2 h1.le), add_zero]
    rcases le_or_gt a' 0 with ha | ha
    · refine lim_ae ((h.pa0 ha).mono fun α h1 => h1.mono fun ω h2 => ?_)
      rw [h2, nn_zero, mul_zero]
    · refine (lim_nx h.run h.mu j ha (by linarith)).congr fun α => ?_
      rw [ex_pair]
      simp only [mul_comm]
  · simp only [h1, lt_irrefl, ite_false, add_zero, integral_zero]
    exact tendsto_const_nhds
  · simp only [ite_eq_right (not_lt.2 h1.le), ite_eq_left h1, zero_add]
    rcases le_or_gt a 0 with ha | ha
    · refine lim_ae ((h.pa0 ha).mono fun α h1 => h1.mono fun ω h2 => ?_)
      rw [h2, Pi.zero_apply, zero_mul]
    rcases le_or_gt a a' with h2 | h2
    · refine (lim_xq h.run h.mu j ha.le h2).congr fun α => ?_
      rw [ex_pair]
      simp only [nn, sub_sub_cancel]
    rcases le_or_gt 0 a' with h3 | h3
    · refine (lim_qx h.run h.mu j h3 h2.le (by linarith)).congr fun α => ?_
      rw [ex_pair]
      simp only [nn, sub_sub_cancel, mul_comm]
    · refine (lim_qx h.run h.mu j le_rfl ha.le (by linarith)).congr' ?_
      filter_upwards [ev_tu_lt] with α h4
      rw [ex_pair]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [nn, sub_sub_cancel, mul_comm, pa_nonpos h4.1 h3.le]

private theorem Slow.fq (h : Slow c B b ρ μ ℱ P X) (hd : (0 : Fin d → ℝ) ≠ 1) (j : Fin d)
    {a a' : ℝ} (haa : a - 2 < a') :
    Tendsto (fun α => ∫ ω, ind {1} (pa X α ω a) * (1 - nn α ρ j (pa X α ω a')) ∂(P α)) atTop
      (𝓝 0) := by
  rcases le_or_gt a 0 with ha | ha
  · refine lim_ae ((h.pa0 ha).mono fun α h1 => h1.mono fun ω h2 => ?_)
    rw [h2]
    simp [ind, hd]
  rcases le_or_gt a a' with h2 | h2
  · refine (lim_fq h.run h.mu j ha.le h2).congr fun α => ?_
    rw [ex_pair]
    simp only [nn, sub_sub_cancel]
  rcases le_or_gt 0 a' with h3 | h3
  · refine (lim_qf h.run h.mu j h3 h2 (by linarith)).congr fun α => ?_
    rw [ex_pair]
    simp only [nn, sub_sub_cancel, mul_comm]
  · refine (lim_qf h.run h.mu j le_rfl ha (by linarith)).congr' ?_
    filter_upwards [ev_tu_lt] with α h4
    rw [ex_pair]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [nn, sub_sub_cancel, mul_comm, pa_nonpos h4.1 h3.le]

private theorem ind_compl (x : Fin d → ℝ) : ind {1}ᶜ x = 1 - ind {1} x := by
  unfold ind
  by_cases h : x = 1 <;> simp [h]

private theorem one_sub_prod_le {S : Finset (Fin d)} {u : Fin d → ℝ}
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) : 1 - ∏ j ∈ S, u j ≤ ∑ j ∈ S, (1 - u j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 := hu i
    have h2 : ∏ j ∈ S, u j ≤ 1 := Finset.prod_le_one₀ (fun j _ => (hu j).1) fun j _ => (hu j).2
    nlinarith

private theorem Slow.df (h : Slow c B b ρ μ ℱ P X) (hd : (0 : Fin d → ℝ) ≠ 1) (i : Fin d)
    (p : ℝ × ℝ) :
    Tendsto (fun α => ∫ ω, dis 2 (fun a => ind {1} (pa X α ω a))
      (fun a => ∏ j, nn α ρ j (pa X α ω a)) p ∂(P α)) atTop (𝓝 0) := by
  obtain ⟨a, a'⟩ := p
  unfold dis
  simp only
  rcases lt_trichotomy a' (a - 2) with h1 | h1 | h1
  · simp only [ite_eq_left h1, ite_eq_right (not_lt.2 h1.le), add_zero]
    rcases le_or_gt a' 0 with ha | ha
    · refine lim_ae ((h.pa0 ha).mono fun α h1 => h1.mono fun ω h2 => ?_)
      rw [h2, Finset.prod_eq_zero (Finset.mem_univ i) (nn_zero α ρ i), mul_zero]
    · refine (lim_pf h.run h.mu ha (by linarith)).congr fun α => ?_
      rw [ex_pair]
      simp only [ind_compl, mul_comm]
  · simp only [h1, lt_irrefl, ite_false, add_zero, integral_zero]
    exact tendsto_const_nhds
  · simp only [ite_eq_right (not_lt.2 h1.le), ite_eq_left h1, zero_add]
    have h2 := tendsto_finsetSum Finset.univ fun j _ => h.fq hd j h1
    rw [Finset.sum_const_zero] at h2
    have hms : MeasurableSet ({1} : Set (Fin d → ℝ)) := measurableSet_singleton _
    have hb : ∀ α, Run c B α (μ α) b ρ (ℱ α) (P α) (X α) → ∀ ω j a, 0 ≤ nn α ρ j (pa X α ω a) ∧
        nn α ρ j (pa X α ω a) ≤ 1 := fun α hr ω j a => hr.cst.nn_bd hr.hα j _ (hr.mem _ ω)
    refine lim_zero ?_ h2 ?_
    · filter_upwards [h.run] with α hr
      refine integral_nonneg fun ω => mul_nonneg (ind_bounds _ _).1 (sub_nonneg.2 ?_)
      exact Finset.prod_le_one₀ (fun j _ => (hb α hr ω j a').1) fun j _ => (hb α hr ω j a').2
    · filter_upwards [h.run] with α hr
      have := hr.prob
      have hmi : Measurable fun ω => ind {1} (pa X α ω a) := (measurable_ind hms).comp (hr.meas _)
      have hmn : ∀ j, Measurable fun ω => nn α ρ j (pa X α ω a') := fun j =>
        (continuous_nn α ρ j).measurable.comp (hr.meas _)
      have hi : ∀ j ∈ Finset.univ, Integrable (fun ω => ind {1} (pa X α ω a) *
          (1 - nn α ρ j (pa X α ω a'))) (P α) := fun j _ => by
        refine Integrable.of_bound (hmi.mul (measurable_const.sub (hmn j))).aestronglyMeasurable 1
          (ae_of_all _ fun ω => ?_)
        have h3 := ind_bounds {1} (pa X α ω a)
        have h4 := hb α hr ω j a'
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3.1 (by linarith))]
        nlinarith
      rw [← integral_finsetSum _ hi]
      refine integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) (integrable_finsetSum _ hi)
        (ae_of_all _ fun ω => ?_)
      · refine mul_nonneg (ind_bounds _ _).1 (sub_nonneg.2 ?_)
        exact Finset.prod_le_one₀ (fun j _ => (hb α hr ω j a').1) fun j _ => (hb α hr ω j a').2
      · simp only
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (one_sub_prod_le fun j => hb α hr ω j a')
          (ind_bounds _ _).1

end Relations

section Averages

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B : ℝ} {μ : ℝ → ℝ} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
  {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ} {ι : Fin d} {K : ℝ}

private theorem lim_eta {D I : ℝ → Ω → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hP : ∀ᶠ α in atTop, IsProbabilityMeasure (P α)) (hD0 : ∀ α ω, 0 ≤ D α ω)
    (h : ∀ η > 0, ∀ᶠ α in atTop, ∀ᵐ ω ∂(P α), D α ω ≤ κ * η + I α ω / η)
    (hI : ∀ᶠ α in atTop, Integrable (I α) (P α))
    (hl : Tendsto (fun α => ∫ ω, I α ω ∂(P α)) atTop (𝓝 0)) :
    Tendsto (fun α => ∫ ω, D α ω ∂(P α)) atTop (𝓝 0) := by
  refine lim_param (Eventually.of_forall fun α => integral_nonneg (hD0 α)) fun ε hε => ?_
  have hη : 0 < ε / (2 * κ) := by positivity
  refine ⟨fun α => κ * (ε / (2 * κ)) + (∫ ω, I α ω ∂(P α)) / (ε / (2 * κ)),
    κ * (ε / (2 * κ)) + 0 / (ε / (2 * κ)), ?_, (hl.div_const _).const_add _, ?_⟩
  · have : κ * (ε / (2 * κ)) = ε / 2 := by field_simp
    rw [this, zero_div]; linarith
  · filter_upwards [hP, h _ hη, hI] with α h1 h2 h3
    refine (integral_mono_of_nonneg (ae_of_all _ (hD0 α))
      ((integrable_const _).add (h3.div_const _)) h2).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (h3.div_const _), integral_div]
    simp

private theorem meas_st2 {S : Type*} [MeasurableSpace S] {θ : S → ℝ} (hθ : Measurable θ) :
    Measurable fun q : S × ℝ => st (θ q.1) q.2 := by
  have h1 : (fun q : S × ℝ => st (θ q.1) q.2) =
      {q : S × ℝ | θ q.1 ≤ q.2}.indicator fun _ => (1 : ℝ) := by
    funext q
    unfold st
    by_cases h : θ q.1 ≤ q.2 <;> simp [h]
  rw [h1]
  exact measurable_const.indicator (measurableSet_le (hθ.comp measurable_fst) measurable_snd)

private theorem meas_int {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {ν : Measure T}
    [SFinite ν] {f : S → T → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun s => ∫ t, f s t ∂ν :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

private theorem meas_stp {S : Type*} [MeasurableSpace S] {u : S → ℝ → ℝ}
    (hu : Measurable (Function.uncurry u)) : Measurable fun s => stp K (u s) :=
  (meas_int (f := fun s a => 1 - u s a) (show Measurable (Function.uncurry fun s a => 1 - u s a)
    from measurable_const.sub hu)).sub_const 2

private theorem meas_dst {S : Type*} [MeasurableSpace S] {u : S → ℝ → ℝ} {θ : S → ℝ}
    (hu : Measurable (Function.uncurry u)) (hθ : Measurable θ) :
    Measurable fun s => dst K (u s) (θ s) :=
  meas_int (f := fun s a => |u s a - st (θ s) a|) (hu.sub (meas_st2 hθ)).abs

private theorem dst_bd (hK : 0 ≤ K) {u : ℝ → ℝ} (h01 : ∀ a, 0 ≤ u a ∧ u a ≤ 1) (θ : ℝ) :
    0 ≤ dst K u θ ∧ dst K u θ ≤ K + 2 := by
  have hp : ∀ a, |u a - st θ a| ≤ 1 := fun a => by
    have := h01 a
    rcases st_cases θ a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, abs_le] <;> constructor <;> linarith
  refine ⟨integral_nonneg fun a => abs_nonneg _, ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun a => abs_nonneg _) (integrable_const (1 : ℝ))
    (ae_of_all _ hp)).trans (le_of_eq ?_)
  rw [integral_const, nu_real hK, smul_eq_mul, mul_one]

/-- The paths of establishment. -/
private noncomputable def pn (ρ : Fin d → ℝ) (X : ℝ → ℝ≥0 → Ω → Fin d → ℝ) (α : ℝ) (j : Fin d)
    (ω : Ω) (a : ℝ) : ℝ := nn α ρ j (pa X α ω a)

/-- The establishment times. -/
private noncomputable def ta (K : ℝ) (ρ : Fin d → ℝ) (X : ℝ → ℝ≥0 → Ω → Fin d → ℝ) (α : ℝ)
    (ω : Ω) (j : Fin d) : ℝ := stp K (pn ρ X α j ω)

section One

variable {α m : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

private theorem Run.pn_bd (hR : Run c B α m b ρ ℱ P (X α)) (j : Fin d) (ω : Ω) (a : ℝ) :
    0 ≤ pn ρ X α j ω a ∧ pn ρ X α j ω a ≤ 1 := hR.cst.nn_bd hR.hα j _ (hR.mem _ ω)

private theorem Run.px_bd (hR : Run c B α m b ρ ℱ P (X α)) (j : Fin d) (ω : Ω) (a : ℝ) :
    0 ≤ pa X α ω a j ∧ pa X α ω a j ≤ 1 := coord_bd j _ (hR.mem _ ω)

private theorem Run.pn_meas (hR : Run c B α m b ρ ℱ P (X α)) (j : Fin d) :
    Measurable (Function.uncurry (pn ρ X α j)) :=
  pair_meas hR (continuous_nn α ρ j).measurable

private theorem Run.px_meas (hR : Run c B α m b ρ ℱ P (X α)) (j : Fin d) :
    Measurable (Function.uncurry fun ω a => pa X α ω a j) :=
  pair_meas hR (measurable_pi_apply j)

private theorem Run.ta_meas (hR : Run c B α m b ρ ℱ P (X α)) (j : Fin d) :
    Measurable fun ω => ta K ρ X α ω j := meas_stp (hR.pn_meas j)

private theorem Run.ta_bd (hR : Run c B α m b ρ ℱ P (X α)) (hK : 0 ≤ K) (ω : Ω) (j : Fin d) :
    -2 ≤ ta K ρ X α ω j ∧ ta K ρ X α ω j ≤ K :=
  stp_bd hK ((hR.pn_meas j).comp measurable_prodMk_left) (hR.pn_bd j ω)

end One

private theorem bd_int {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ ω, 0 ≤ f ω ∧ f ω ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h ω).1]; exact (h ω).2)

/-- Paths of establishment are close to step functions. -/
private theorem Slow.dn (h : Slow c B b ρ μ ℱ P X) (hK : 0 ≤ K) (j : Fin d) :
    Tendsto (fun α => ∫ ω, dst K (pn ρ X α j ω) (ta K ρ X α ω j) ∂(P α)) atTop (𝓝 0) := by
  set f : ℝ → ℝ × ℝ → Ω → ℝ := fun α p ω => if p.1 < p.2 then
    pn ρ X α j ω p.1 * (1 - pn ρ X α j ω p.2) else 0 with hf
  have hP : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) := h.run.mono fun α hr => hr.prob
  have hfb : ∀ᶠ α in atTop, ∀ p ω, 0 ≤ f α p ω ∧ f α p ω ≤ 1 := by
    filter_upwards [h.run] with α hr p ω
    have h1 := hr.pn_bd j ω p.1
    have h2 := hr.pn_bd j ω p.2
    simp only [hf]
    split_ifs
    · constructor <;> nlinarith
    · simp
  have hfm : ∀ᶠ α in atTop, Measurable (Function.uncurry (f α)) := by
    filter_upwards [h.run] with α hr
    have h1 : Measurable fun q : (ℝ × ℝ) × Ω => pn ρ X α j q.2 q.1.1 := (hr.pn_meas j).comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    have h2 : Measurable fun q : (ℝ × ℝ) × Ω => pn ρ X α j q.2 q.1.2 := (hr.pn_meas j).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst)) (h1.mul (measurable_const.sub h2)) measurable_const
  have h1 := int_time (ν := nu2 K) hP hfm (C := 1) (hfb.mono fun α h2 p ω => by
    rw [abs_of_nonneg (h2 p ω).1]; exact (h2 p ω).2) (ae_of_all _ fun p => by
      by_cases hp : p.1 < p.2
      · simp only [hf, ite_eq_left hp]; exact h.nq j hp.le
      · simp only [hf, ite_eq_right hp, integral_zero]; exact tendsto_const_nhds)
  refine lim_eta (κ := 2) (I := fun α ω => 2 * ∫ p, f α p ω ∂(nu2 K)) two_pos hP
    (fun α ω => integral_nonneg fun a => abs_nonneg _) (fun η hη => ?_) ?_ ?_
  · filter_upwards [h.run] with α hr
    refine ae_of_all _ fun ω => ?_
    have h2 := dst_le (K := K) hK ((hr.pn_meas j).comp measurable_prodMk_left) (hr.pn_bd j ω) hη
    refine h2.trans (le_of_eq ?_)
    rw [mul_add, mul_div_assoc]
    rfl
  · filter_upwards [hP, hfm, hfb] with α h2 h3 h4
    refine Integrable.const_mul ?_ 2
    have h5 : Measurable fun ω => ∫ p, f α p ω ∂(nu2 K) := meas_int (h3.comp measurable_swap)
    refine Integrable.of_bound h5.aestronglyMeasurable ((nu2 K).real Set.univ)
      (ae_of_all _ fun ω => ?_)
    have := norm_integral_le_of_norm_le_const (μ := nu2 K) (f := fun p => f α p ω) (C := 1)
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h4 p ω).1]; exact (h4 p ω).2)
    simpa using this
  · simp only [integral_const_mul]
    simpa using h1.const_mul 2

/-- A path with a delayed response is close to a delayed step function. -/
private theorem Slow.follow (h : Slow c B b ρ μ ℱ P X) (hK : 0 ≤ K) {s : ℝ} (hs0 : 0 ≤ s)
    (hs2 : s ≤ 2) {v w : ℝ → Ω → ℝ → ℝ} {θ : ℝ → Ω → ℝ}
    (hv : ∀ᶠ α in atTop, Measurable (Function.uncurry (v α)))
    (hw : ∀ᶠ α in atTop, Measurable (Function.uncurry (w α)))
    (hv1 : ∀ᶠ α in atTop, ∀ ω a, 0 ≤ v α ω a ∧ v α ω a ≤ 1)
    (hw1 : ∀ᶠ α in atTop, ∀ ω a, 0 ≤ w α ω a ∧ w α ω a ≤ 1)
    (hv0 : ∀ᶠ α in atTop, ∀ᵐ ω ∂(P α), ∀ a ≤ 0, v α ω a = 0)
    (hθ : ∀ᶠ α in atTop, Measurable (θ α))
    (hθ1 : ∀ᶠ α in atTop, ∀ ω, -2 ≤ θ α ω ∧ θ α ω ≤ K)
    (hd : Tendsto (fun α => ∫ ω, dst K (w α ω) (θ α ω) ∂(P α)) atTop (𝓝 0))
    (hl : ∀ p, Tendsto (fun α => ∫ ω, dis s (v α ω) (w α ω) p ∂(P α)) atTop (𝓝 0)) :
    Tendsto (fun α => ∫ ω, dst K (v α ω) (θ α ω + s) ∂(P α)) atTop (𝓝 0) := by
  have hP : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) := h.run.mono fun α hr => hr.prob
  have hm : ∀ᶠ α in atTop, Measurable (Function.uncurry fun (p : ℝ × ℝ) ω =>
      dis s (v α ω) (w α ω) p) := by
    filter_upwards [hv, hw] with α h1 h2
    exact dis_meas h1 h2
  have h1 := int_time (ν := nu2 K) hP hm (C := 2) (by
    filter_upwards [hv1, hw1] with α h2 h3 p ω
    have := dis_bd (s := s) (h2 ω) (h3 ω) p
    rw [abs_of_nonneg this.1]; exact this.2) (ae_of_all _ hl)
  have hi1 : ∀ᶠ α in atTop, Integrable (fun ω => ∫ p, dis s (v α ω) (w α ω) p ∂(nu2 K)) (P α) := by
    filter_upwards [hP, hm, hv1, hw1] with α h2 h3 h4 h5
    have h6 : Measurable fun ω => ∫ p, dis s (v α ω) (w α ω) p ∂(nu2 K) :=
      meas_int (h3.comp measurable_swap)
    refine Integrable.of_bound h6.aestronglyMeasurable (2 * (nu2 K).real Set.univ)
      (ae_of_all _ fun ω => ?_)
    exact norm_integral_le_of_norm_le_const (μ := nu2 K) (f := fun p => dis s (v α ω) (w α ω) p)
      (C := 2) (ae_of_all _ fun p => by
        have := dis_bd (s := s) (h4 ω) (h5 ω) p
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
  have hi2 : ∀ᶠ α in atTop, Integrable (fun ω => (K + 2) * dst K (w α ω) (θ α ω)) (P α) := by
    filter_upwards [hP, hw, hw1, hθ] with α h2 h3 h4 h5
    exact (bd_int (meas_dst h3 h5) fun ω => dst_bd hK (h4 ω) _).const_mul _
  refine lim_eta (κ := 2) (I := fun α ω => ∫ p, dis s (v α ω) (w α ω) p ∂(nu2 K) +
    (K + 2) * dst K (w α ω) (θ α ω)) two_pos hP
    (fun α ω => integral_nonneg fun a => abs_nonneg _) (fun η hη => ?_) ?_ ?_
  · filter_upwards [hv, hw, hv1, hw1, hv0, hθ1] with α h2 h3 h4 h5 h6 h7
    filter_upwards [h6] with ω h8
    exact StructuredSweepFixationWanted.follow hK hs0 hs2 (h2.comp measurable_prodMk_left)
      (h3.comp measurable_prodMk_left) (h4 ω) (h5 ω) h8 (h7 ω).1 (h7 ω).2 hη
  · filter_upwards [hi1, hi2] with α h2 h3 using h2.add h3
  · have h2 := h1.add (hd.const_mul (K + 2))
    rw [mul_zero, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hi1, hi2] with α h3 h4
    rw [integral_add h3 h4, integral_const_mul]

private theorem Slow.pa0' (h : Slow c B b ρ μ ℱ P X) :
    ∀ᶠ α in atTop, ∀ᵐ ω ∂(P α), ∀ a ≤ 0, pa X α ω a = 0 := by
  filter_upwards [h.pa0 le_rfl, ev_tu_lt] with α h1 h2
  filter_upwards [h1] with ω h3 a ha
  rw [pa_nonpos h2.1 ha, h3]

/-- Frequencies jump one time unit after establishment. -/
private theorem Slow.dxs (h : Slow c B b ρ μ ℱ P X) (hK : 0 ≤ K) (j : Fin d) :
    Tendsto (fun α => ∫ ω, dst K (fun a => pa X α ω a j) (ta K ρ X α ω j + 1) ∂(P α)) atTop
      (𝓝 0) :=
  h.follow hK zero_le_one one_le_two (v := fun α ω a => pa X α ω a j)
    (w := fun α ω => pn ρ X α j ω) (θ := fun α ω => ta K ρ X α ω j)
    (h.run.mono fun _ hr => hr.px_meas j) (h.run.mono fun _ hr => hr.pn_meas j)
    (h.run.mono fun _ hr => hr.px_bd j) (h.run.mono fun _ hr => hr.pn_bd j)
    (h.pa0'.mono fun _ h1 => h1.mono fun _ h2 a ha => by simp [h2 a ha])
    (h.run.mono fun _ hr => hr.ta_meas j) (h.run.mono fun _ hr ω => hr.ta_bd hK ω j)
    (h.dn hK j) (h.dx j)

private theorem prod_st {u t : Fin d → ℝ} {M : ℝ} (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1)
    (hM : ∀ j, t j ≤ M) (hM' : ∃ j, t j = M) (a : ℝ) :
    |∏ j, u j - st M a| ≤ ∑ j, |u j - st (t j) a| := by
  have h0 : 0 ≤ ∏ j, u j := Finset.prod_nonneg fun j _ => (hu j).1
  have h1 : ∏ j, u j ≤ 1 := Finset.prod_le_one₀ (fun j _ => (hu j).1) fun j _ => (hu j).2
  rcases st_cases M a with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, abs_of_nonpos (by linarith), neg_sub]
    refine (one_sub_prod_le hu).trans (Finset.sum_le_sum fun j _ => ?_)
    rcases st_cases (t j) a with ⟨h4, -⟩ | ⟨-, h5⟩
    · rw [h4, abs_sub_comm]; exact le_abs_self _
    · linarith [hM j]
  · rw [h2, sub_zero, abs_of_nonneg h0]
    obtain ⟨i, hi⟩ := hM'
    rcases st_cases (t i) a with ⟨-, h5⟩ | ⟨h4, -⟩
    · linarith
    · refine le_trans ?_ (Finset.single_le_sum (f := fun j => |u j - st (t j) a|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i))
      rw [h4, sub_zero, abs_of_nonneg (hu i).1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact mul_le_of_le_one_right (hu i).1
        (Finset.prod_le_one₀ (fun j _ => (hu j).1) fun j _ => (hu j).2)

/-- The last establishment time. -/
private noncomputable def mx (ι : Fin d) (t : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' ⟨ι, Finset.mem_univ ι⟩ t

private theorem mx_spec (ι : Fin d) (t : Fin d → ℝ) : (∀ j, t j ≤ mx ι t) ∧ ∃ j, t j = mx ι t := by
  refine ⟨fun j => Finset.le_sup' t (Finset.mem_univ j), ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) ⟨ι, Finset.mem_univ ι⟩ t
  exact ⟨j, hj.symm⟩

private theorem continuous_mx (ι : Fin d) : Continuous (mx ι) := by
  unfold mx
  exact Continuous.finset_sup'_apply _ fun j _ => continuous_apply j

/-- Fixation happens two time units after the last establishment. -/
private theorem Slow.dfs (h : Slow c B b ρ μ ℱ P X) (hK : 0 ≤ K) (ι : Fin d) :
    Tendsto (fun α => ∫ ω, dst K (fun a => ind {1} (pa X α ω a)) (mx ι (ta K ρ X α ω) + 2) ∂(P α))
      atTop (𝓝 0) := by
  have hd : (0 : Fin d → ℝ) ≠ 1 := fun h => by simpa using congrFun h ι
  have hms : MeasurableSet ({1} : Set (Fin d → ℝ)) := measurableSet_singleton _
  have hwm : ∀ᶠ α in atTop, Measurable (Function.uncurry fun ω a => ∏ j, pn ρ X α j ω a) :=
    h.run.mono fun α hr => Finset.measurable_prod _ fun j _ => hr.pn_meas j
  have hw1 : ∀ᶠ α in atTop, ∀ ω a, 0 ≤ ∏ j, pn ρ X α j ω a ∧ ∏ j, pn ρ X α j ω a ≤ 1 :=
    h.run.mono fun α hr ω a => ⟨Finset.prod_nonneg fun j _ => (hr.pn_bd j ω a).1,
      Finset.prod_le_one₀ (fun j _ => (hr.pn_bd j ω a).1) fun j _ => (hr.pn_bd j ω a).2⟩
  have hθ : ∀ᶠ α in atTop, Measurable fun ω => mx ι (ta K ρ X α ω) := h.run.mono fun α hr =>
    (continuous_mx ι).measurable.comp (measurable_pi_iff.2 fun j => hr.ta_meas j)
  refine h.follow hK zero_le_two le_rfl (v := fun α ω a => ind {1} (pa X α ω a))
    (w := fun α ω a => ∏ j, pn ρ X α j ω a) (θ := fun α ω => mx ι (ta K ρ X α ω))
    (h.run.mono fun α hr => pair_meas hr (measurable_ind hms)) hwm
    (Eventually.of_forall fun α ω a => ind_bounds _ _) hw1
    (h.pa0'.mono fun _ h1 => h1.mono fun _ h2 a ha => by simp [h2 a ha, ind, hd])
    hθ (h.run.mono fun α hr ω => ?_) ?_ (h.df hd ι)
  · obtain ⟨j, hj⟩ := (mx_spec ι (ta K ρ X α ω)).2
    rw [← hj]
    exact hr.ta_bd hK ω j
  · have h1 := tendsto_finsetSum Finset.univ fun j _ => h.dn hK j
    rw [Finset.sum_const_zero] at h1
    refine lim_zero (Eventually.of_forall fun α => integral_nonneg fun ω =>
      integral_nonneg fun a => abs_nonneg _) h1 ?_
    filter_upwards [h.run] with α hr
    have := hr.prob
    have hi : ∀ j ∈ Finset.univ, Integrable (fun ω => dst K (pn ρ X α j ω) (ta K ρ X α ω j))
        (P α) := fun j _ =>
      bd_int (meas_dst (hr.pn_meas j) (hr.ta_meas j)) fun ω => dst_bd hK (hr.pn_bd j ω) _
    rw [← integral_finsetSum _ hi]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun a => abs_nonneg _)
      (integrable_finsetSum _ hi) (ae_of_all _ fun ω => ?_)
    simp only
    unfold dst
    have hi2 : ∀ j ∈ Finset.univ, Integrable (fun a => |pn ρ X α j ω a - st (ta K ρ X α ω j) a|)
        (nu K) := fun j _ => by
      refine int_nu (C := 1) (((hr.pn_meas j).comp measurable_prodMk_left).sub
        (meas_st _)).abs fun a => ?_
      have := hr.pn_bd j ω a
      rw [abs_abs]
      rcases st_cases (ta K ρ X α ω j) a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, abs_le] <;>
        constructor <;> linarith
    refine le_trans ?_ (integral_finsetSum _ hi2).le
    refine integral_mono_of_nonneg (ae_of_all _ fun a => abs_nonneg _)
      (integrable_finsetSum _ hi2) (ae_of_all _ fun a => ?_)
    exact prod_st (fun j => hr.pn_bd j ω a) (mx_spec ι _).1 (mx_spec ι _).2 a

end Averages

section Clocks

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B : ℝ} {μ : ℝ → ℝ} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
  {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ} {ι : Fin d}

/-- The excess of the conditioned drift is negligible after the first instants. -/
private theorem es_unif (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ α in atTop, ∀ r, 1 / 4 * tu α ≤ r →
      Real.log α * Ex (P α) (X α) (fun _ => 1) (es ρ 0 α) r ≤ ε := by
  obtain ⟨α0, h0⟩ := hR.exists
  have hcp := h0.cst.c_pos
  have h1 := lim_log (by norm_num : (0 : ℝ) < 1 / 16) 1
  have h2 := lim_pow (by positivity : 0 < c / 2) 1
  have h3 := h1.add h2
  simp only [pow_one, add_zero] at h3
  filter_upwards [hR, ev_tu_lt, h3.eventually_lt_const hε] with α h h4 h5 r hr
  have hu := tu_pos h4.1
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have h6 := h.estab (l := α) h.hα le_rfl le_rfl hr0 (Wt.one 0)
  have h7 : Real.exp (-(α / 4 * (r - 0))) ≤ Real.exp (-(1 / 16 * Real.log α)) := by
    refine Real.exp_le_exp.2 ?_
    have h8 := mul_le_mul_of_nonneg_left hr (by linarith [h.hα] : 0 ≤ α / 4)
    rw [← mul_tu h4.1]
    linarith
  have h9 : Real.log α ≤ α := by
    have := Real.log_le_sub_one_of_pos h.hα
    linarith
  have h10 : Real.exp (-(α * c / 2)) = Real.exp (-(c / 2 * α)) := by congr 1; ring
  rw [h10] at h6
  have hL : 0 ≤ Real.log α := by linarith [h4.2]
  calc _ ≤ Real.log α * (Real.exp (-(1 / 16 * Real.log α)) + Real.exp (-(c / 2 * α))) :=
        mul_le_mul_of_nonneg_left (h6.trans (add_le_add h7 le_rfl)) hL
    _ ≤ Real.log α * Real.exp (-(1 / 16 * Real.log α)) + α * Real.exp (-(c / 2 * α)) := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le)
    _ ≤ ε := h5.le

/-- The dichotomy, uniformly in time. -/
private theorem dich_unif (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α in atTop, ∀ j, ∀ r, 1 / 2 * tu α ≤ r →
      Ex (P α) (X α) (fun _ => 1) (fun x => qq α ρ j x * (1 - qq α ρ j x)) r ≤ ε := by
  obtain ⟨α0, h0⟩ := hR.exists
  have hcp := h0.cst.c_pos
  obtain ⟨Y, hY0, hY⟩ : ∃ Y : ℝ, 0 ≤ Y ∧ Real.exp (-Y) < ε / 4 := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (by positivity : 0 < ε / 4)
    obtain ⟨Y, h1, h2⟩ := (this.and (eventually_ge_atTop 0)).exists
    exact ⟨Y, h2, h1⟩
  set e := ε / (4 * Real.exp Y * (2 / c)) with he
  have hep : 0 < e := by positivity
  have h1 : Tendsto (fun α : ℝ => Real.exp (-(Real.exp (-Y) / 4 * Real.log α))) atTop (𝓝 0) := by
    simpa using lim_log (by positivity : 0 < Real.exp (-Y) / 4) 0
  have h2 : Tendsto (fun α => Real.exp Y * (2 * (μ α * B))) atTop (𝓝 0) := by
    simpa using (((lim_mu hμ).mul_const B).const_mul 2).const_mul (Real.exp Y)
  filter_upwards [hR, ev_tu_lt, eventually_ge_atTop (Y / c), es_unif hR hep,
    h1.eventually_lt_const (by positivity : 0 < ε / 4),
    h2.eventually_lt_const (by positivity : 0 < ε / 4)] with α h h3 h4 h5 h6 h7 j r hr
  have hu := tu_pos h3.1
  have hYα : Y ≤ α * c := by rwa [div_le_iff₀ hcp] at h4
  have hE0 : ∀ r, 0 ≤ Ex (P α) (X α) (fun _ => 1) (es ρ 0 α) r := fun r =>
    h.ex_nonneg (Wt.one 0) (fun _ _ => (Real.exp_pos _).le) r
  have h8 := h.dich j (e := e) (t0 := 1 / 4 * tu α) (t1 := r) hY0 hYα (by positivity)
    (le_trans (mul_le_mul_of_nonneg_right (by norm_num) hu.le) hr) hep.le fun s hs => by
      have := h5 s hs.1.le
      nlinarith [hE0 s, h3.2]
  refine h8.trans ?_
  have h9 : Real.exp (-(α * Real.exp (-Y) * (r - 1 / 4 * tu α))) ≤
      Real.exp (-(Real.exp (-Y) / 4 * Real.log α)) := by
    refine Real.exp_le_exp.2 ?_
    have h10 : 1 / 4 * tu α ≤ r - 1 / 4 * tu α := by linarith
    have h11 := mul_le_mul_of_nonneg_left h10
      (by have := h.hα; positivity : 0 ≤ α * Real.exp (-Y))
    rw [← mul_tu h3.1]
    linarith
  have h12 : Real.exp Y * (2 / c * e) = ε / 4 := by rw [he]; field_simp
  rw [mul_add, h12]
  linarith

/-- **Comparison in both directions** for killed expectations. -/
private theorem Run.kill_two {α μ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : ℝ≥0 → Ω → Fin d → ℝ} (hR : Run c B α μ b ρ ℱ P X) {f h g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hh : Continuous h) (hg : Continuous g)
    (hh0 : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ h x)
    (hg0 : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ g x)
    {t0 t1 e : ℝ} (ht0 : 0 ≤ t0) (h01 : t0 ≤ t1)
    (hle : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, x ≠ 0 → |gen α μ b ρ f x - h x * f x| ≤ g x)
    (hge : ∀ r ∈ Set.Ioo t0 t1, Ex P X (fun _ => 1) g r ≤ e) :
    |∫ ω, kl h X t0 t1 ω * f (X t1.toNNReal ω) ∂P - Ex P X (fun _ => 1) f t0| ≤ e * (t1 - t0) := by
  have := hR.prob
  obtain ⟨M, -, hM⟩ := cube_bdd hg
  have hZ : Wt ℱ t0 fun _ : Ω => (1 : ℝ) := Wt.one t0
  have hkl : ∀ r ∈ Set.Ioo t0 t1, ∫ ω, 1 * (kl h X t0 r ω * g (X r.toNNReal ω)) ∂P ≤ e := by
    intro r hr
    refine le_trans (integral_mono ?_ ?_ fun ω => ?_) (hge r hr)
    · exact hR.sol.int_kl hh hh0 hr.1.le hZ.sm' (C := 1) hZ.abs_le hg.measurable hM _
    · exact hR.int hZ hg.measurable hM r
    · simp only [one_mul]
      exact mul_le_of_le_one_left (hg0 _ (hR.sol.mem _ ω)) (hR.sol.kl_le_one hh0 hr.1.le ω)
  have h1 := hR.sol.evolve_kill hR.cst hR.hα hR.hμ hR.ne (TF.const hf) hh hh0 ht0 h01 hZ.sm hZ.nn
    (C := 1) hZ.le (K := 0) (e := e) (g := fun _ => g) (fun _ => hg)
    (fun r _ x hx h0 => by
      have := (abs_le.1 (hle x hx h0)).2
      simp only [zero_add, zero_mul]; exact this) hkl
  have h2 := hR.sol.evolve_kill hR.cst hR.hα hR.hμ hR.ne (TF.const hf).neg hh hh0 ht0 h01 hZ.sm
    hZ.nn (C := 1) hZ.le (K := 0) (e := e) (g := fun _ => g) (fun _ => hg)
    (fun r _ x hx h0 => by
      have := (abs_le.1 (hle x hx h0)).1
      rw [gen_neg]
      simp only [neg_zero, zero_add, zero_mul]
      linarith) hkl
  simp only [gronwallBound_K0, one_mul, mul_neg, integral_neg] at h1 h2
  unfold Ex
  simp only [one_mul]
  rw [abs_le]
  constructor <;> linarith

/-- The total rate of the clocks. -/
private noncomputable def rte (α : ℝ) (b : Fin d → Fin d → ℝ) (ρ θ : Fin d → ℝ) (x : Fin d → ℝ) :
    ℝ := ∑ j, θ j * (qq α ρ j x * prs b ρ j x)

private theorem continuous_rte (α : ℝ) (b : Fin d → Fin d → ℝ) (ρ θ : Fin d → ℝ) :
    Continuous (rte α b ρ θ) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((continuous_qq _ _ _).mul (continuous_prs _ _ _))

private theorem fpr_bd (hc : Cst b ρ c B) {α : ℝ} (hα : 0 < α) {θ : Fin d → ℝ} (hθ : ∀ j, 0 ≤ θ j)
    (S : Finset (Fin d)) {x : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    1 ≤ fpr α ρ θ S x ∧ fpr α ρ θ S x ≤ Real.exp (∑ j ∈ S, θ j * nn α ρ j x) := by
  have h1 : ∀ j, 0 ≤ θ j * nn α ρ j x := fun j => mul_nonneg (hθ j) (hc.nn_bd hα j x hx).1
  constructor
  · unfold fpr
    exact Finset.one_le_prod₀ fun j _ => by linarith [h1 j]
  · rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun j _ => by linarith [h1 j]) fun j _ => ?_
    linarith [Real.add_one_le_exp (θ j * nn α ρ j x)]

/-- **Limiting exponential-moment identity for the clocks** (expectation tending to `1`). -/
private theorem lim_clock (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α))
    (hμ : ∀ᶠ α in atTop, μ α = 1 / Real.log α)
    (hL : ∀ᶠ α in atTop, IsFounderLimit α (μ α) b ρ ι (P α) (X α)) {m : Fin d → ℕ}
    (hm0 : m ι = 0) (hm1 : ∀ k, k ≠ ι → 1 ≤ m k)
    (hm : ∀ i k, i ≠ k → 0 < b k i → m k ≤ m i + 1) {K : ℝ} (hK : 1 / 2 ≤ K) {θ : Fin d → ℝ}
    (hθ : ∀ j, 0 ≤ θ j) (hθι : θ ι = 0) :
    Tendsto (fun α => ∫ ω, kl (fun x => α * μ α * rte α b ρ θ x) (X α) (1 / 2 * tu α) (K * tu α) ω *
      fpr α ρ θ Finset.univ (X α (K * tu α).toNNReal ω) ∂(P α)) atTop (𝓝 1) := by
  classical
  obtain ⟨α0, h0⟩ := hR.exists
  have hcp := h0.cst.c_pos
  have hBp := h0.cst.B_pos
  set Θ := ∑ j, θ j with hΘ
  have hΘ0 : 0 ≤ Θ := Finset.sum_nonneg fun j _ => hθ j
  have hθΘ : ∀ j, θ j ≤ Θ := fun j =>
    Finset.single_le_sum (fun j _ => hθ j) (Finset.mem_univ j)
  -- the initial value
  have hinit : Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (fpr α ρ θ Finset.univ)
      (1 / 2 * tu α)) atTop (𝓝 1) := by
    have hμu : ∀ᶠ α in atTop, μ α ≤ 1 * Real.exp (0 * Real.log α) := by
      filter_upwards [hμ, ev_tu_lt] with α h1 h2
      rw [h1, zero_mul, Real.exp_zero, one_mul, div_le_one (by linarith)]
      exact h2.2
    have hn : ∀ j, Tendsto (fun α => θ j * Ex (P α) (X α) (fun _ => 1) (nn α ρ j) (1 / 2 * tu α))
        atTop (𝓝 0) := by
      intro j
      by_cases hj : j = ι
      · rw [hj, hθι]; simp
      obtain ⟨C, hC0, hC⟩ := mean_level hR hL hm0 hm (γ := 0) (C0 := 1) one_pos zero_le_one hμu
        (a := 1 / 2) (by norm_num) j
      have hmj : (1 : ℝ) ≤ m j := by exact_mod_cast hm1 j hj
      have h1 := (lim_log (by linarith : (0 : ℝ) < m j - 1 / 2) (m j)).const_mul (2 * C)
      rw [mul_zero] at h1
      have h2 : Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (nn α ρ j) (1 / 2 * tu α)) atTop
          (𝓝 0) := by
        refine lim_zero ?_ h1 ?_
        · filter_upwards [hR] with α h
          exact h.ex_nonneg (Wt.one 0) (fun x hx => (h.cst.nn_bd h.hα j x hx).1) _
        · filter_upwards [hR, hC] with α h h3
          have hα := h.hα
          have h4 : Ex (P α) (X α) (fun _ => 1) (nn α ρ j) (1 / 2 * tu α) ≤
              2 * α * Ex (P α) (X α) (fun _ => 1) (fun x => x j) (1 / 2 * tu α) := by
            rw [← ex_const_mul]
            refine h.ex_mono (Wt.one 0) (continuous_nn _ _ _)
              (continuous_const.mul (continuous_apply j)) (fun x hx => ?_) _
            have h5 := Real.add_one_le_exp (-(2 * α * ρ j * x j))
            have h6 := h.cst.rho_le_one j
            have h7 : 0 ≤ α * x j := mul_nonneg hα.le (hx.1 j)
            have h8 : nn α ρ j x = 1 - Real.exp (-(2 * α * ρ j * x j)) := rfl
            rw [h8]
            change _ ≤ 2 * α * x j
            have h9 := mul_le_mul_of_nonneg_left h6 h7
            linarith
          refine h4.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_))
          have h9 : Real.exp (-((1 + m j * (1 - 0) - 1 / 2) * Real.log α)) =
              Real.exp (-((m j - 1 / 2) * Real.log α)) * α⁻¹ := by
            nth_rewrite 3 [← Real.exp_log hα]
            rw [← Real.exp_neg, ← Real.exp_add]
            congr 1
            ring
          rw [h9]
          field_simp
      simpa using h2.const_mul (θ j)
    have hs := tendsto_finsetSum Finset.univ fun j _ => hn j
    rw [Finset.sum_const_zero] at hs
    have h2 := (hs.const_mul (Real.exp Θ)).const_add 1
    rw [mul_zero, add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [hR] with α h
      have := h.prob
      have h3 := h.ex_mono (f := fun _ => 1) (Wt.one 0) continuous_const
        (smooth_fpr α ρ θ Finset.univ).continuous
        (fun x hx => (fpr_bd h.cst h.hα hθ Finset.univ hx).1) (1 / 2 * tu α)
      unfold Ex at h3 ⊢
      simpa using h3
    · filter_upwards [hR] with α h
      have := h.prob
      have hcs : Continuous fun x : Fin d → ℝ => ∑ j, θ j * nn α ρ j x :=
        continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_nn _ _ _)
      have hcs2 : Continuous fun x : Fin d → ℝ => Real.exp Θ * ∑ j, θ j * nn α ρ j x :=
        continuous_const.mul hcs
      have h3 := h.ex_mono (g := fun x => 1 + Real.exp Θ * ∑ j, θ j * nn α ρ j x) (Wt.one 0)
        (smooth_fpr α ρ θ Finset.univ).continuous
        (continuous_const.add hcs2)
        (fun x hx => ?_) (1 / 2 * tu α)
      · refine h3.trans (le_of_eq ?_)
        rw [h.ex_add (Wt.one 0) continuous_const hcs2, ex_const_mul]
        congr 1
        · unfold Ex; simp
        · congr 1
          unfold Ex
          simp only [one_mul]
          rw [integral_finsetSum]
          · exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
          · intro j _
            have h4 := h.int (Wt.one 0) (continuous_nn α ρ j).measurable (M := 1)
              (fun x hx => by
                have := h.cst.nn_bd h.hα j x hx
                rw [abs_of_nonneg this.1]; exact this.2) (1 / 2 * tu α)
            simp only [one_mul] at h4
            exact h4.const_mul _
      · refine (fpr_bd h.cst h.hα hθ Finset.univ hx).2.trans ?_
        set s := ∑ j, θ j * nn α ρ j x with hs'
        have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ =>
          mul_nonneg (hθ j) (h.cst.nn_bd h.hα j x hx).1
        have hs1 : s ≤ Θ := Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_right (hθ j) (h.cst.nn_bd h.hα j x hx).2
        have h4 := Real.add_one_le_exp (-s)
        have h5 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
        have h6 := Real.exp_le_exp.2 hs1
        have h7 := Real.exp_pos s
        change Real.exp s ≤ 1 + Real.exp Θ * s
        nlinarith
  -- the error of the martingale
  set D := Real.exp Θ * (d * (Θ * (2 / c + B + Θ * (2 * B)))) * K with hD
  have hD0 : 0 ≤ D := by positivity
  have hdiff : Tendsto (fun α => ∫ ω, kl (fun x => α * μ α * rte α b ρ θ x) (X α) (1 / 2 * tu α)
      (K * tu α) ω * fpr α ρ θ Finset.univ (X α (K * tu α).toNNReal ω) ∂(P α) -
        Ex (P α) (X α) (fun _ => 1) (fpr α ρ θ Finset.univ) (1 / 2 * tu α)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set η := ε / (2 * (D + 1)) with hη
    have hηp : 0 < η := by positivity
    filter_upwards [hR, hμ, ev_tu_lt, es_unif hR hηp, dich_unif hR hμ hηp,
      lim_tu.eventually_lt_const hηp] with α h h1 h2 h3 h4 h5
    have hα := h.hα
    have hc := h.cst
    have hu := tu_pos h2.1
    have hLp : 0 < Real.log α := by linarith [h2.2]
    have hαμ : α * μ α = 1 / tu α := by rw [h1]; unfold tu; field_simp
    have hαu : α = Real.log α / tu α := by unfold tu; field_simp
    have hμ1 : μ α ≤ 1 := by rw [h1, div_le_one hLp]; exact h2.2
    rw [Real.dist_eq, sub_zero]
    set g : (Fin d → ℝ) → ℝ := fun x => ∑ j, Real.exp Θ * (Θ * ((2 * α / c * es ρ 0 α x + μ α * B) +
      α * μ α * (Θ * (2 * B)) * (qq α ρ j x * (1 - qq α ρ j x)))) with hg
    have hgc1 : ∀ j, Continuous fun x : Fin d → ℝ => qq α ρ j x * (1 - qq α ρ j x) := fun j =>
      (continuous_qq _ _ _).mul (continuous_const.sub (continuous_qq _ _ _))
    have hgc : Continuous g := continuous_finsetSum _ fun j _ => continuous_const.mul
      (continuous_const.mul (((continuous_const.mul (continuous_es ρ 0 α)).add
        continuous_const).add (continuous_const.mul (hgc1 j))))
    have hαμ0 : 0 ≤ α * μ α := mul_nonneg hα.le h.hμ
    have hqn : ∀ j, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ qq α ρ j x * (1 - qq α ρ j x) :=
      fun j x hx => mul_nonneg (hc.qq_bd hα j x hx).1 (by linarith [(hc.qq_bd hα j x hx).2])
    have hes0 : ∀ x : Fin d → ℝ, 0 ≤ es ρ 0 α x := fun x => (Real.exp_pos _).le
    have hterm0 : ∀ j, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, 0 ≤ (2 * α / c * es ρ 0 α x + μ α * B) +
        α * μ α * (Θ * (2 * B)) * (qq α ρ j x * (1 - qq α ρ j x)) := fun j x hx => by
      have h6 := hqn j x hx
      have h7 := hes0 x
      have h8 := h.hμ
      positivity
    have hkey := h.kill_two (f := fpr α ρ θ Finset.univ)
      (h := fun x => α * μ α * rte α b ρ θ x) (g := g) (t0 := 1 / 2 * tu α) (t1 := K * tu α)
      (e := D / K * η / tu α) (smooth_fpr α ρ θ Finset.univ)
      (continuous_const.mul (continuous_rte _ _ _ _)) hgc
      (fun x hx => mul_nonneg hαμ0 (Finset.sum_nonneg fun j _ => mul_nonneg (hθ j)
        (mul_nonneg (hc.qq_bd hα j x hx).1 (hc.prs_bd j hx).1)))
      (fun x hx => Finset.sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le
        (mul_nonneg hΘ0 (hterm0 j x hx))) (by positivity)
      (mul_le_mul_of_nonneg_right hK hu.le) (fun x hx hx0 => ?_) (fun r hr => ?_)
    · refine hkey.trans_lt ?_
      have hKp : 0 < K := by linarith
      have h6 : D / K * η / tu α * (K * tu α - 1 / 2 * tu α) = D * η * ((K - 1 / 2) / K) := by
        field_simp
      rw [h6]
      have h7 : (K - 1 / 2) / K ≤ 1 := by rw [div_le_one hKp]; linarith
      have h8 : D * η * ((K - 1 / 2) / K) ≤ D * η := mul_le_of_le_one_right (by positivity) h7
      have h9 : D * η ≤ ε / 2 := by
        rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    · rw [gen_fpr]
      unfold rte
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have hsplit : fpr α ρ θ Finset.univ x =
          (1 + θ j * nn α ρ j x) * fpr α ρ θ (Finset.univ.erase j) x := by
        unfold fpr
        exact (Finset.mul_prod_erase _ (fun i => 1 + θ i * nn α ρ i x) (Finset.mem_univ j)).symm
      set F := fpr α ρ θ (Finset.univ.erase j) x with hF
      have hF1 := fpr_bd hc hα hθ (Finset.univ.erase j) hx
      rw [← hF] at hF1
      have hF2 : F ≤ Real.exp Θ := by
        refine hF1.2.trans (Real.exp_le_exp.2 ?_)
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ =>
          mul_nonneg (hθ i) (hc.nn_bd hα i x hx).1).trans ?_
        exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hθ i) (hc.nn_bd hα i x hx).2
      have h6 := hc.gen_nn hα h.hμ j hx hx0
      have h7 := hc.prs_bd j hx
      have h8 := hqn j x hx
      have h9 : F * (θ j * gen α (μ α) b ρ (nn α ρ j) x) - α * μ α * (θ j * (qq α ρ j x *
          prs b ρ j x)) * fpr α ρ θ Finset.univ x = F * (θ j * ((gen α (μ α) b ρ (nn α ρ j) x -
            α * μ α * (qq α ρ j x * prs b ρ j x)) - α * μ α * (θ j * prs b ρ j x) *
              (qq α ρ j x * (1 - qq α ρ j x)))) := by
        rw [hsplit]
        unfold nn
        ring
      rw [h9, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ F), abs_of_nonneg (hθ j)]
      refine mul_le_mul hF2 (mul_le_mul (hθΘ j) ?_ (abs_nonneg _) hΘ0)
        (mul_nonneg (hθ j) (abs_nonneg _)) (Real.exp_pos _).le
      refine (abs_sub _ _).trans (add_le_add h6 ?_)
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hαμ0 (mul_nonneg (hθ j) h7.1)) h8)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul (hθΘ j) h7.2 h7.1 hΘ0) hαμ0) h8
    · have hr1 : 1 / 4 * tu α ≤ r :=
        le_trans (mul_le_mul_of_nonneg_right (by norm_num) hu.le) hr.1.le
      have h6 := h3 r hr1
      have hW : Wt (ℱ α) 0 fun _ : Ω => (1 : ℝ) := Wt.one 0
      have hbd : ∀ j, Ex (P α) (X α) (fun _ => 1) (fun x => Real.exp Θ * (Θ * ((2 * α / c *
          es ρ 0 α x + μ α * B) + α * μ α * (Θ * (2 * B)) * (qq α ρ j x * (1 - qq α ρ j x))))) r ≤
            Real.exp Θ * (Θ * (2 / c + B + Θ * (2 * B))) * η / tu α := by
        intro j
        have hc1 : Continuous fun x : Fin d → ℝ => 2 * α / c * es ρ 0 α x :=
          continuous_const.mul (continuous_es ρ 0 α)
        have hc2 : Continuous fun x : Fin d → ℝ => 2 * α / c * es ρ 0 α x + μ α * B :=
          hc1.add continuous_const
        have hc3 : Continuous fun x : Fin d → ℝ =>
            α * μ α * (Θ * (2 * B)) * (qq α ρ j x * (1 - qq α ρ j x)) :=
          continuous_const.mul (hgc1 j)
        rw [ex_const_mul, ex_const_mul, h.ex_add hW hc2 hc3, h.ex_add hW hc1 continuous_const,
          ex_const_mul _ (2 * α / c) (es ρ 0 α), ex_const_mul _ (α * μ α * (Θ * (2 * B)))
            (fun x => qq α ρ j x * (1 - qq α ρ j x))]
        have h7 := h4 j r hr.1.le
        have h8 : Ex (P α) (X α) (fun _ => 1) (fun _ => μ α * B) r ≤ μ α * B :=
          h.ex_le_const' hW continuous_const (mul_nonneg h.hμ hBp.le) (fun _ _ => le_rfl) r
        have h9 : 2 * α / c * Ex (P α) (X α) (fun _ => 1) (es ρ 0 α) r ≤ 2 / c * η / tu α := by
          have : 2 * α / c * Ex (P α) (X α) (fun _ => 1) (es ρ 0 α) r =
              2 / c * (Real.log α * Ex (P α) (X α) (fun _ => 1) (es ρ 0 α) r) / tu α := by
            nth_rewrite 1 [hαu]
            field_simp
          rw [this]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by positivity)) hu.le
        have h10 : μ α * B ≤ B * η / tu α := by
          rw [le_div_iff₀ hu]
          have h11 : μ α * tu α ≤ 1 * η := mul_le_mul hμ1 h5.le hu.le zero_le_one
          nlinarith
        have h12 : α * μ α * (Θ * (2 * B)) * Ex (P α) (X α) (fun _ => 1)
            (fun x => qq α ρ j x * (1 - qq α ρ j x)) r ≤ Θ * (2 * B) * η / tu α := by
          rw [hαμ]
          have := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 1 / tu α * (Θ * (2 * B)))
          refine this.trans (le_of_eq ?_)
          ring
        have h13 := add_le_add (add_le_add h9 (h8.trans h10)) h12
        have h14 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h13 hΘ0)
          (Real.exp_pos Θ).le
        refine h14.trans (le_of_eq ?_)
        ring
      have hsum : Ex (P α) (X α) (fun _ => 1) g r = ∑ j, Ex (P α) (X α) (fun _ => 1)
          (fun x => Real.exp Θ * (Θ * ((2 * α / c * es ρ 0 α x + μ α * B) + α * μ α *
            (Θ * (2 * B)) * (qq α ρ j x * (1 - qq α ρ j x))))) r := by
        have := h.prob
        unfold Ex
        rw [hg]
        simp only [one_mul]
        refine integral_finsetSum _ fun j _ => ?_
        have hcj : Continuous fun x : Fin d → ℝ => Real.exp Θ * (Θ * ((2 * α / c * es ρ 0 α x +
            μ α * B) + α * μ α * (Θ * (2 * B)) * (qq α ρ j x * (1 - qq α ρ j x)))) :=
          continuous_const.mul (continuous_const.mul (((continuous_const.mul
            (continuous_es ρ 0 α)).add continuous_const).add (continuous_const.mul (hgc1 j))))
        have h7 := h.sol.int hW.sm' (C := 1) hW.abs_le hcj r.toNNReal
        simpa only [one_mul] using h7
      rw [hsum]
      refine (Finset.sum_le_sum fun j _ => hbd j).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD]
      have hKp : 0 < K := by linarith
      field_simp
  have := hdiff.add hinit
  simpa using this

end Clocks

section Scalars

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B : ℝ} {μ : ℝ → ℝ} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
  {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ} {ι : Fin d} {K : ℝ}

private theorem int_01 {u : ℝ → ℝ} (hu : Measurable u) (h01 : ∀ a, 0 ≤ u a ∧ u a ≤ 1) :
    Integrable u (nu K) :=
  int_nu hu (C := 1) fun a => by rw [abs_of_nonneg (h01 a).1]; exact (h01 a).2

private theorem int_st (θ : ℝ) : Integrable (st θ) (nu K) :=
  int_nu (meas_st θ) (C := 1) (st_abs θ)

private theorem st_01 (θ a : ℝ) : 0 ≤ st θ a ∧ st θ a ≤ 1 := by
  rcases st_cases θ a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num

private theorem int_st_min (hK : 0 ≤ K) {θ : ℝ} (h0 : -2 ≤ θ) :
    ∫ a, (1 - st θ a) ∂(nu K) = min θ K + 2 := by
  rcases le_or_gt θ K with h | h
  · rw [min_eq_left h]; exact int_step hK h0 h
  · rw [min_eq_right h.le]
    have h1 : ∀ᵐ a ∂(nu K), 1 - st θ a = 1 := by
      unfold nu
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun a ha => ?_)
      rcases st_cases θ a with ⟨-, h2⟩ | ⟨h2, -⟩
      · linarith [ha.2]
      · rw [h2, sub_zero]
    rw [integral_congr_ae h1, integral_const, nu_real hK, smul_eq_mul, mul_one]

private theorem stp_sub (hK : 0 ≤ K) {u : ℝ → ℝ} (hu : Measurable u)
    (h01 : ∀ a, 0 ≤ u a ∧ u a ≤ 1) {θ : ℝ} (h0 : -2 ≤ θ) :
    |stp K u - min θ K| ≤ dst K u θ := by
  have h1 : stp K u - min θ K = ∫ a, (st θ a - u a) ∂(nu K) := by
    have h2 := int_st_min hK h0
    have hi1 : Integrable (fun a => 1 - u a) (nu K) := (integrable_const _).sub (int_01 hu h01)
    have hi2 : Integrable (fun a => 1 - st θ a) (nu K) := (integrable_const _).sub (int_st θ)
    have h3 : ∫ a, (st θ a - u a) ∂(nu K) = ∫ a, ((1 - u a) - (1 - st θ a)) ∂(nu K) :=
      integral_congr_ae (ae_of_all _ fun a => by simp only; ring)
    rw [h3, integral_sub hi1 hi2, h2]
    unfold stp
    ring
  rw [h1]
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  exact integral_congr_ae (ae_of_all _ fun a => abs_sub_comm _ _)

private theorem prod_sub_le (_hK : 0 ≤ K) {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu1 : ∀ a, 0 ≤ u a ∧ u a ≤ 1) (hv1 : ∀ a, 0 ≤ v a ∧ v a ≤ 1) {θ θ' : ℝ} (h1 : θ ≤ K)
    (h2 : -1 ≤ θ') :
    |∫ a, (1 - u a) * v a ∂(nu K) - max (θ - θ') 0| ≤ dst K u θ + dst K v θ' := by
  have h3 : ∫ a, (1 - st θ a) * st θ' a ∂(nu K) = max (θ - θ') 0 := by
    have h4 : (fun a => (1 - st θ a) * st θ' a) = (Set.Ico θ' θ).indicator fun _ => (1 : ℝ) := by
      funext a
      by_cases h : a ∈ Set.Ico θ' θ
      · rw [Set.indicator_of_mem h]
        simp [st, not_le.2 h.2, h.1]
      · rw [Set.indicator_of_notMem h]
        rcases st_cases θ a with ⟨h5, -⟩ | ⟨h5, h6⟩
        · rw [h5]; ring
        · rcases st_cases θ' a with ⟨-, h7⟩ | ⟨h7, -⟩
          · exact absurd ⟨h7, h6⟩ h
          · rw [h7, mul_zero]
    rw [h4, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one]
    unfold nu
    rw [measureReal_restrict_apply measurableSet_Ico]
    have h5 : Set.Ico θ' θ ∩ Set.Ioc (-2) K = Set.Ico θ' θ :=
      Set.inter_eq_left.2 fun y hy => ⟨by linarith [hy.1], hy.2.le.trans h1⟩
    rw [h5, Real.volume_real_Ico]
  have hb : ∀ {x y : ℝ}, 0 ≤ x ∧ x ≤ 1 → 0 ≤ y ∧ y ≤ 1 → 0 ≤ (1 - x) * y ∧ (1 - x) * y ≤ 1 :=
    fun hx hy => by constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hi1 : Integrable (fun a => (1 - u a) * v a) (nu K) :=
    int_01 ((measurable_const.sub hu).mul hv) fun a => hb (hu1 a) (hv1 a)
  have hi2 : Integrable (fun a => (1 - st θ a) * st θ' a) (nu K) :=
    int_01 ((measurable_const.sub (meas_st θ)).mul (meas_st θ')) fun a => hb (st_01 _ _) (st_01 _ _)
  rw [← h3, ← integral_sub hi1 hi2]
  refine abs_integral_le_integral_abs.trans ?_
  have hi3 : Integrable (fun a => |u a - st θ a|) (nu K) := ((int_01 hu hu1).sub (int_st θ)).abs
  have hi4 : Integrable (fun a => |v a - st θ' a|) (nu K) := ((int_01 hv hv1).sub (int_st θ')).abs
  refine le_trans (integral_mono (hi1.sub hi2).abs (hi3.add hi4) fun a => ?_)
    (integral_add hi3 hi4).le
  simp only [Pi.add_apply]
  have h6 : (1 - u a) * v a - (1 - st θ a) * st θ' a =
      -((u a - st θ a) * v a) + (1 - st θ a) * (v a - st θ' a) := by ring
  change |(1 - u a) * v a - (1 - st θ a) * st θ' a| ≤ _
  rw [h6]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_mul, abs_of_nonneg (hv1 a).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hv1 a).2
  · rw [abs_mul, abs_of_nonneg (by linarith [(st_01 θ a).2] : 0 ≤ 1 - st θ a)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(st_01 θ a).1])

/-- The founder colony is established at once. -/
private theorem Slow.rel_iota (h : Slow c B b ρ μ ℱ P X) (hK : 0 ≤ K)
    (hq : ∀ a, 0 < a → Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (qq α ρ ι) (a * tu α)) atTop
      (𝓝 0)) : Tendsto (fun α => ∫ ω, |ta K ρ X α ω ι| ∂(P α)) atTop (𝓝 0) := by
  have hP : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) := h.run.mono fun α hr => hr.prob
  set f : ℝ → ℝ → Ω → ℝ := fun α a ω => |pn ρ X α ι ω a - st 0 a| with hf
  have hfm : ∀ᶠ α in atTop, Measurable (Function.uncurry (f α)) := by
    filter_upwards [h.run] with α hr
    exact (((hr.pn_meas ι).comp measurable_swap).sub
      (meas_st2 (S := Ω) (measurable_const (a := (0 : ℝ))) |>.comp measurable_swap)).abs
  have hf1 : ∀ᶠ α in atTop, ∀ a ω, |f α a ω| ≤ 1 := by
    filter_upwards [h.run] with α hr a ω
    have h1 := hr.pn_bd ι ω a
    have h2 := st_01 0 a
    rw [hf, abs_abs, abs_le]
    constructor <;> linarith
  have hne : ∀ᵐ a ∂(nu K), a ≠ 0 := by
    unfold nu
    exact compl_mem_ae_iff.2 (measure_singleton _)
  have h1 := int_time (ν := nu K) hP hfm (C := 1) hf1 (hne.mono fun a ha0 => by
    rcases le_or_gt a 0 with ha | ha
    · refine lim_ae ((h.pa0 ha).mono fun α h1 => h1.mono fun ω h2 => ?_)
      have : st 0 a = 0 := by
        rcases st_cases 0 a with ⟨-, h3⟩ | ⟨h3, -⟩
        · exact absurd (le_antisymm ha h3) ha0
        · exact h3
      simp only [hf, pn, h2, nn_zero, this, sub_zero, abs_zero]
    · refine (hq a ha).congr' ?_
      filter_upwards [h.run] with α hr
      unfold Ex
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have h2 : st 0 a = 1 := by
        rcases st_cases 0 a with ⟨h3, -⟩ | ⟨-, h3⟩
        · exact h3
        · linarith
      have h3 := (hr.pn_bd ι ω a).2
      simp only [hf, h2, one_mul]
      rw [abs_of_nonpos (by linarith)]
      unfold pn nn pa
      ring)
  refine lim_zero (Eventually.of_forall fun α => integral_nonneg fun ω => abs_nonneg _) h1 ?_
  filter_upwards [h.run, hfm, hf1] with α hr h2 h3
  have := hr.prob
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) ?_ (ae_of_all _ fun ω => ?_)
  · exact bd_int (meas_dst (hr.pn_meas ι) (measurable_const (a := (0 : ℝ)))) fun ω =>
      dst_bd hK (hr.pn_bd ι ω) _
  · have h4 := stp_sub hK ((hr.pn_meas ι).comp measurable_prodMk_left) (hr.pn_bd ι ω)
      (by norm_num : (-2 : ℝ) ≤ 0)
    rw [min_eq_left hK, sub_zero] at h4
    exact h4

/-- Establishment times are nonnegative. -/
private theorem Slow.ta_nonneg (h : Slow c B b ρ μ ℱ P X) (hK : 0 ≤ K) :
    ∀ᶠ α in atTop, ∀ᵐ ω ∂(P α), ∀ j, 0 ≤ ta K ρ X α ω j := by
  filter_upwards [h.run, h.pa0'] with α hr h1
  filter_upwards [h1] with ω h2 j
  have h3 := int_st_min hK (θ := 0) (by norm_num)
  rw [min_eq_left hK] at h3
  have hpm : Measurable fun a => pn ρ X α j ω a :=
    (hr.pn_meas j).comp (measurable_prodMk_left (x := ω))
  have h4 : ∫ a, (1 - st 0 a) ∂(nu K) ≤ ∫ a, (1 - pn ρ X α j ω a) ∂(nu K) := by
    refine integral_mono ((integrable_const _).sub (int_st 0))
      ((integrable_const _).sub (int_01 hpm (hr.pn_bd j ω))) fun a => ?_
    simp only
    have h5 := hr.pn_bd j ω a
    rcases st_cases 0 a with ⟨h6, -⟩ | ⟨h6, h7⟩
    · rw [h6]; linarith [h5.2]
    · have : pn ρ X α j ω a = 0 := by unfold pn; rw [h2 a h7.le, nn_zero]
      rw [h6, this]
  unfold ta stp
  linarith

/-- A colony unestablished at horizon `K` has recorded establishment time approaching `K`. -/
private theorem Slow.rel_last (h : Slow c B b ρ μ ℱ P X) (hK : 0 ≤ K) (j : Fin d) :
    Tendsto (fun α => ∫ ω, |(1 - pn ρ X α j ω K) * (K - ta K ρ X α ω j)| ∂(P α)) atTop (𝓝 0) := by
  have hP : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) := h.run.mono fun α hr => hr.prob
  set f : ℝ → ℝ → Ω → ℝ := fun α a ω => pn ρ X α j ω (min a K) * (1 - pn ρ X α j ω K) with hf
  have hfb : ∀ᶠ α in atTop, ∀ a ω, 0 ≤ f α a ω ∧ f α a ω ≤ 1 := by
    filter_upwards [h.run] with α hr a ω
    have h1 := hr.pn_bd j ω (min a K)
    have h2 := hr.pn_bd j ω K
    simp only [hf]
    constructor <;> nlinarith
  have h1 := int_time (ν := nu K) (f := f) hP (h.run.mono fun α hr =>
    ((hr.pn_meas j).comp (measurable_snd.prodMk (measurable_fst.min measurable_const))).mul
      (measurable_const.sub ((hr.pn_meas j).comp (measurable_snd.prodMk measurable_const))))
    (C := 1) (hfb.mono fun α h2 a ω => by rw [abs_of_nonneg (h2 a ω).1]; exact (h2 a ω).2)
    (ae_of_all _ fun a => h.nq j (min_le_right a K))
  refine h1.congr' ?_
  filter_upwards [h.run] with α hr
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hpm : Measurable fun a => pn ρ X α j ω a :=
    (hr.pn_meas j).comp (measurable_prodMk_left (x := ω))
  have h2 : ∫ a, f α a ω ∂(nu K) = ∫ a, pn ρ X α j ω a * (1 - pn ρ X α j ω K) ∂(nu K) := by
    unfold nu
    refine setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
    simp only [hf, min_eq_left ha.2]
  have h3 : K - ta K ρ X α ω j = ∫ a, pn ρ X α j ω a ∂(nu K) := by
    unfold ta stp
    rw [integral_sub (integrable_const _) (int_01 hpm (hr.pn_bd j ω)), integral_const,
      nu_real hK, smul_eq_mul]
    ring
  have h4 := hr.pn_bd j ω K
  have h5 : 0 ≤ ∫ a, pn ρ X α j ω a ∂(nu K) := integral_nonneg fun a => (hr.pn_bd j ω a).1
  simp only
  rw [h2, integral_mul_const, h3, abs_of_nonneg (mul_nonneg (by linarith) h5), mul_comm]

/-- The accumulated infection pressure. -/
private noncomputable def hh (K : ℝ) (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ)
    (X : ℝ → ℝ≥0 → Ω → Fin d → ℝ) (α : ℝ) (ω : Ω) (j : Fin d) : ℝ :=
  ∫ a in Set.Ioc (1 / 2) K, qq α ρ j (pa X α ω a) * prs b ρ j (pa X α ω a)

/-- No colony is populated in the first half time unit. -/
private theorem Slow.early (h : Slow c B b ρ μ ℱ P X) (k : Fin d) :
    Tendsto (fun α => ∫ ω, ∫ a, pa X α ω a k ∂(nu (1 / 2)) ∂(P α)) atTop (𝓝 0) := by
  have hP : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) := h.run.mono fun α hr => hr.prob
  set f : ℝ → ℝ → Ω → ℝ := fun α a ω => pa X α ω (min a (1 / 2)) k with hf
  have h1 := int_time (ν := nu (1 / 2)) (f := f) hP (h.run.mono fun α hr => (hr.px_meas k).comp
    (measurable_snd.prodMk (measurable_fst.min measurable_const))) (C := 1)
    (h.run.mono fun α hr a ω => by
      have := hr.px_bd k ω (min a (1 / 2))
      rw [hf, abs_of_nonneg this.1]; exact this.2) (ae_of_all _ fun a => by
        rcases le_or_gt (min a (1 / 2)) 0 with ha | ha
        · refine lim_ae ((h.pa0 ha).mono fun α h1 => h1.mono fun ω h2 => ?_)
          simp only [hf, h2, Pi.zero_apply]
        · refine (lim_qx h.run h.mu k le_rfl ha.le
            (by have := min_le_right a (1 / 2); linarith)).congr' ?_
          filter_upwards [h.pa0 le_rfl] with α h2
          rw [ex_pair]
          refine integral_congr_ae (h2.mono fun ω h3 => ?_)
          simp only [hf]
          rw [h3]
          simp [qq, e1])
  refine h1.congr fun α => integral_congr_ae (ae_of_all _ fun ω => ?_)
  unfold nu
  refine setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
  simp only [hf, min_eq_left ha.2]

/-- **The accumulated pressure is the hazard of the epidemic at the establishment time.** -/
private theorem Slow.rel_haz (h : Slow c B b ρ μ ℱ P X) (hK : 1 / 2 ≤ K) (j : Fin d) :
    Tendsto (fun α => ∫ ω, |hh K b ρ X α ω j -
      hz (forwardRate b ρ) ρ (ta K ρ X α ω) j (ta K ρ X α ω j)| ∂(P α)) atTop (𝓝 0) := by
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨α0, h0⟩ := h.run.exists
  have hc := h0.cst
  set w : Fin d → ℝ := fun k => 2 * ρ j * b j k with hw
  have hw0 : ∀ k ∈ Finset.univ.erase j, 0 ≤ w k := fun k hk => by
    have h1 := hc.rho_pos j
    have h2 := hc.nonneg j k (Finset.ne_of_mem_erase hk).symm
    simp only [hw]; positivity
  set I : ℝ → Fin d → Ω → ℝ := fun α k ω => dst K (pn ρ X α j ω) (ta K ρ X α ω j) +
    dst K (fun a => pa X α ω a k) (ta K ρ X α ω k + 1) + ∫ a, pa X α ω a k ∂(nu (1 / 2)) with hI
  have hi1 : ∀ᶠ α in atTop, Integrable (fun ω => dst K (pn ρ X α j ω) (ta K ρ X α ω j)) (P α) :=
    h.run.mono fun α hr => by
      have := hr.prob
      exact bd_int (meas_dst (hr.pn_meas j) (hr.ta_meas j)) fun ω => dst_bd hK0 (hr.pn_bd j ω) _
  have hi2 : ∀ k, ∀ᶠ α in atTop, Integrable (fun ω => dst K (fun a => pa X α ω a k)
      (ta K ρ X α ω k + 1)) (P α) := fun k => h.run.mono fun α hr => by
    have := hr.prob
    exact bd_int (meas_dst (hr.px_meas k) ((hr.ta_meas k).add_const 1)) fun ω =>
      dst_bd hK0 (hr.px_bd k ω) _
  have hi3 : ∀ k, ∀ᶠ α in atTop, Integrable (fun ω => ∫ a, pa X α ω a k ∂(nu (1 / 2))) (P α) :=
    fun k => h.run.mono fun α hr => by
      have := hr.prob
      refine bd_int (meas_int (hr.px_meas k)) (C := (nu (1 / 2)).real Set.univ) fun ω =>
        ⟨integral_nonneg fun a => (hr.px_bd k ω a).1, ?_⟩
      refine (integral_mono_of_nonneg (ae_of_all _ fun a => (hr.px_bd k ω a).1)
        (integrable_const (1 : ℝ)) (ae_of_all _ fun a => (hr.px_bd k ω a).2)).trans ?_
      simp
  have hIi : ∀ k, ∀ᶠ α in atTop, Integrable (I α k) (P α) := fun k => by
    filter_upwards [hi1, hi2 k, hi3 k] with α h1 h2 h3 using (h1.add h2).add h3
  have hIl : ∀ k, Tendsto (fun α => ∫ ω, I α k ω ∂(P α)) atTop (𝓝 0) := fun k => by
    have h1 := ((h.dn hK0 j).add (h.dxs hK0 k)).add (h.early k)
    simp only [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hi1, hi2 k, hi3 k] with α h2 h3 h4
    have h5 : Integrable (fun ω => dst K (pn ρ X α j ω) (ta K ρ X α ω j) +
      dst K (fun a => pa X α ω a k) (ta K ρ X α ω k + 1)) (P α) := h2.add h3
    simp only [hI]
    rw [integral_add h5 h4, integral_add h2 h3]
  have hsum := tendsto_finsetSum (Finset.univ.erase j) fun k _ => (hIl k).const_mul (w k)
  simp only [mul_zero, Finset.sum_const_zero] at hsum
  refine lim_zero (Eventually.of_forall fun α => integral_nonneg fun ω => abs_nonneg _) hsum ?_
  filter_upwards [h.run, eventually_all.2 hIi] with α hr h1
  have := hr.prob
  have hi : ∀ k ∈ Finset.univ.erase j, Integrable (fun ω => w k * I α k ω) (P α) :=
    fun k _ => (h1 k).const_mul _
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ hi]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) (integrable_finsetSum _ hi)
    (ae_of_all _ fun ω => ?_)
  simp only
  set u := pn ρ X α j ω with hu
  have hum : Measurable u := (hr.pn_meas j).comp measurable_prodMk_left
  have hu1 := hr.pn_bd j ω
  have hvm : ∀ k, Measurable fun a => pa X α ω a k := fun k =>
    (hr.px_meas k).comp measurable_prodMk_left
  have hv1 := fun k => hr.px_bd k ω
  have hb1 : ∀ k a, 0 ≤ (1 - u a) * pa X α ω a k ∧ (1 - u a) * pa X α ω a k ≤ 1 := fun k a => by
    have h2 := hu1 a
    have h3 := hv1 k a
    constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]
  have huvi : ∀ k K', Integrable (fun a => (1 - u a) * pa X α ω a k) (nu K') := fun k K' =>
    int_01 ((measurable_const.sub hum).mul (hvm k)) (hb1 k)
  have hsub : Set.Ioc (1 / 2 : ℝ) K ⊆ Set.Ioc (-2) K := Set.Ioc_subset_Ioc_left (by norm_num)
  have hhh : hh K b ρ X α ω j = ∑ k ∈ Finset.univ.erase j,
      w k * ∫ a in Set.Ioc (1 / 2) K, (1 - u a) * pa X α ω a k := by
    unfold hh
    simp only [← integral_const_mul]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only [hu, pn, nn, sub_sub_cancel, prs, hw]
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · intro k _
      exact ((huvi k K).mono_measure (Measure.restrict_mono hsub le_rfl)).const_mul _
  have hhz : hz (forwardRate b ρ) ρ (ta K ρ X α ω) j (ta K ρ X α ω j) =
      ∑ k ∈ Finset.univ.erase j, w k * max (ta K ρ X α ω j - (ta K ρ X α ω k + 1)) 0 := by
    unfold hz
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 := rho_mul_forwardRate (b := b) (ρ := ρ) (i := k) (hc.rho_pos k).ne' j
    have h3 : 2 * ρ k * forwardRate b ρ k j = w k := by
      simp only [hw]
      linear_combination 2 * h2
    rw [h3]
    congr 2
    ring
  rw [hhh, hhz, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 k hk)]
  refine mul_le_mul_of_nonneg_left ?_ (hw0 k hk)
  have h2 := prod_sub_le hK0 hum (hvm k) hu1 (hv1 k) (θ := ta K ρ X α ω j)
    (θ' := ta K ρ X α ω k + 1) (hr.ta_bd hK0 ω j).2 (by linarith [(hr.ta_bd (K := K) hK0 ω k).1])
  have h3 : ∫ a, (1 - u a) * pa X α ω a k ∂(nu K) = ∫ a, (1 - u a) * pa X α ω a k ∂(nu (1 / 2)) +
      ∫ a in Set.Ioc (1 / 2) K, (1 - u a) * pa X α ω a k := by
    unfold nu
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (huvi k (1 / 2))
      ((huvi k K).mono_measure (Measure.restrict_mono hsub le_rfl)),
      Set.Ioc_union_Ioc_eq_Ioc (by norm_num) hK]
  have h4 : 0 ≤ ∫ a, (1 - u a) * pa X α ω a k ∂(nu (1 / 2)) :=
    integral_nonneg fun a => (hb1 k a).1
  have h5 : ∫ a, (1 - u a) * pa X α ω a k ∂(nu (1 / 2)) ≤ ∫ a, pa X α ω a k ∂(nu (1 / 2)) :=
    integral_mono (huvi k _) (int_01 (hvm k) (hv1 k)) fun a =>
      mul_le_of_le_one_left (hv1 k a).1 (by linarith [(hu1 a).1])
  rw [h3] at h2
  have h6 := abs_le.1 h2
  simp only [hI]
  rw [abs_le]
  constructor <;> linarith [h6.1, h6.2]

/-- Fixation relative to the last establishment. -/
private theorem Slow.rel_fix (h : Slow c B b ρ μ ℱ P X) (hK : 0 ≤ K) (ι : Fin d) :
    Tendsto (fun α => ∫ ω, |stp K (fun a => ind {1} (pa X α ω a)) -
      min (mx ι (ta K ρ X α ω) + 2) K| ∂(P α)) atTop (𝓝 0) := by
  have hms : MeasurableSet ({1} : Set (Fin d → ℝ)) := measurableSet_singleton _
  refine lim_zero (Eventually.of_forall fun α => integral_nonneg fun ω => abs_nonneg _)
    (h.dfs hK ι) ?_
  filter_upwards [h.run] with α hr
  have := hr.prob
  have hθ : Measurable fun ω => mx ι (ta K ρ X α ω) :=
    (continuous_mx ι).measurable.comp (measurable_pi_iff.2 fun j => hr.ta_meas j)
  have hm : Measurable (Function.uncurry fun ω a => ind {1} (pa X α ω a)) :=
    pair_meas hr (measurable_ind hms)
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
    (bd_int (meas_dst hm (hθ.add_const 2)) fun ω => dst_bd hK (fun a => ind_bounds _ _) _)
    (ae_of_all _ fun ω => ?_)
  refine stp_sub hK (hm.comp measurable_prodMk_left) (fun a => ind_bounds _ _) ?_
  obtain ⟨j, hj⟩ := (mx_spec ι (ta K ρ X α ω)).2
  rw [← hj]
  linarith [(hr.ta_bd (K := K) hK ω j).1]

/-- **Laplace functional of the pressures and the final states.** -/
private theorem Slow.rel_exp (h : Slow c B b ρ μ ℱ P X)
    (hL : ∀ᶠ α in atTop, IsFounderLimit α (μ α) b ρ ι (P α) (X α)) {m : Fin d → ℕ}
    (hm0 : m ι = 0) (hm1 : ∀ k, k ≠ ι → 1 ≤ m k)
    (hm : ∀ i k, i ≠ k → 0 < b k i → m k ≤ m i + 1) (hK : 1 / 2 ≤ K) {θ : Fin d → ℝ}
    (hθ : ∀ j, 0 ≤ θ j) (hθι : θ ι = 0) :
    Tendsto (fun α => ∫ ω, ∏ j, ((1 + θ j * pn ρ X α j ω K) *
      Real.exp (-(θ j * hh K b ρ X α ω j))) ∂(P α)) atTop (𝓝 1) := by
  refine (lim_clock h.run h.mu hL hm0 hm1 hm hK hθ hθι).congr' ?_
  filter_upwards [h.run, h.mu, ev_tu_lt] with α hr h1 h2
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hu := tu_pos h2.1
  have hαμ : α * μ α = (tu α)⁻¹ := by
    have := hr.hα
    rw [h1]; unfold tu; field_simp
  simp only
  rw [Finset.prod_mul_distrib, mul_comm, ← Real.exp_sum]
  congr 1
  unfold kl
  congr 1
  have h3 := intervalIntegral.integral_comp_mul_right (a := 1 / 2) (b := K)
    (fun u : ℝ => rte α b ρ θ (X α u.toNNReal ω)) hu.ne'
  rw [smul_eq_mul] at h3
  simp only [intervalIntegral.integral_const_mul]
  rw [hαμ, ← h3, intervalIntegral.integral_of_le hK, Finset.sum_neg_distrib]
  congr 1
  unfold hh rte
  simp only [← integral_const_mul]
  rw [integral_finsetSum]
  · rfl
  · intro j _
    have hc1 : Continuous fun a : ℝ => θ j * (qq α ρ j (X α (a * tu α).toNNReal ω) *
        prs b ρ j (X α (a * tu α).toNNReal ω)) :=
      (continuous_const.mul ((continuous_qq α ρ j).mul (continuous_prs b ρ j))).comp
        ((hr.path ω).comp (continuous_id.mul continuous_const))
    exact (hc1.integrableOn_Icc (a := 1 / 2) (b := K)).mono_set Set.Ioc_subset_Icc_self

end Scalars

section Cases12

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B : ℝ} {μ : ℝ → ℝ} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
  {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ} {ι : Fin d}

/-- Solutions with founder in colony `ι` run away from `0`. -/
private theorem exists_run (hm : IsMigrationModel b ρ) (hμ : ∀ᶠ α in atTop, 0 < μ α)
    (hX : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) ∧
      IsFounderSolution α (μ α) b ρ ι (ℱ α) (P α) (X α)) :
    ∃ c B, ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α) := by
  obtain ⟨c, B, hc⟩ := exists_cst hm ι
  refine ⟨c, B, ?_⟩
  filter_upwards [hμ, hX, eventually_gt_atTop 0] with α h1 h2 h3
  refine ⟨h2.1, h2.2.1.1, hc, h3, h1.le, fun r hr => ?_⟩
  filter_upwards [h2.2.1.2.2] with ω hω
  exact hω _ (Real.toNNReal_pos.2 hr)

/-- Convergence in probability from the state just before and just after a deterministic time. -/
private theorem in_prob (hR : ∀ᶠ α in atTop, Run c B α (μ α) b ρ (ℱ α) (P α) (X α)) {r : ℝ}
    (hr : 0 < r)
    (hu : ∀ ε > 0, Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (ind {1}ᶜ) ((r + ε) * tu α))
      atTop (𝓝 0))
    (hl : ∀ ε, 0 < ε → ε ≤ 1 → Tendsto (fun α => Ex (P α) (X α) (fun _ => 1) (ind {1})
      ((r - ε) * tu α)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun α => P α {ω | ε ≤ |α / Real.log α * fixationTime (X α) ω - r|}) atTop
      (𝓝 0) := by
  set ε0 := min ε 1 with hε0
  have h0 : 0 < ε0 := lt_min hε one_pos
  have h1 := (ENNReal.tendsto_ofReal (hu (ε0 / 2) (half_pos h0))).add (ENNReal.tendsto_ofReal
    (hl (ε0 / 2) (half_pos h0) (by have := min_le_right ε 1; linarith)))
  rw [ENNReal.ofReal_zero, add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hR, ev_tu_lt] with α hRα h2
  refine le_trans (measure_mono fun ω hω => ?_) (hRα.dev (tu_pos h2.1) hr h0)
  change ε0 ≤ |(tu α)⁻¹ * fixationTime (X α) ω - r|
  have h3 : (tu α)⁻¹ = α / Real.log α := inv_div _ _
  rw [h3]
  exact (min_le_left _ _).trans hω

private theorem theta_bounds {γ : ℝ} (h : μ =Θ[atTop] fun α => α ^ γ)
    (hμ : ∀ᶠ α in atTop, 0 < μ α) : ∃ C0 c0 : ℝ, 0 ≤ C0 ∧ 0 < c0 ∧
      (∀ᶠ α in atTop, μ α ≤ C0 * Real.exp (γ * Real.log α)) ∧
      ∀ᶠ α in atTop, c0 * Real.exp (γ * Real.log α) ≤ μ α := by
  obtain ⟨C, hC, h1⟩ := h.1.exists_pos
  obtain ⟨D, hD, h2⟩ := h.2.exists_pos
  have hp : ∀ α : ℝ, 0 < α → α ^ γ = Real.exp (γ * Real.log α) := fun α hα => by
    rw [Real.rpow_def_of_pos hα, mul_comm]
  refine ⟨C, 1 / D, hC.le, by positivity, ?_, ?_⟩
  · filter_upwards [h1.bound, hμ, eventually_gt_atTop 0] with α h3 h4 h5
    rwa [Real.norm_of_nonneg h4.le, hp α h5, Real.norm_of_nonneg (Real.exp_pos _).le] at h3
  · filter_upwards [h2.bound, hμ, eventually_gt_atTop 0] with α h3 h4 h5
    rw [Real.norm_of_nonneg h4.le, hp α h5, Real.norm_of_nonneg (Real.exp_pos _).le] at h3
    rw [one_div_mul_eq_div, div_le_iff₀ hD]
    linarith

/-- **Migration of polynomial order**: the fixation time is asymptotically deterministic. -/
private theorem cases12 (hm : IsMigrationModel b ρ) (hμ : ∀ᶠ α in atTop, 0 < μ α)
    (hX : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) ∧
      IsFounderSolution α (μ α) b ρ ι (ℱ α) (P α) (X α)) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : μ =Θ[atTop] fun α => α ^ γ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun α => P α {ω | ε ≤ |α / Real.log α * fixationTime (X α) ω -
      (2 + deterministicEpidemicTime (forwardRate b ρ) ι γ)|}) atTop (𝓝 0) := by
  obtain ⟨c, B, hR⟩ := exists_run hm hμ hX
  have hL : ∀ᶠ α in atTop, IsFounderLimit α (μ α) b ρ ι (P α) (X α) := by
    filter_upwards [hX] with α h using h.2.2
  obtain ⟨C0, c0, hC0, hc0, hμu, hμl⟩ := theta_bounds hθ hμ
  have hirr := hm.forwardRate.irreducible ι
  obtain ⟨m, hmlv⟩ := exists_lv hirr
  rw [deterministicEpidemicTime_eq hirr hγ.2]
  obtain ⟨hle, j, hj⟩ := hmlv.steps
  set N := percolationSteps (forwardRate b ρ) ι
  have hab : ∀ i k, i ≠ k → (0 < forwardRate b ρ i k ↔ 0 < b k i) := by
    intro i k _
    have h1 := hm.rho_pos i
    have h2 := hm.rho_pos k
    unfold forwardRate
    rw [div_pos_iff_of_pos_right h1, mul_pos_iff_of_pos_left h2]
  have hr : 0 < 2 + (1 - γ) * N := by
    have : 0 ≤ (1 - γ) * (N : ℝ) := mul_nonneg (sub_nonneg.2 hγ.2) (Nat.cast_nonneg _)
    linarith
  rcases hγ.2.eq_or_lt with h1 | h1
  · -- migration of order `α`
    have hμl' : ∀ᶠ α in atTop, c0 * α ≤ μ α := by
      filter_upwards [hμl, eventually_gt_atTop 0] with α h2 h3
      rwa [h1, one_mul, Real.exp_log h3] at h2
    refine in_prob hR hr (fun ε' hε' => ?_) (fun ε' hε' hε1 => ?_) hε
    · rw [h1, sub_self, zero_mul, add_zero]
      exact upper_one hm hR hc0 hμl' hε'
    · have h2 := lower_one hR hL (half_pos hε') (by linarith)
      refine h2.congr fun α => ?_
      congr 2
      rw [h1]; ring
  · have hstep : ∀ i k, i ≠ k → 0 < b k i → m k ≤ m i + 1 := fun i k hik hb =>
      hmlv.step i k hik ((hab i k hik).2 hb)
    refine in_prob hR hr (fun ε' hε' => ?_) (fun ε' hε' hε1 => ?_) hε
    · have h2 := upper_lt hR hL hab hmlv hγ.1 h1 hc0 hC0 hμu hμl hle hε'
      refine h2.congr fun α => ?_
      congr 2
      ring
    · have h2 := lower_lt hR hL hmlv.zero hstep h1 hC0 hμu j (half_pos hε') (by linarith)
      refine h2.congr fun α => ?_
      congr 2
      rw [hj]; ring

end Cases12

section Final3

/-- Recorded data of a path: establishment times, pressures, final states, fixation time. -/
private abbrev Rec (d : ℕ) : Type := ((Fin d → ℝ) × (Fin d → ℝ)) × ((Fin d → ℝ) × ℝ)

/-- **Law of the stopped fixation-time coordinate `s.2.2` of the limiting record.** -/
private theorem rec_law {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} (hm : IsMigrationModel b ρ)
    {ι : Fin d} {K : ℝ} {Q : Measure (Rec d)} [IsProbabilityMeasure Q]
    (h0 : ∀ᵐ s ∂Q, ∀ j, 0 ≤ s.1.1 j ∧ s.1.1 j ≤ K) (hι : ∀ᵐ s ∂Q, s.1.1 ι = 0)
    (hH0 : ∀ᵐ s ∂Q, ∀ j, 0 ≤ s.1.2 j)
    (hH : ∀ᵐ s ∂Q, ∀ j, j ≠ ι → s.1.2 j = hz (forwardRate b ρ) ρ s.1.1 j (s.1.1 j))
    (hm01 : ∀ᵐ s ∂Q, ∀ j, s.2.1 j * (1 - s.2.1 j) = 0)
    (hlast : ∀ᵐ s ∂Q, ∀ j, j ≠ ι → (1 - s.2.1 j) * (K - s.1.1 j) = 0)
    (hT : ∀ᵐ s ∂Q, s.2.2 = min (mx ι s.1.1 + 2) K)
    (hexp : ∀ θ : Fin d → ℝ, (∀ j, 0 ≤ θ j) →
      ∫ s : Rec d, ∏ j, ((1 + θ j * s.2.1 j) * Real.exp (-(θ j * s.1.2 j))) ∂Q = 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ s : Rec d, g s.2.2 ∂Q = ∫ e, g (min (1 + (randomEpidemicTime (forwardRate b ρ) ρ ι
      fun j => ENNReal.ofReal (e j)).toReal) K) ∂(clk d) := by
  obtain ⟨c, B, hc⟩ := exists_cst hm ι
  have ha := hm.forwardRate
  set S : (Fin d → ℝ) → ℝ := fun e => min (1 + (randomEpidemicTime (forwardRate b ρ) ρ ι
      fun j => ENNReal.ofReal (e j)).toReal) K with hS
  have hSm : Measurable S := (measurable_const.add (meas_epi _ ρ ι)).min measurable_const
  have hm01' : ∀ᵐ s ∂Q, ∀ j, s.2.1 j = 0 ∨ s.2.1 j = 1 := by
    filter_upwards [hm01] with s hs j
    rcases mul_eq_zero.1 (hs j) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hHm : Measurable fun s : Rec d => s.1.2 := measurable_snd.comp measurable_fst
  have hmm : Measurable fun s : Rec d => s.2.1 := measurable_fst.comp measurable_snd
  have hlaw := clk_law (Q := Q) (H := fun s : Rec d => s.1.2) (m := fun s : Rec d => s.2.1) hHm hmm
    hH0 hm01' hexp
  set F : Rec d × (Fin d → ℝ) → Fin d → ℝ := fun p j => p.1.1.2 j + (1 - p.1.2.1 j) * p.2 j with hF
  have hFm : Measurable F := by
    refine measurable_pi_iff.2 fun j => ?_
    exact ((measurable_pi_apply j).comp (hHm.comp measurable_fst)).add
      ((measurable_const.sub ((measurable_pi_apply j).comp (hmm.comp measurable_fst))).mul
        ((measurable_pi_apply j).comp measurable_snd))
  have hpos : ∀ᵐ p ∂(Q.prod (clk d)), ∀ j, 0 < F p j := by
    have h1 : ∀ᵐ e ∂((Q.prod (clk d)).map F), ∀ j, 0 < e j := by rw [hlaw]; exact clk_pos
    exact ae_of_ae_map hFm.aemeasurable h1
  have hae : ∀ᵐ p ∂(Q.prod (clk d)), S (F p) = p.1.2.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0,
      Measure.quasiMeasurePreserving_fst.ae hι, Measure.quasiMeasurePreserving_fst.ae hH,
      Measure.quasiMeasurePreserving_fst.ae hm01', Measure.quasiMeasurePreserving_fst.ae hlast,
      Measure.quasiMeasurePreserving_fst.ae hT, Measure.quasiMeasurePreserving_snd.ae clk_pos,
      hpos] with p h1 h2 h3 h4 h5 h6 h7 h8
    rw [h6]
    refine epi_time (E := F p) (t := p.1.1.1) hc.rho_pos ?_ ?_ (fun j _ => h8 j) h2
      (fun j => (h1 j).1) (fun j => (h1 j).2) (fun j hj => ?_) (mx_spec ι _).1 (mx_spec ι _).2
    · exact fun i k hik => ha.nonneg i k hik
    · exact ha.irreducible ι
    · rcases h4 j with h9 | h9
      · right
        have h10 := h5 j hj
        rw [h9, sub_zero, one_mul] at h10
        refine ⟨?_, by linarith⟩
        rw [← h3 j hj]
        simp only [hF, h9, sub_zero, one_mul]
        linarith [h7 j]
      · left
        rw [← h3 j hj]
        simp only [hF, h9, sub_self, zero_mul, add_zero]
  have hgS : Measurable fun e => g (S e) := hg.measurable.comp hSm
  calc ∫ s : Rec d, g s.2.2 ∂Q = ∫ s, g s.2.2 ∂((Q.prod (clk d)).map Prod.fst) := by
        rw [measurePreserving_fst.map_eq]
    _ = ∫ p, g p.1.2.2 ∂(Q.prod (clk d)) := integral_map measurable_fst.aemeasurable
        (hg.comp (continuous_snd.comp continuous_snd)).measurable.aestronglyMeasurable
    _ = ∫ p, g (S (F p)) ∂(Q.prod (clk d)) :=
        integral_congr_ae (hae.mono fun p hp => by simp only [hp])
    _ = ∫ e, g (S e) ∂((Q.prod (clk d)).map F) :=
        (integral_map hFm.aemeasurable hgS.aestronglyMeasurable).symm
    _ = _ := by rw [hlaw]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B : ℝ} {μ : ℝ → ℝ} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
  {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ} {ι : Fin d}

/-- The record of a solution. -/
private noncomputable def rc (K : ℝ) (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d)
    (X : ℝ → ℝ≥0 → Ω → Fin d → ℝ) (α : ℝ) (ω : Ω) : Rec d :=
  ((ta K ρ X α ω, fun j => if j = ι then 0 else hh K b ρ X α ω j),
    (fun j => if j = ι then 0 else pn ρ X α j ω K, stp K fun a => ind {1} (pa X α ω a)))

/-- The compact set of records. -/
private noncomputable def box (d : ℕ) (K B : ℝ) : Set (Rec d) :=
  Set.Icc ((fun _ => -2, fun _ => 0), (fun _ => 0, -2))
    ((fun _ => K, fun _ => 2 * B * K), (fun _ => 1, K))

private theorem Run.hh_bd {α m : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hR : Run c B α m b ρ ℱ P (X α)) {K : ℝ} (hK : 1 / 2 ≤ K) (ω : Ω) (j : Fin d) :
    0 ≤ hh K b ρ X α ω j ∧ hh K b ρ X α ω j ≤ 2 * B * K := by
  have hB := hR.cst.B_pos
  have h1 : ∀ a, 0 ≤ qq α ρ j (pa X α ω a) * prs b ρ j (pa X α ω a) ∧
      qq α ρ j (pa X α ω a) * prs b ρ j (pa X α ω a) ≤ 2 * B := fun a => by
    have h2 := hR.cst.qq_bd hR.hα j _ (hR.mem (a * tu α).toNNReal ω)
    have h3 := hR.cst.prs_bd j (hR.mem (a * tu α).toNNReal ω)
    refine ⟨mul_nonneg h2.1 h3.1, (mul_le_of_le_one_left h3.1 h2.2).trans h3.2⟩
  unfold hh
  refine ⟨integral_nonneg fun a => (h1 a).1, ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun a => (h1 a).1) (integrable_const (2 * B))
    (ae_of_all _ fun a => (h1 a).2)).trans ?_
  rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hK, smul_eq_mul]
  nlinarith

/-- **Limit law of the fixation time stopped at a horizon.** -/
private theorem Slow.trunc (hm : IsMigrationModel b ρ) (h : Slow c B b ρ μ ℱ P X)
    (hL : ∀ᶠ α in atTop, IsFounderLimit α (μ α) b ρ ι (P α) (X α)) {K : ℝ} (hK : 1 ≤ K)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun α => ∫ ω, g (stp K fun a => ind {1} (pa X α ω a)) ∂(P α)) atTop
      (𝓝 (∫ e, g (min (1 + (randomEpidemicTime (forwardRate b ρ) ρ ι
        fun j => ENNReal.ofReal (e j)).toReal) K) ∂(clk d))) := by
  have hK0 : 0 ≤ K := by linarith
  have hK2 : 1 / 2 ≤ K := by linarith
  have hms : MeasurableSet ({1} : Set (Fin d → ℝ)) := measurableSet_singleton _
  obtain ⟨m, hmlv⟩ := exists_lv (hm.forwardRate.irreducible ι)
  have hstep : ∀ i k, i ≠ k → 0 < b k i → m k ≤ m i + 1 := fun i k hik hb => by
    refine hmlv.step i k hik ?_
    unfold forwardRate
    exact div_pos (mul_pos (hm.rho_pos k) hb) (hm.rho_pos i)
  have hm1 : ∀ k, k ≠ ι → 1 ≤ m k := fun k hk => by
    obtain ⟨i, -, -, hi⟩ := hmlv.pre k hk
    omega
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  have hWm : ∀ᶠ α in (U : Filter ℝ), Measurable (rc K b ρ ι X α) := by
    filter_upwards [hU h.run] with α hr
    refine Measurable.prodMk (Measurable.prodMk (measurable_pi_iff.2 fun j => hr.ta_meas j)
      (measurable_pi_iff.2 fun j => ?_)) (Measurable.prodMk (measurable_pi_iff.2 fun j => ?_) ?_)
    · by_cases hj : j = ι
      · simp only [hj, ite_true]; exact measurable_const
      · simp only [hj, ite_false]
        exact meas_int (pair_meas hr (f := fun x => qq α ρ j x * prs b ρ j x)
          ((continuous_qq _ _ _).mul (continuous_prs _ _ _)).measurable)
    · by_cases hj : j = ι
      · simp only [hj, ite_true]; exact measurable_const
      · simp only [hj, ite_false]
        exact (hr.pn_meas j).comp (measurable_id.prodMk measurable_const)
    · exact meas_stp (pair_meas hr (measurable_ind hms))
  have hWC : ∀ᶠ α in (U : Filter ℝ), ∀ ω, rc K b ρ ι X α ω ∈ box d K B := by
    filter_upwards [hU h.run] with α hr ω
    have hB := hr.cst.B_pos
    have h1 := stp_bd hK0 ((pair_meas hr (measurable_ind hms)).comp
      (measurable_prodMk_left (x := ω))) (fun a => ind_bounds {1} (pa X α ω a))
    refine ⟨⟨⟨fun j => (hr.ta_bd hK0 ω j).1, fun j => ?_⟩, fun j => ?_, h1.1⟩,
      ⟨fun j => (hr.ta_bd hK0 ω j).2, fun j => ?_⟩, fun j => ?_, h1.2⟩
    · change 0 ≤ if j = ι then 0 else hh K b ρ X α ω j
      split_ifs
      · exact le_rfl
      · exact (hr.hh_bd hK2 ω j).1
    · change 0 ≤ if j = ι then 0 else pn ρ X α j ω K
      split_ifs
      · exact le_rfl
      · exact (hr.pn_bd j ω K).1
    · change (if j = ι then 0 else hh K b ρ X α ω j) ≤ 2 * B * K
      split_ifs
      · positivity
      · exact (hr.hh_bd hK2 ω j).2
    · change (if j = ι then 0 else pn ρ X α j ω K) ≤ 1
      split_ifs
      · exact zero_le_one
      · exact (hr.pn_bd j ω K).2
  obtain ⟨Q, hQ, hQC, hlim⟩ := limit_law (C := box d K B) isCompact_Icc
    (hU (h.run.mono fun α hr => hr.prob)) hWm hWC
  -- relations that hold in the limit hold for the limit law
  have hrel : ∀ {φ : Rec d → ℝ}, Continuous φ →
      Tendsto (fun α => ∫ ω, |φ (rc K b ρ ι X α ω)| ∂(P α)) atTop (𝓝 0) → ∀ᵐ s ∂Q, φ s = 0 := by
    intro φ hφ h1
    have h2 := tendsto_nhds_unique (hlim _ hφ.abs) (h1.mono_left hU)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (((fun _ => -2, fun _ => 0), (fun _ => 0, -2)) : Rec d))
      (b := ((fun _ => K, fun _ => 2 * B * K), (fun _ => 1, K)))).exists_bound_of_continuousOn
        hφ.continuousOn
    have h3 : Integrable (fun s => |φ s|) Q :=
      Integrable.of_bound hφ.abs.measurable.aestronglyMeasurable M (hQC.mono fun s hs => by
        rw [Real.norm_eq_abs, abs_abs]; exact hM s hs)
    have h4 := (integral_eq_zero_iff_of_nonneg (fun s => abs_nonneg _) h3).1 h2
    exact h4.mono fun s hs => abs_eq_zero.1 hs
  have c1 : ∀ j, Continuous fun s : Rec d => s.1.1 j := fun j =>
    (continuous_apply j).comp (continuous_fst.comp continuous_fst)
  have c2 : ∀ j, Continuous fun s : Rec d => s.1.2 j := fun j =>
    (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  have c3 : ∀ j, Continuous fun s : Rec d => s.2.1 j := fun j =>
    (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  have c4 : Continuous fun s : Rec d => s.2.2 := continuous_snd.comp continuous_snd
  have hlaw := rec_law hm (ι := ι) (K := K) (Q := Q) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hg
  · rw [← hlaw]
    exact hlim _ (hg.comp c4)
  · have h1 : ∀ j, ∀ᵐ s ∂Q, max (-s.1.1 j) 0 = 0 := fun j =>
      hrel ((c1 j).neg.max continuous_const) (lim_ae ((h.ta_nonneg hK0).mono fun α h1 =>
        h1.mono fun ω h2 => by
          change |max (-ta K ρ X α ω j) 0| = 0
          rw [max_eq_right (by linarith [h2 j]), abs_zero]))
    filter_upwards [ae_all_iff.2 h1, hQC] with s h2 h3 j
    refine ⟨?_, h3.2.1.1 j⟩
    have := le_max_left (-s.1.1 j) 0
    linarith [h2 j]
  · exact hrel (c1 ι) (h.rel_iota hK0 fun a ha => lim_iota h.run h.mu hL hmlv.zero hm1 hstep ha)
  · exact hQC.mono fun s hs j => hs.1.1.2 j
  · refine ae_all_iff.2 fun j => ?_
    by_cases hj : j = ι
    · exact ae_of_all _ fun s h1 => absurd hj h1
    have hcz : Continuous fun s : Rec d => hz (forwardRate b ρ) ρ s.1.1 j (s.1.1 j) := by
      unfold hz
      exact continuous_finsetSum _ fun k _ => continuous_const.mul
        ((((c1 j).sub (c1 k)).sub continuous_const).max continuous_const)
    refine (hrel ((c2 j).sub hcz) ((h.rel_haz hK2 j).congr fun α => ?_)).mono fun s h1 _ =>
      sub_eq_zero.1 h1
    simp only [rc, hj, ite_false, Pi.sub_apply]
  · refine ae_all_iff.2 fun j => ?_
    refine hrel ((c3 j).mul (continuous_const.sub (c3 j))) ?_
    by_cases hj : j = ι
    · simp only [rc, hj, ite_true, zero_mul, abs_zero, integral_zero]
      exact tendsto_const_nhds
    · refine (h.nq j (le_refl K)).congr' ?_
      filter_upwards [h.run] with α hr
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have h1 := hr.pn_bd j ω K
      simp only [rc, hj, ite_false]
      rw [abs_of_nonneg (mul_nonneg h1.1 (by linarith [h1.2]))]
      rfl
  · refine ae_all_iff.2 fun j => ?_
    by_cases hj : j = ι
    · exact ae_of_all _ fun s h1 => absurd hj h1
    refine (hrel ((continuous_const.sub (c3 j)).mul (continuous_const.sub (c1 j)))
      ((h.rel_last hK0 j).congr fun α => ?_)).mono fun s h1 _ => h1
    simp only [rc, hj, ite_false, Pi.sub_apply, Pi.mul_apply]
  · refine (hrel (c4.sub ((((continuous_mx ι).comp (continuous_fst.comp continuous_fst)).add
      continuous_const).min continuous_const)) (h.rel_fix hK0 ι)).mono fun s h1 => sub_eq_zero.1 h1
  · intro θ hθ
    have hcp : Continuous fun s : Rec d =>
        ∏ j, ((1 + θ j * s.2.1 j) * Real.exp (-(θ j * s.1.2 j))) :=
      continuous_finsetProd _ fun j _ => (continuous_const.add (continuous_const.mul (c3 j))).mul
        (Real.continuous_exp.comp (continuous_const.mul (c2 j)).neg)
    refine tendsto_nhds_unique (hlim _ hcp) (Tendsto.mono_left ?_ hU)
    have h1 := h.rel_exp hL hmlv.zero hm1 hstep hK2 (θ := fun j => if j = ι then 0 else θ j)
      (fun j => by split_ifs; exacts [le_rfl, hθ j]) (by simp)
    refine h1.congr fun α => integral_congr_ae (ae_of_all _ fun ω => ?_)
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = ι
    · simp [rc, hj]
    · simp only [rc, hj, ite_false]

end Final3

section Final4

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
  {c B : ℝ} {μ : ℝ → ℝ} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
  {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ} {ι : Fin d}

/-- The stopped fixation time in terms of the state at the horizon. -/
private theorem Run.stop {α m : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hr : Run c B α m b ρ ℱ P (X α)) (ι : Fin d) (h1 : ∀ᵐ ω ∂P, ∀ a ≤ 0, pa X α ω a = 0)
    (h2 : 1 < α ∧ 1 ≤ Real.log α) {K : ℝ} (hK : 1 ≤ K) : ∀ᵐ ω ∂P,
      (pa X α ω K = 1 ∧ (stp K fun a => ind {1} (pa X α ω a)) =
        α / Real.log α * fixationTime (X α) ω) ∨
        (pa X α ω K ≠ 1 ∧ (stp K fun a => ind {1} (pa X α ω a)) = K) := by
  have hd : (0 : Fin d → ℝ) ≠ 1 := fun h => by simpa using congrFun h ι
  have hK0 : 0 ≤ K := by linarith
  have hu := tu_pos h2.1
  filter_upwards [h1, hr.absorb] with ω h3 h4
  have hmono : ∀ a a', a ≤ a' → pa X α ω a = 1 → pa X α ω a' = 1 := fun a a' haa h5 => by
    rcases le_or_gt a 0 with ha | ha
    · exact absurd ((h3 a ha).symm.trans h5) hd
    · exact h4 _ _ (mul_nonneg ha.le hu.le) (mul_le_mul_of_nonneg_right haa hu.le) h5
  by_cases hfix : pa X α ω K = 1
  · refine Or.inl ⟨hfix, ?_⟩
    set T : ℝ := α / Real.log α * fixationTime (X α) ω with hT
    have hTu : T * tu α = fixationTime (X α) ω := by
      have h5 : 0 < Real.log α := by linarith [h2.2]
      have h6 := hr.hα
      rw [hT]; unfold tu; field_simp
    have hT0 : 0 ≤ T := by
      have h5 : 0 < Real.log α := by linarith [h2.2]
      have := hr.hα
      rw [hT]; positivity
    have hmem : (K * tu α).toNNReal ∈ {t | 0 < t ∧ X α t ω = 1} :=
      ⟨Real.toNNReal_pos.2 (by positivity), hfix⟩
    have hTK : T ≤ K := by
      have h5 : fixationTime (X α) ω ≤ (K * tu α).toNNReal := csInf_le (OrderBot.bddBelow _) hmem
      have h6 : (fixationTime (X α) ω : ℝ) ≤ K * tu α := by
        have := NNReal.coe_le_coe.2 h5
        rwa [Real.coe_toNNReal _ (by positivity)] at this
      rw [← hTu] at h6
      exact le_of_mul_le_mul_right h6 hu
    have hafter : ∀ a, T < a → pa X α ω a = 1 := fun a ha => by
      have h5 : fixationTime (X α) ω < (a * tu α).toNNReal := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (mul_nonneg (hT0.trans ha.le) hu.le), ← hTu]
        exact mul_lt_mul_of_pos_right ha hu
      obtain ⟨t, ⟨-, ht1⟩, ht2⟩ := exists_lt_of_csInf_lt ⟨_, hmem⟩ h5
      have h6 := h4 t (a * tu α) t.2 (by
        have := NNReal.coe_lt_coe.2 ht2
        rw [Real.coe_toNNReal _ (mul_nonneg (hT0.trans ha.le) hu.le)] at this
        exact this.le) (by rw [Real.toNNReal_coe]; exact ht1)
      exact h6
    have hbefore : ∀ a, a < T → pa X α ω a ≠ 1 := fun a ha h5 => by
      rcases le_or_gt a 0 with ha0 | ha0
      · exact hd ((h3 a ha0).symm.trans h5)
      · have h6 : fixationTime (X α) ω ≤ (a * tu α).toNNReal :=
          csInf_le (OrderBot.bddBelow _) ⟨Real.toNNReal_pos.2 (by positivity), h5⟩
        have h7 := NNReal.coe_le_coe.2 h6
        rw [Real.coe_toNNReal _ (by positivity), ← hTu] at h7
        exact absurd (le_of_mul_le_mul_right h7 hu) (not_le.2 ha)
    have hne : ∀ᵐ a ∂(nu K), a ≠ T := by
      unfold nu
      exact compl_mem_ae_iff.2 (measure_singleton _)
    have h5 : ∫ a, (1 - ind {1} (pa X α ω a)) ∂(nu K) = ∫ a, (1 - st T a) ∂(nu K) := by
      refine integral_congr_ae (hne.mono fun a ha => ?_)
      simp only
      rcases lt_or_gt_of_ne ha with h6 | h6
      · have h7 := hbefore a h6
        simp [ind, st, h7, not_le.2 h6]
      · simp [ind, st, hafter a h6, h6.le]
    unfold stp
    rw [h5, int_st_min hK0 (by linarith), min_eq_left hTK]
    ring
  · refine Or.inr ⟨hfix, ?_⟩
    have h5 : ∫ a, (1 - ind {1} (pa X α ω a)) ∂(nu K) = ∫ _, (1 : ℝ) ∂(nu K) := by
      unfold nu
      refine setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
      have h6 : pa X α ω a ≠ 1 := fun h7 => hfix (hmono a K ha.2 h7)
      simp [ind, h6]
    unfold stp
    rw [h5, integral_const, nu_real hK0, smul_eq_mul]
    ring

/-- The rescaled fixation time is measurable up to a null set. -/
private theorem Run.fix_aem {α m : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hr : Run c B α m b ρ ℱ P (X α)) (ι : Fin d) (h1 : ∀ᵐ ω ∂P, ∀ a ≤ 0, pa X α ω a = 0)
    (h2 : 1 < α ∧ 1 ≤ Real.log α) :
    AEMeasurable (fun ω => α / Real.log α * (fixationTime (X α) ω : ℝ)) P := by
  classical
  have hms : MeasurableSet ({1} : Set (Fin d → ℝ)) := measurableSet_singleton _
  have hu := tu_pos h2.1
  set φ : ℕ → Ω → ℝ := fun n ω => ind {1} (pa X α ω (n + 1)) *
    stp (n + 1) fun a => ind {1} (pa X α ω a) with hφ
  have hφm : ∀ n, AEMeasurable (φ n) P := fun n =>
    (((measurable_ind hms).comp (hr.meas _)).mul
      (meas_stp (pair_meas hr (measurable_ind hms)))).aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae atTop hφm ?_
  have h3 : ∀ᵐ ω ∂P, ∀ n : ℕ, (pa X α ω (n + 1) = 1 ∧
      (stp (n + 1) fun a => ind {1} (pa X α ω a)) = α / Real.log α * fixationTime (X α) ω) ∨
        (pa X α ω (n + 1) ≠ 1 ∧ (stp (n + 1) fun a => ind {1} (pa X α ω a)) = n + 1) :=
    ae_all_iff.2 fun n => hr.stop ι h1 h2 (by have := n.cast_nonneg (α := ℝ); linarith)
  filter_upwards [h3, hr.absorb] with ω h4 h5
  refine tendsto_const_nhds.congr' ?_
  by_cases hex : ∃ t : ℝ≥0, 0 < t ∧ X α t ω = 1
  · obtain ⟨t, -, ht⟩ := hex
    obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / tu α)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h6 : pa X α ω (n + 1) = 1 := by
      refine h5 t ((n + 1) * tu α) t.2 ?_ (by rw [Real.toNNReal_coe]; exact ht)
      rw [div_lt_iff₀ hu] at hN
      have h7 : (N : ℝ) ≤ n + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact hN.le.trans (mul_le_mul_of_nonneg_right h7 hu.le)
    rcases h4 n with h7 | h7
    · simp only [hφ, h7.2]
      simp [ind, h6]
    · exact absurd h6 h7.1
  · have h6 : fixationTime (X α) ω = 0 := by
      unfold fixationTime
      have : {t | 0 < t ∧ X α t ω = 1} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun t ht => hex ⟨t, ht⟩
      rw [this, NNReal.sInf_empty]
    refine Eventually.of_forall fun n => ?_
    have h7 : pa X α ω (n + 1) ≠ 1 := fun h8 =>
      hex ⟨((n + 1) * tu α).toNNReal, Real.toNNReal_pos.2 (by positivity), h8⟩
    simp [hφ, h6, ind, h7]

/-- A continuous cutoff at the horizon. -/
private noncomputable def cu (K y : ℝ) : ℝ := max 0 (min 1 (y - K + 1))

private theorem cu_bd (K y : ℝ) : 0 ≤ cu K y ∧ cu K y ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_cu (K : ℝ) : Continuous (cu K) := by
  unfold cu
  fun_prop

private theorem cu_self (K : ℝ) : cu K K = 1 := by simp [cu]

/-- **Convergence in law of the fixation time in the slow regime.** -/
private theorem Slow.law (hm : IsMigrationModel b ρ) (h : Slow c B b ρ μ ℱ P X)
    (hL : ∀ᶠ α in atTop, IsFounderLimit α (μ α) b ρ ι (P α) (X α))
    (g : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun α => ∫ ω, g (α / Real.log α * fixationTime (X α) ω) ∂(P α)) atTop
      (𝓝 (∫ e, g (1 + (randomEpidemicTime (forwardRate b ρ) ρ ι
        fun j => ENNReal.ofReal (e j)).toReal) ∂(clk d))) := by
  have hms : MeasurableSet ({1} : Set (Fin d → ℝ)) := measurableSet_singleton _
  set S : (Fin d → ℝ) → ℝ := fun e => 1 + (randomEpidemicTime (forwardRate b ρ) ρ ι
    fun j => ENNReal.ofReal (e j)).toReal with hS
  have hSm : Measurable S := measurable_const.add (meas_epi _ ρ ι)
  set G : ℝ := 2 * ‖g‖ with hG
  have hG0 : 0 ≤ G := by positivity
  have hgG : ∀ x y, |g x - g y| ≤ G := fun x y => by
    have h1 := g.dist_le_two_norm x y
    rwa [Real.dist_eq] at h1
  -- the epidemic ends before a late horizon with high probability
  have hr0 : Tendsto (fun K : ℝ => ∫ e, cu K (min (S e) K) ∂(clk d)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℝ => ∫ e, cu K (min (S e) K) ∂(clk d)) atTop
        (𝓝 (∫ _, (0 : ℝ) ∂(clk d))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
        (integrable_const 1) (ae_of_all _ fun e => ?_)
      · exact Eventually.of_forall fun K => ((continuous_cu K).measurable.comp
          (hSm.min measurable_const)).aestronglyMeasurable
      · refine Eventually.of_forall fun K => ae_of_all _ fun e => ?_
        have h2 := cu_bd K (min (S e) K)
        rw [Real.norm_eq_abs, abs_of_nonneg h2.1]; exact h2.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (S e + 1)] with K hK
        have h2 : min (S e) K - K + 1 ≤ 0 := by linarith [min_le_left (S e) K]
        unfold cu
        rw [max_eq_left ((min_le_right _ _).trans h2)]
    rwa [integral_zero] at h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK1, hKr⟩ := ((eventually_ge_atTop (1 : ℝ)).and (hr0.eventually_lt_const
    (by positivity : 0 < ε / (4 * (G + 1))))).exists
  have h1 := h.trunc hm hL hK1 g.continuous
  have h2 := h.trunc hm hL hK1 (continuous_cu K)
  set r := ∫ e, cu K (min (S e) K) ∂(clk d) with hr
  have hr1 : 0 ≤ r := integral_nonneg fun e => (cu_bd _ _).1
  have hGr : G * r ≤ ε / 4 := by
    have h3 : (G + 1) * r ≤ (G + 1) * (ε / (4 * (G + 1))) :=
      mul_le_mul_of_nonneg_left hKr.le (by linarith)
    have h4 : (G + 1) * (ε / (4 * (G + 1))) = ε / 4 := by field_simp
    nlinarith
  have hgS : Integrable (fun e => g (S e)) (clk d) :=
    Integrable.of_bound (g.continuous.measurable.comp hSm).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun e => g.norm_coe_le_norm _)
  have hgSK : Integrable (fun e => g (min (S e) K)) (clk d) :=
    Integrable.of_bound (g.continuous.measurable.comp
      (hSm.min measurable_const)).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun e => g.norm_coe_le_norm _)
  have hcS : Integrable (fun e => G * cu K (min (S e) K)) (clk d) :=
    (bd_int ((continuous_cu K).measurable.comp (hSm.min measurable_const))
      fun e => cu_bd _ _).const_mul G
  have h5 : |∫ e, g (min (S e) K) ∂(clk d) - ∫ e, g (S e) ∂(clk d)| ≤ G * r := by
    rw [← integral_sub hgSK hgS, hr, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (hgSK.sub hgS).abs hcS fun e => ?_)
    simp only
    rcases le_or_gt (S e) K with h6 | h6
    · rw [min_eq_left h6, sub_self, abs_zero]
      exact mul_nonneg hG0 (cu_bd _ _).1
    · rw [min_eq_right h6.le, cu_self, mul_one]
      exact hgG _ _
  have h3 := (h2.const_mul G).eventually_lt_const (by linarith : G * r < ε / 2)
  filter_upwards [h.run, h.pa0', ev_tu_lt, h3,
    Metric.tendsto_nhds.1 h1 (ε / 4) (by positivity)] with α hrun hp0 hlt h7 h8
  have := hrun.prob
  have h6 := hrun.stop ι hp0 hlt hK1
  rw [Real.dist_eq] at h8 ⊢
  have hτm : Measurable fun ω => stp K fun a => ind {1} (pa X α ω a) :=
    meas_stp (pair_meas hrun (measurable_ind hms))
  have hgi : Integrable (fun ω => g (stp K fun a => ind {1} (pa X α ω a))) (P α) :=
    Integrable.of_bound (g.continuous.measurable.comp hτm).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun e => g.norm_coe_le_norm _)
  have hci : Integrable (fun ω => G * cu K (stp K fun a => ind {1} (pa X α ω a))) (P α) :=
    (bd_int ((continuous_cu K).measurable.comp hτm) fun ω => cu_bd _ _).const_mul G
  have h9 : |∫ ω, g (α / Real.log α * fixationTime (X α) ω) ∂(P α) -
      ∫ ω, g (stp K fun a => ind {1} (pa X α ω a)) ∂(P α)| ≤
        G * ∫ ω, cu K (stp K fun a => ind {1} (pa X α ω a)) ∂(P α) := by
    have hT : Integrable (fun ω => g (α / Real.log α * fixationTime (X α) ω)) (P α) :=
      Integrable.of_bound (g.continuous.measurable.comp_aemeasurable
        (hrun.fix_aem ι hp0 hlt)).aestronglyMeasurable ‖g‖
        (ae_of_all _ fun e => g.norm_coe_le_norm _)
    rw [← integral_sub hT hgi, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (hT.sub hgi).abs hci ?_)
    filter_upwards [h6] with ω h10
    rcases h10 with ⟨-, h10⟩ | ⟨-, h10⟩
    · rw [h10, sub_self, abs_zero]
      exact mul_nonneg hG0 (cu_bd _ _).1
    · rw [h10, cu_self, mul_one]
      exact hgG _ _
  have h10 := abs_le.1 h9
  have h11 := abs_le.1 h5
  have h12 := abs_lt.1 h8
  rw [abs_lt]
  constructor <;> linarith [h10.1, h10.2, h11.1, h11.2, h12.1, h12.2]

/-- **Migration eventually equal to `1 / log α`**: the fixation time converges in distribution. -/
private theorem case3 (hm : IsMigrationModel b ρ) (hμ : ∀ᶠ α in atTop, 0 < μ α)
    (hX : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) ∧
      IsFounderSolution α (μ α) b ρ ι (ℱ α) (P α) (X α))
    (hμ1 : μ =ᶠ[atTop] fun α => 1 / Real.log α) {Ω' : Type} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {E : Fin d → Ω' → ℝ} (hP' : IsProbabilityMeasure P') (hE : iIndepFun E P')
    (hE1 : ∀ j, P'.map (E j) = expMeasure 1) (g : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun α => ∫ ω, g (α / Real.log α * fixationTime (X α) ω) ∂(P α)) atTop
      (𝓝 (∫ ω, g (1 + (randomEpidemicTime (forwardRate b ρ) ρ ι
        (fun j => ENNReal.ofReal (E j ω))).toReal) ∂P')) := by
  obtain ⟨c, B, hR⟩ := exists_run hm hμ hX
  have h : Slow c B b ρ μ ℱ P X := ⟨hR, hμ1, hX.mono fun α h => h.2.1.2.1⟩
  have hEm : ∀ j, AEMeasurable (E j) P' := fun j => by
    by_contra h1
    have h2 := hE1 j
    have h3 := Measure.map_of_not_aemeasurable_of_ne_zero h1 (IsProbabilityMeasure.ne_zero P')
    rw [h3] at h2
    have h4 : (expMeasure 1) {(Classical.ofNonempty : ℝ)} = 0 := by
      unfold expMeasure gammaMeasure
      exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
    rw [← h2, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h4
    exact one_ne_zero h4
  have hlaw : P'.map (fun ω j => E j ω) = clk d := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hEm).1 hE]
    unfold clk
    congr 1
    funext j
    exact hE1 j
  have h1 := h.law hm (hX.mono fun α h => h.2.2) g
  have h2 : AEMeasurable (fun ω j => E j ω) P' := aemeasurable_pi_iff.2 hEm
  have hmg : Measurable fun e : Fin d → ℝ => g (1 + (randomEpidemicTime (forwardRate b ρ) ρ ι
      fun j => ENNReal.ofReal (e j)).toReal) :=
    g.continuous.measurable.comp (measurable_const.add (meas_epi (forwardRate b ρ) ρ ι))
  rw [← hlaw, integral_map h2 hmg.aestronglyMeasurable] at h1
  exact h1

end Final4

set_option linter.unusedVariables false in
/-- **Fixation time of a strongly beneficial allele across colonies** (Theorem 2). Let `b` and
`ρ` form a migration model, let `ι` be a colony and let `μ(α) > 0` for large `α`. For large `α`,
let `X α` be a solution of (2.5) with selection `α`, migration `μ(α)` and founder in colony `ι`
under the probability measure `P α`, with fixation time `T_fix`. Write `a` for the forward rates
`a(i, j) = ρ_j b(j, i) / ρ_i`. As `α → ∞`:

1. if `μ ∈ Θ(α)`, then `(α / log α) T_fix → 2` in probability;
2. if `μ ∈ Θ(α^γ)` with `γ ∈ [0, 1]`, then `(α / log α) T_fix → 2 + S_{𝓘^{ι,γ}}` in probability,
   where `S_{𝓘^{ι,γ}}` is the fixation time of the deterministic epidemic on the graph of `a`
   (equal to `(1 - γ) Δ_ι` by `deterministicEpidemicTime_eq`);
3. if `μ(α) = 1 / log α` for large `α`, then for every probability measure `P'` and independent
   exponential variables `E_j` of rate `1` under `P'`, `(α / log α) T_fix` converges in
   distribution to `1 + S_{𝓙^ι}`, where `S_{𝓙^ι}` is the fixation time of the random epidemic on
   the graph of `a` driven by the clocks `E_j`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5 and Theorem 2. -/
public theorem fixationTime_asymptotics {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} (hm : IsMigrationModel b ρ) {ι : Fin d}
    {μ : ℝ → ℝ} (hμ : ∀ᶠ α in atTop, 0 < μ α) {P : ℝ → Measure Ω}
    {ℱ : ℝ → Filtration ℝ≥0 mΩ} {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ}
    (hX : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) ∧
      IsFounderSolution α (μ α) b ρ ι (ℱ α) (P α) (X α)) :
    ((μ =Θ[atTop] fun α => α) → ∀ ε > 0,
      Tendsto (fun α => P α {ω | ε ≤ |α / Real.log α * fixationTime (X α) ω - 2|}) atTop
        (𝓝 0)) ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, (μ =Θ[atTop] fun α => α ^ γ) → ∀ ε > 0,
      Tendsto (fun α => P α {ω | ε ≤ |α / Real.log α * fixationTime (X α) ω -
        (2 + deterministicEpidemicTime (forwardRate b ρ) ι γ)|}) atTop (𝓝 0)) ∧
    ((μ =ᶠ[atTop] fun α => 1 / Real.log α) →
      ∀ (Ω' : Type) (m' : MeasurableSpace Ω') (P' : Measure Ω') (E : Fin d → Ω' → ℝ),
        IsProbabilityMeasure P' → iIndepFun E P' → (∀ j, P'.map (E j) = expMeasure 1) →
        ∀ g : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun α => ∫ ω, g (α / Real.log α * fixationTime (X α) ω) ∂(P α)) atTop
            (𝓝 (∫ ω, g (1 + (randomEpidemicTime (forwardRate b ρ) ρ ι
              (fun j => ENNReal.ofReal (E j ω))).toReal) ∂P'))) := by
  refine ⟨fun h ε hε => ?_, fun γ hγ h ε hε => cases12 hm hμ hX hγ h hε, ?_⟩
  · have h1 : μ =Θ[atTop] fun α => α ^ (1 : ℝ) := by simpa only [Real.rpow_one] using h
    have h2 := cases12 hm hμ hX (γ := 1) ⟨zero_le_one, le_rfl⟩ h1 hε
    rw [deterministicEpidemicTime_eq (hm.forwardRate.irreducible ι) le_rfl] at h2
    simpa only [sub_self, zero_mul, add_zero] using h2
  · intro h Ω' _ P' E hP' hE hE1 g
    exact case3 hm hμ hX h hP' hE hE1 g

end WantedExt.Biology.PopulationGenetics.StructuredSweepFixationWanted
