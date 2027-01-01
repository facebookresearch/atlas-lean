/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Power

/-!
# Oscillations over short time intervals

For a localized process in a scaling regime, use finitely many times first. At the first large
deviation from the initial value of the interval, the weighted second moment estimate controls
the probability of being close to the initial value at the endpoint. The terminal fourth moment
then bounds the crossing probability. Right local constancy lets us pass from finite sets to
the entire interval.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching.Regime

noncomputable section

variable (R : Regime) {K : ℕ} {s u t d C : ℝ}

/-- A deviation strictly greater than `2 * d` from the frequency at `s`, observed
at some time in `U`. -/
def crossing (K : ℕ) (s d : ℝ) (U : Set ℝ) : Set (Sample (ℕ × ℕ)) :=
  {ω | ∃ u ∈ U, 2 * d < |R.localized K u ω - R.localized K s ω|}

private lemma measurable_crossing (K : ℕ) (s d : ℝ) {U : Set ℝ} (h : U.Countable) :
    MeasurableSet (R.crossing K s d U) := by
  have he : R.crossing K s d U =
      ⋃ u ∈ U, {ω | 2 * d < |R.localized K u ω - R.localized K s ω|} := by
    ext; simp [crossing]
  rw [he]
  exact MeasurableSet.biUnion h fun u _ => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((R.measurable_localized K u).sub (R.measurable_localized K s)))

private lemma first_weight (K : ℕ) (d : ℝ) (hs : s ≤ u) (U : Finset ℝ)
    (hU : ∀ v ∈ U, v < u) :
    R.PastWeight K u ((R.crossing K s d {u} \ R.crossing K s d U).indicator (fun _ => 1)) := by
  classical
  let r : Option (Option U) → ℝ := fun i => Option.elim i s fun j => Option.elim j u Subtype.val
  let G (z : Option (Option U) → ℝ) := if 2 * d < |z (some none) - z none| ∧
    ¬ ∃ v : U, 2 * d < |z (some (some v)) - z none| then (1 : ℝ) else 0
  have hr : ∀ i, r i ≤ u := by
    rintro (_ | _ | v)
    · exact hs
    · exact le_rfl
    · exact (hU _ v.2).le
  have he : (R.crossing K s d {u} \ R.crossing K s d U).indicator (fun _ => (1 : ℝ)) =
      R.past K r G := by
    funext ω
    simp [Set.indicator, crossing, past, G, r, Option.elim]
  rw [he]
  exact pastWeight_of_finite hr (fun z _ => by unfold G; split <;> simp)

variable {R}

private lemma return_bound (hd : 0 < d) (hsu : s ≤ u)
    (hc : 0 < C) (ht : (t - s) * C ≤ d ^ 2 / 2)
    {A : Set (Sample (ℕ × ℕ))} (hA : MeasurableSet A)
    (hW : R.PastWeight K u (A.indicator (fun _ => 1)))
    (hA' : A ⊆ R.crossing K s d {u})
    (h₂ : ∀ W, R.PastWeight K u W →
      (∫ ω, W ω * (R.localized K t ω - R.localized K u ω) ^ 2 ∂R.inputs K) ≤
        (t - u) * C * ∫ ω, W ω ∂R.inputs K) :
    (R.inputs K).real A * (d ^ 4 / 2) ≤
      ∫ ω in A, (R.localized K t ω - R.localized K s ω) ^ 4 ∂R.inputs K := by
  let X := R.localized K
  have hm := h₂ _ hW
  have heq (ω) : A.indicator (fun _ => (1 : ℝ)) ω * (R.localized K t ω - R.localized K u ω) ^ 2 =
      A.indicator (fun v => (R.localized K t v - R.localized K u v) ^ 2) ω := by
    by_cases h : ω ∈ A <;> simp [h]
  simp only [heq, integral_indicator hA, setIntegral_const,
    smul_eq_mul, mul_one] at hm
  have hi := (R.integrable_increment K s t 4).integrableOn (s := A)
  have hj := (R.integrable_increment K u t 2).integrableOn (s := A)
  have he : (∫ _ω in A, d ^ 4 ∂R.inputs K) ≤
      ∫ ω in A, (X t ω - X s ω) ^ 4 + d ^ 2 * (X t ω - X u ω) ^ 2 ∂R.inputs K := by
    refine setIntegral_mono_on (integrable_const _) (hi.add (hj.const_mul _)) hA fun ω hω => ?_
    obtain ⟨v, hv', hv⟩ := hA' hω
    have heq : v = u := hv'
    subst v
    rcases le_total d |X t ω - X s ω| with h | h
    · have hh := pow_le_pow_left₀ hd.le h 4
      rw [Even.pow_abs (by decide : Even 4)] at hh
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    have hh : d ≤ |X t ω - X u ω| := by
      change 2 * d < |X u ω - X s ω| at hv
      linarith [abs_sub_le (X u ω) (X t ω) (X s ω), abs_sub_comm (X t ω) (X u ω)]
    have hh' := pow_le_pow_left₀ hd.le hh 2
    rw [sq_abs] at hh'
    calc
      d ^ 4 = d ^ 2 * d ^ 2 := by ring
      _ ≤ d ^ 2 * (X t ω - X u ω) ^ 2 := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  rw [setIntegral_const, smul_eq_mul, integral_add hi (hj.const_mul _), integral_const_mul] at he
  have ht' : (t - u) * C ≤ d ^ 2 / 2 := le_trans (by gcongr) ht
  have hh := mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_right ht' measureReal_nonneg)) (sq_nonneg d)
  linarith

private lemma finite_bound (hd : 0 < d) (hc : 0 < C)
    (ht : (t - s) * C ≤ d ^ 2 / 2)
    (h₂ : ∀ u ∈ Set.Icc s t, ∀ W, R.PastWeight K u W →
      (∫ ω, W ω * (R.localized K t ω - R.localized K u ω) ^ 2 ∂R.inputs K) ≤
        (t - u) * C * ∫ ω, W ω ∂R.inputs K)
    (U : Finset ℝ) (hU : ∀ u ∈ U, u ∈ Set.Icc s t) :
    (R.inputs K).real (R.crossing K s d U) * (d ^ 4 / 2) ≤
      ∫ ω in R.crossing K s d U, (R.localized K t ω - R.localized K s ω) ^ 4 ∂R.inputs K := by
  classical
  induction U using Finset.induction_on_max with
  | empty => simp [crossing]
  | insert u U hu ih =>
    have hm := R.measurable_crossing K s d (Set.countable_singleton u)
    have hm' := R.measurable_crossing K s d U.countable_toSet
    have hu' := hU u (Finset.mem_insert_self ..)
    let A := R.crossing K s d {u} \ R.crossing K s d U
    have he : R.crossing K s d (↑(insert u U) : Set ℝ) = R.crossing K s d U ∪ A := by
      ext ω
      simp [A, crossing, or_and_right, exists_or, or_comm]
    have hj : Disjoint (R.crossing K s d U) A := Set.disjoint_sdiff_right
    have hi := R.integrable_increment K s t 4
    have hA : MeasurableSet A := hm.diff hm'
    rw [he, measureReal_union hj hA, add_mul,
      setIntegral_union hj hA hi.integrableOn hi.integrableOn]
    exact add_le_add (ih (fun v hv => hU _ (Finset.mem_insert_of_mem hv)))
      (return_bound hd hu'.1 hc ht hA (R.first_weight K d hu'.1 U hu)
        Set.sdiff_subset (h₂ u hu'))

private def observations (s t : ℝ) := Set.Icc s t ∩ insert t (Set.range fun q : ℚ => (q : ℝ))

private lemma countable_observations (s t : ℝ) : (observations s t).Countable :=
  ((Set.countable_range _).insert t).mono Set.inter_subset_right

private lemma crossing_eq (R : Regime) (K : ℕ) (s t d : ℝ) :
    R.crossing K s d (Set.Icc s t) = R.crossing K s d (observations s t) := by
  ext ω
  constructor
  · rintro ⟨u, hu, h⟩
    rcases hu.2.eq_or_lt with rfl | hut
    · exact ⟨u, ⟨hu, .inl rfl⟩, h⟩
    obtain ⟨v, huv, hv⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (R.localized_right K ω u)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min huv hut)
    obtain ⟨hqv, hqt⟩ := lt_min_iff.mp hq'
    refine ⟨q, ⟨⟨hu.1.trans hq.le, hqt.le⟩, .inr ⟨q, rfl⟩⟩, ?_⟩
    rwa [show R.localized K q ω = R.localized K u ω from hv ⟨hq.le, hqv⟩]
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu.1, h⟩

/-- For any regime, natural `K`, and real `s`, `t`, and `d`, the event that there exists a time
in `[s, t]` when the localized fraction differs from its value at `s` by more than `2 * d` in
absolute value is measurable. -/
lemma measurableSet_crossing (R : Regime) (K : ℕ) (s t d : ℝ) :
    MeasurableSet (R.crossing K s d (Set.Icc s t)) :=
  R.crossing_eq K s t d ▸ R.measurable_crossing K s d (countable_observations s t)

private lemma interval_bound (hd : 0 < d) (hc : 0 < C) (ht : (t - s) * C ≤ d ^ 2 / 2)
    (h₂ : ∀ u ∈ Set.Icc s t, ∀ W, R.PastWeight K u W →
      (∫ ω, W ω * (R.localized K t ω - R.localized K u ω) ^ 2 ∂R.inputs K) ≤
        (t - u) * C * ∫ ω, W ω ∂R.inputs K) :
    (R.inputs K).real (R.crossing K s d (Set.Icc s t)) * (d ^ 4 / 2) ≤
      ∫ ω, (R.localized K t ω - R.localized K s ω) ^ 4 ∂R.inputs K := by
  classical
  let V := observations s t
  have : Countable V := (countable_observations s t).to_subtype
  let E (U : Finset V) := R.crossing K s d ↑(U.image Subtype.val)
  have he : R.crossing K s d V = ⋃ U, E U := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, hu'⟩
      exact ⟨{⟨u, hu⟩}, u, Finset.mem_image.mpr ⟨⟨u, hu⟩, by simp, rfl⟩, hu'⟩
    · rintro ⟨U, u, hu, hu'⟩
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨v, v.property, hu'⟩
  have hm : Monotone E := by
    rintro U U' h ω ⟨u, hu, h'⟩
    exact ⟨u, Finset.image_mono _ h hu, h'⟩
  rw [crossing_eq, he]
  apply le_of_tendsto (((ENNReal.tendsto_toReal (measure_ne_top (R.inputs K) _)).comp
    (tendsto_measure_iUnion_atTop hm)).mul_const (d ^ 4 / 2))
  refine .of_forall fun U => le_trans
    (finite_bound hd hc ht h₂ (U.image Subtype.val) ?_) ?_
  · intro u hu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    exact v.property.1
  · exact setIntegral_le_integral (R.integrable_increment K s t 4)
      (.of_forall fun _ => by dsimp; positivity)

/-- There exists a constant `C > 0` depending only on the regime such that, for every `d > 0`
and `ε > 0`, all sufficiently large capacities satisfy the displayed crossing probability
bound simultaneously on all intervals `0 ≤ s ≤ t` of length at most `d² / (2 C)`. -/
theorem crossing_bound (R : Regime) :
    ∃ C : ℝ, 0 < C ∧ ∀ d ε : ℝ, 0 < d → 0 < ε → ∀ᶠ K in atTop,
      ∀ s t, 0 ≤ s → s ≤ t → (t - s) * C ≤ d ^ 2 / 2 →
      (R.inputs K).real (R.crossing K s d (Set.Icc s t)) * (d ^ 4 / 2) ≤
        (t - s) * (C * (t - s) + ε) := by
  obtain ⟨C, hc, h₂, h₄⟩ := R.increment_moments
  refine ⟨C, hc, fun d ε hd hε => ?_⟩
  filter_upwards [h₂, h₄ ε hε] with K hk hl
  intro s t hs hst ht
  exact (interval_bound hd hc ht (fun u hu W hw => hk u t W hw (hs.trans hu.1) hu.2)).trans
    (hl s t hs hst)

end

end MathlibExt.Probability.LogisticBranching.Regime
