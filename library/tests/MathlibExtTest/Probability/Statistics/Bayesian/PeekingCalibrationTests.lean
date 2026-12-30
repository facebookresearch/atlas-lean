/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Bayesian.PeekingCalibration
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.NormNum

/-!
# Tests for posterior chances under peeking

The model: a parameter $a$ or $b$ with prior $1/2$ each, and two coin tosses, independent given the
parameter, with head probability $1/2$ under $a$ and $3/4$ under $b$; the filtration of the tosses;
the event $E$ that the parameter is $b$; the stopping time that stops after the first toss if it is
a head and after the second otherwise. The posterior chances of $b$ are computed exactly: $3/5$
after a head, $1/3$ after a tail, and $9/13$, $3/7$, $3/7$, $1/5$ after two tosses.

* The hypotheses of the calibration inequality hold, and it applies at the level $3/5$.
* Calibrated on average over the prior: the rule declares $b$ (posterior chance at least $3/5$) with
  probability $5/8$, and $b$ holds and is declared with probability $3/8$, a share $3/5$.
* Not calibrated for a fixed parameter: when the parameter is $a$, the rule declares $b$ in half of
  the runs, while the rule that looks only after two tosses declares $b$ in a quarter of them.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Probability.PeekingCalibration

open MeasureTheory MathlibExt.Probability.PeekingCalibration

-- outcomes: the parameter (true for `b`) and two coin tosses
local notation "Ω" => Bool × Bool × Bool

-- the chance of a head under each parameter
private noncomputable def q (θ x : Bool) : ℝ :=
  if θ then (if x then 3 / 4 else 1 / 4) else 1 / 2

-- the weight of an outcome: prior 1/2, two independent tosses
private noncomputable def w (ω : Ω) : ℝ := 1 / 2 * q ω.1 ω.2.1 * q ω.1 ω.2.2

private lemma w_nonneg (ω : Ω) : 0 ≤ w ω := by
  rcases ω with ⟨_ | _, _ | _, _ | _⟩ <;> norm_num [w, q]

private lemma w_pos (ω : Ω) : 0 < w ω := by
  rcases ω with ⟨_ | _, _ | _, _ | _⟩ <;> norm_num [w, q]

private lemma sum_w : ∑ ω, w ω = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [w, q]

private noncomputable def law : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (w ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => w_nonneg ω, sum_w, ENNReal.ofReal_one])

private noncomputable def μ : Measure Ω := law.toMeasure

private instance : IsProbabilityMeasure μ := by
  unfold μ
  infer_instance

private lemma real_singleton (ω : Ω) : μ.real {ω} = w ω := by
  rw [measureReal_def, μ, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton ω), law,
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (w_nonneg ω)]

-- integrals are weighted sums
private lemma integral_eq_sum (f : Ω → ℝ) : ∫ ω, f ω ∂μ = ∑ ω, w ω * f ω := by
  rw [integral_fintype Integrable.of_finite]
  simp [real_singleton]

private lemma real_eq_sum (s : Set Ω) [DecidablePred (· ∈ s)] :
    μ.real s = ∑ ω, w ω * (if ω ∈ s then 1 else 0) := by
  rw [← integral_indicator_one (Set.toFinite s).measurableSet, integral_eq_sum]
  simp [Set.indicator]

-- what has been observed after `k` tosses
private def obs (k : ℕ) (ω : Ω) : Option Bool × Option Bool :=
  (if 1 ≤ k then some ω.2.1 else none, if 2 ≤ k then some ω.2.2 else none)

-- the filtration of the observations
private def ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq k := MeasurableSpace.comap (obs k) ⊤
  mono' u v huv := by
    have h : obs u = (fun p : Option Bool × Option Bool =>
        ((if 1 ≤ u then p.1 else none), (if 2 ≤ u then p.2 else none))) ∘ obs v := by
      funext ω
      simp only [obs, Function.comp]
      congr 1
      · by_cases h1 : 1 ≤ u
        · simp [h1, show 1 ≤ v by omega]
        · simp [h1]
      · by_cases h2 : 2 ≤ u
        · simp [h2, show 2 ≤ v by omega]
        · simp [h2]
    change MeasurableSpace.comap (obs u) ⊤ ≤ MeasurableSpace.comap (obs v) ⊤
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' k := by
    intro s hs
    obtain ⟨t, -, rfl⟩ := hs
    exact (Set.toFinite _).measurableSet

-- stop after the first toss if it is a head, else after the second
private def τ (ω : Ω) : ℕ := if ω.2.1 then 1 else 2

private lemma isStoppingTime_τ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℕ)) := by
  intro u
  rcases u with _ | _ | u
  · have : {ω : Ω | (τ ω : WithTop ℕ) ≤ ((0 : ℕ) : WithTop ℕ)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, τ]
      split_ifs <;> norm_cast
    change MeasurableSet[ℱ 0] {ω : Ω | (τ ω : WithTop ℕ) ≤ ((0 : ℕ) : WithTop ℕ)}
    rw [this]
    exact @MeasurableSet.empty _ (ℱ 0)
  · refine ⟨{p | p.1 = some true}, trivial, ?_⟩
    ext ω
    simp [obs, τ]
    split_ifs <;> simp_all
  · have : {ω : Ω | (τ ω : WithTop ℕ) ≤ ((u + 1 + 1 : ℕ) : WithTop ℕ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, τ]
      split_ifs <;> norm_cast <;> omega
    change MeasurableSet[ℱ (u + 1 + 1)]
      {ω : Ω | (τ ω : WithTop ℕ) ≤ ((u + 1 + 1 : ℕ) : WithTop ℕ)}
    rw [this]
    exact @MeasurableSet.univ _ (ℱ (u + 1 + 1))

-- the event that the parameter is `b`
private abbrev E : Set Ω := {ω | ω.1 = true}

private lemma measurableSet_E : MeasurableSet E := (Set.toFinite _).measurableSet

-- every outcome has positive weight, so almost sure equality is equality
private lemma eq_of_ae_eq {f g : Ω → ℝ} (h : f =ᵐ[μ] g) (ω : Ω) : f ω = g ω := by
  by_contra hne
  have h0 : μ {ω' | ¬ f ω' = g ω'} = 0 := ae_iff.1 h
  have h1 : μ {ω} = 0 := measure_mono_null (fun x hx => by
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact hne) h0
  have h2 : μ.real {ω} = 0 := by rw [measureReal_def, h1, ENNReal.toReal_zero]
  rw [real_singleton] at h2
  exact (w_pos ω).ne' h2

-- a function of the observations whose weighted sums agree with those of `f` on every set of
-- observed values is the conditional expectation of `f`
private lemma condExp_eq {k : ℕ} {f g : Ω → ℝ} (hg : ∀ ω ω', obs k ω = obs k ω' → g ω = g ω')
    (hfib : ∀ y, ∑ ω, (if obs k ω = y then w ω * (g ω - f ω) else 0) = 0) (ω : Ω) :
    μ[f | ℱ k] ω = g ω := by
  refine (eq_of_ae_eq ?_ ω).symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) Integrable.of_finite
    (fun s _ _ => Integrable.of_finite.integrableOn) (fun s hs _ => ?_) ?_
  · obtain ⟨t, -, rfl⟩ := hs
    have hm : MeasurableSet (obs k ⁻¹' t) := (Set.toFinite _).measurableSet
    rw [← integral_indicator hm, ← integral_indicator hm, integral_eq_sum, integral_eq_sum,
      ← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_fiberwise Finset.univ (obs k)]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Finset.sum_filter]
    by_cases hy : y ∈ t
    · refine Eq.trans (Finset.sum_congr rfl fun ω _ => ?_) (hfib y)
      by_cases h : obs k ω = y
      · simp [Set.indicator, h, hy]
        ring
      · simp [h]
    · refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases h : obs k ω = y
      · simp [Set.indicator, h, hy]
      · simp [h]
  · let G : Option Bool × Option Bool → ℝ := fun y =>
      if h : ∃ ω, obs k ω = y then g h.choose else 0
    have hG : g = fun ω => G (obs k ω) := by
      funext ω
      have hex : ∃ ω', obs k ω' = obs k ω := ⟨ω, rfl⟩
      simp only [G, hex, dite_true]
      exact (hg _ _ hex.choose_spec).symm
    have hmeas : Measurable[ℱ k] (fun ω => G (obs k ω)) := fun s _ =>
      ⟨G ⁻¹' s, MeasurableSpace.measurableSet_top, rfl⟩
    rw [hG]
    exact hmeas.stronglyMeasurable.aestronglyMeasurable

-- the posterior chance of `b` after one toss
private lemma posterior_one (ω : Ω) :
    μ[E.indicator (fun _ => (1 : ℝ)) | ℱ 1] ω = if ω.2.1 then 3 / 5 else 1 / 3 := by
  refine condExp_eq (k := 1) (g := fun ω => if ω.2.1 then 3 / 5 else 1 / 3)
    (fun ω ω' h => ?_) (fun y => ?_) ω
  · simp only [obs, le_refl, ↓reduceIte, show ¬ (2 ≤ 1) by omega, Prod.mk.injEq,
      Option.some.injEq, and_true] at h
    simp only [h]
  · rcases y with ⟨_ | _ | _, _ | _ | _⟩ <;>
      simp [Fintype.sum_prod_type, obs, w, q, E, Set.indicator] <;> norm_num

-- the posterior chance of `b` after two tosses
private lemma posterior_two (ω : Ω) :
    μ[E.indicator (fun _ => (1 : ℝ)) | ℱ 2] ω =
      if ω.2.1 then (if ω.2.2 then 9 / 13 else 3 / 7) else (if ω.2.2 then 3 / 7 else 1 / 5) := by
  refine condExp_eq (k := 2) (g := fun ω =>
      if ω.2.1 then (if ω.2.2 then 9 / 13 else 3 / 7) else (if ω.2.2 then 3 / 7 else 1 / 5))
    (fun ω ω' h => ?_) (fun y => ?_) ω
  · simp only [obs, show 1 ≤ 2 by omega, le_refl, ↓reduceIte, Prod.mk.injEq,
      Option.some.injEq] at h
    simp only [h.1, h.2]
  · rcases y with ⟨_ | _ | _, _ | _ | _⟩ <;>
      simp [Fintype.sum_prod_type, obs, w, q, E, Set.indicator] <;> norm_num

-- the posterior chance of `b` when the rule stops
private lemma posterior_τ (ω : Ω) :
    μ[E.indicator (fun _ => (1 : ℝ)) | ℱ (τ ω)] ω =
      if ω.2.1 then 3 / 5 else (if ω.2.2 then 3 / 7 else 1 / 5) := by
  rcases ω with ⟨θ, _ | _, x⟩
  · simp only [τ, Bool.false_eq_true, ↓reduceIte]
    rw [posterior_two]
    simp
  · simp only [τ, ↓reduceIte]
    rw [posterior_one]
    simp

-- the rule declares `b` exactly when the first toss is a head
private lemma declared_eq :
    {ω : Ω | 3 / 5 ≤ μ[E.indicator (fun _ => (1 : ℝ)) | ℱ (τ ω)] ω} = {ω | ω.2.1 = true} := by
  ext ω
  simp only [Set.mem_ofPred_eq, posterior_τ]
  rcases ω with ⟨θ, _ | _, _ | _⟩ <;> norm_num

/-- The hypotheses are satisfied: on the model with prior $1/2$ on $\theta \in \{a, b\}$ and two
tosses with head probabilities $1/2$ and $3/4$, the rule that stops after a first head declares $b$
with a posterior chance of at least $3/5$, and $b$ holds on at least $3/5$ of the declared runs. -/
example : 3 / 5 * μ.real {ω : Ω | 3 / 5 ≤ μ[E.indicator (fun _ => (1 : ℝ)) | ℱ (τ ω)] ω} ≤
    μ.real (E ∩ {ω : Ω | 3 / 5 ≤ μ[E.indicator (fun _ => (1 : ℝ)) | ℱ (τ ω)] ω}) :=
  mul_measureReal_le_measureReal_inter ℱ measurableSet_E isStoppingTime_τ (n := 2)
    (fun ω => by simp only [τ]; split_ifs <;> omega) (3 / 5)

/-- Calibrated on average over the prior: the rule declares $b$ with probability $5/8$, and $b$
holds and is declared with probability $3/8$, a share $3/5$ of the declared runs. -/
example : μ.real {ω : Ω | 3 / 5 ≤ μ[E.indicator (fun _ => (1 : ℝ)) | ℱ (τ ω)] ω} = 5 / 8 ∧
    μ.real (E ∩ {ω : Ω | 3 / 5 ≤ μ[E.indicator (fun _ => (1 : ℝ)) | ℱ (τ ω)] ω}) = 3 / 8 := by
  rw [declared_eq]
  constructor
  · rw [real_eq_sum]
    simp [Fintype.sum_prod_type, w, q]
    norm_num
  · rw [real_eq_sum]
    simp [Fintype.sum_prod_type, w, q, E]
    norm_num

/-- Not calibrated for a fixed parameter: when the parameter is $a$ (probability $1/2$), the
peeking rule declares $b$ with probability $1/4$, half of the runs with parameter $a$, while the
rule that looks only after two tosses declares $b$ (posterior chance $9/13$ after two heads) with
probability $1/8$, a quarter of them. -/
example : μ.real {ω : Ω | ω.1 = false} = 1 / 2 ∧
    μ.real ({ω : Ω | ω.1 = false} ∩
      {ω | 3 / 5 ≤ μ[E.indicator (fun _ => (1 : ℝ)) | ℱ (τ ω)] ω}) = 1 / 4 ∧
    μ.real ({ω : Ω | ω.1 = false} ∩
      {ω | 3 / 5 ≤ μ[E.indicator (fun _ => (1 : ℝ)) | ℱ 2] ω}) = 1 / 8 := by
  have h2 : {ω : Ω | 3 / 5 ≤ μ[E.indicator (fun _ => (1 : ℝ)) | ℱ 2] ω} =
      {ω | ω.2.1 = true ∧ ω.2.2 = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, posterior_two]
    rcases ω with ⟨θ, _ | _, _ | _⟩ <;> norm_num
  rw [declared_eq, h2]
  refine ⟨?_, ?_, ?_⟩
  · rw [real_eq_sum]
    simp [Fintype.sum_prod_type, w, q]
    norm_num
  · rw [real_eq_sum]
    simp [Fintype.sum_prod_type, w, q]
    norm_num
  · rw [real_eq_sum]
    simp [Fintype.sum_prod_type, w, q]
    norm_num

end MathlibExtTest.Probability.PeekingCalibration
