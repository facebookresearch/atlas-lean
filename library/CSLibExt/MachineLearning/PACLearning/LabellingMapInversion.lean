/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.Occam
public import CSLibExt.MachineLearning.PACLearning.UniformBooleanExamples
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Learning by inverting the labelling map of a keyed family

A keyed Boolean family `F : κ → (Fin n → Bool) → Bool` with finitely many keys labels `m`
independent uniform inputs by a target key, and a randomized inverter maps the labelled sample
to a distribution on keys. `inversionEventProbability` is the probability of an event about the
target key, the inputs and the returned key, with the target key drawn from a prior.

`labelling_map_inverter_learns_wanted` bounds the probability that the returned key's function
has uniform prediction error above a threshold `ε`. For a deterministic inverter whose
probability of disagreeing with some example is at most `η` for every target key, it shows that
the learner returning the inverter's function satisfies `LearnsUniformExamples` for the class of
the family's functions, with failure bound `η + |κ| (1 - ε)^m`.

## Implementation notes

If the returned key's function has error above `ε` against the target and agrees with every
example, it is a member, with error above `ε`, of the version space at the labelled sample of
the finite class of the family's functions. The finite-class Occam bound
`pi_exists_bad_consistent_le`, applied to the uniform input law labelled by the target, bounds
the probability of that event by `|κ| (1 - ε)^m` (truncated subtraction), for every target key;
averaging over the prior gives the first bound.
-/

@[expose] public section

namespace Cslib.LabellingMapInversionWanted

open MeasureTheory Cslib.MachineLearning.PACLearning
open scoped ENNReal NNReal

/-- Probability of an event after drawing a target key from `ρ`, sampling `m` independent
uniform inputs, and applying `I` to the sample labelled by that target. On the finite key
space, `PMF.toOuterMeasure` assigns each event the sum of its key probabilities. -/
noncomputable def inversionEventProbability {κ : Type*} [Fintype κ] {n m : ℕ}
    (F : κ → (Fin n → Bool) → Bool)
    (I : LabeledSample (Fin n → Bool) Bool m → PMF κ) (ρ : PMF κ)
    (event : κ → (Fin m → Fin n → Bool) → κ → Prop) : ℝ≥0∞ :=
  ∑ K, ρ K * ∫⁻ s : Fin m → Fin n → Bool,
    (I fun i => (s i, F K (s i))).toOuterMeasure {K' | event K s K'}
      ∂(Measure.pi fun _ : Fin m =>
        Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool)))

-- Under `m` uniform inputs labelled by the target `F K`, some key whose function has error
-- above `ε` against `F K` agrees with every example with probability at most `|κ| (1 - ε)^m`:
-- the finite-class Occam bound for the law of a labelled input and the class of the `F k`.
private theorem pi_exists_bad_agreeing_le {κ : Type*} [Fintype κ] {n : ℕ} (m : ℕ)
    (F : κ → (Fin n → Bool) → Bool) (K : κ) (ε : ℝ≥0∞) :
    Measure.pi (fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool)))
        {s | ∃ K', ε < trueError (Measure.uniformOfFinset Finset.univ) (F K) (F K') ∧
          ∀ i, F K' (s i) = F K (s i)} ≤
      (Fintype.card κ : ℝ≥0∞) * (1 - ε) ^ m := by
  classical
  set μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool)) with hμ
  have : IsProbabilityMeasure μ := by
    have hC : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 Finset.univ_nonempty)
    refine ⟨?_⟩
    rw [hμ, Measure.uniformOfFinset_apply]
    simpa using ENNReal.div_self hC (ENNReal.natCast_ne_top _)
  set g : (Fin n → Bool) → (Fin n → Bool) × Bool := fun x => (x, F K x)
  have hgm : Measurable g := Measurable.of_discrete
  set H : Finset ((Fin n → Bool) → Bool) := Finset.univ.image F
  have hmeas : ∀ h ∈ H, MeasurableSet {p : (Fin n → Bool) × Bool | h p.1 ≠ p.2} :=
    fun _ _ => MeasurableSet.of_discrete
  have hprod := Measure.pi_map_pi (μ := fun _ : Fin m => μ) (f := fun _ => g)
    (fun _ => hgm.aemeasurable)
  calc Measure.pi (fun _ : Fin m => μ)
        {s | ∃ K', ε < trueError μ (F K) (F K') ∧ ∀ i, F K' (s i) = F K (s i)}
      ≤ Measure.pi (fun _ : Fin m => μ) ((fun s i => g (s i)) ⁻¹'
          {S | ∃ h ∈ VersionSpace (H : ConceptClass (Fin n → Bool) Bool) S,
            ε < error (μ.map g) h}) := by
        refine measure_mono ?_
        rintro s ⟨K', hbad, hcons⟩
        refine ⟨F K', ⟨Finset.mem_coe.2 (Finset.mem_image_of_mem F (Finset.mem_univ K')),
          hcons⟩, ?_⟩
        exact hbad.trans_eq (trueError_eq_error_map μ Measurable.of_discrete (F K')
          MeasurableSet.of_discrete)
    _ = Measure.pi (fun _ : Fin m => μ.map g)
          {S | ∃ h ∈ VersionSpace (H : ConceptClass (Fin n → Bool) Bool) S,
            ε < error (μ.map g) h} := by
        rw [← hprod, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    _ ≤ H.card * (1 - ε) ^ m := pi_exists_bad_consistent_le (μ.map g) H hmeas m ε
    _ ≤ Fintype.card κ * (1 - ε) ^ m := by
        gcongr
        exact_mod_cast Finset.card_image_le.trans_eq Finset.card_univ

-- The first bound, for every prior `ρ`: a returned key with error above `ε` either disagrees
-- with some example, or the event of `pi_exists_bad_agreeing_le` holds for the target.
private theorem inversionEventProbability_bad_le {κ : Type*} [Fintype κ] {n m : ℕ}
    (F : κ → (Fin n → Bool) → Bool) (I : LabeledSample (Fin n → Bool) Bool m → PMF κ)
    (ρ : PMF κ) (ε : ℝ≥0) :
    inversionEventProbability F I ρ (fun K _ K' =>
        (ε : ℝ≥0∞) < trueError (Measure.uniformOfFinset Finset.univ) (F K) (F K')) ≤
      inversionEventProbability F I ρ (fun K s K' => ∃ i, F K' (s i) ≠ F K (s i)) +
        (Fintype.card κ : ℝ≥0∞) * (1 - (ε : ℝ≥0∞)) ^ m := by
  set μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))
  set c := (Fintype.card κ : ℝ≥0∞) * (1 - (ε : ℝ≥0∞)) ^ m
  -- `E K`: some key whose function has error above `ε` against `F K` agrees with the sample.
  let E : κ → Set (Fin m → Fin n → Bool) := fun K =>
    {s | ∃ K', (ε : ℝ≥0∞) < trueError μ (F K) (F K') ∧ ∀ i, F K' (s i) = F K (s i)}
  have hpoint (K : κ) (s : Fin m → Fin n → Bool) :
      (I fun i => (s i, F K (s i))).toOuterMeasure
          {K' | (ε : ℝ≥0∞) < trueError μ (F K) (F K')} ≤
        (I fun i => (s i, F K (s i))).toOuterMeasure {K' | ∃ i, F K' (s i) ≠ F K (s i)} +
          (E K).indicator 1 s := by
    set p := I fun i => (s i, F K (s i))
    calc p.toOuterMeasure {K' | (ε : ℝ≥0∞) < trueError μ (F K) (F K')}
        ≤ p.toOuterMeasure ({K' | ∃ i, F K' (s i) ≠ F K (s i)} ∪
            {K' | (ε : ℝ≥0∞) < trueError μ (F K) (F K') ∧ ∀ i, F K' (s i) = F K (s i)}) := by
          refine measure_mono fun K' hK' => ?_
          by_cases h : ∃ i, F K' (s i) ≠ F K (s i)
          · exact Or.inl h
          · exact Or.inr ⟨hK', fun i => not_not.1 fun hi => h ⟨i, hi⟩⟩
      _ ≤ p.toOuterMeasure {K' | ∃ i, F K' (s i) ≠ F K (s i)} +
            p.toOuterMeasure
              {K' | (ε : ℝ≥0∞) < trueError μ (F K) (F K') ∧ ∀ i, F K' (s i) = F K (s i)} :=
          measure_union_le _ _
      _ ≤ p.toOuterMeasure {K' | ∃ i, F K' (s i) ≠ F K (s i)} + (E K).indicator 1 s := by
          gcongr
          by_cases hs : s ∈ E K
          · rw [Set.indicator_of_mem hs, Pi.one_apply]
            exact (measure_mono (Set.subset_univ _)).trans
              ((p.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)).le
          · have hempty : {K' | (ε : ℝ≥0∞) < trueError μ (F K) (F K') ∧
                ∀ i, F K' (s i) = F K (s i)} = ∅ :=
              Set.eq_empty_of_forall_notMem fun K' hK' => hs ⟨K', hK'⟩
            rw [Set.indicator_of_notMem hs, hempty, measure_empty]
  have hint (K : κ) :
      ∫⁻ s, (I fun i => (s i, F K (s i))).toOuterMeasure
          {K' | (ε : ℝ≥0∞) < trueError μ (F K) (F K')} ∂(Measure.pi fun _ : Fin m => μ) ≤
        ∫⁻ s, (I fun i => (s i, F K (s i))).toOuterMeasure {K' | ∃ i, F K' (s i) ≠ F K (s i)}
            ∂(Measure.pi fun _ : Fin m => μ) + c := by
    calc _ ≤ ∫⁻ s, ((I fun i => (s i, F K (s i))).toOuterMeasure
              {K' | ∃ i, F K' (s i) ≠ F K (s i)} + (E K).indicator 1 s)
            ∂(Measure.pi fun _ : Fin m => μ) := lintegral_mono fun s => hpoint K s
      _ = ∫⁻ s, (I fun i => (s i, F K (s i))).toOuterMeasure
              {K' | ∃ i, F K' (s i) ≠ F K (s i)} ∂(Measure.pi fun _ : Fin m => μ) +
            Measure.pi (fun _ : Fin m => μ) (E K) := by
          rw [lintegral_add_right _ (measurable_one.indicator MeasurableSet.of_discrete),
            lintegral_indicator_one MeasurableSet.of_discrete]
      _ ≤ _ := by
          gcongr
          exact pi_exists_bad_agreeing_le m F K ε
  have hρ : ∑ K, ρ K = 1 := by
    rw [← tsum_fintype (L := .unconditional _)]
    exact ρ.tsum_coe
  calc inversionEventProbability F I ρ _
      = ∑ K, ρ K * ∫⁻ s, (I fun i => (s i, F K (s i))).toOuterMeasure
          {K' | (ε : ℝ≥0∞) < trueError μ (F K) (F K')} ∂(Measure.pi fun _ : Fin m => μ) := rfl
    _ ≤ ∑ K, ρ K * (∫⁻ s, (I fun i => (s i, F K (s i))).toOuterMeasure
          {K' | ∃ i, F K' (s i) ≠ F K (s i)} ∂(Measure.pi fun _ : Fin m => μ) + c) :=
        Finset.sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (hint K) zero_le
    _ = inversionEventProbability F I ρ (fun K s K' => ∃ i, F K' (s i) ≠ F K (s i)) + c := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hρ, one_mul]
        rfl

-- For `δ > 0` and `log N + log (1 / δ) ≤ ε m`, `N (1 - ε)^m ≤ δ`, through `(1 - ε)^m ≤ exp (-ε m)`.
private theorem natCast_mul_one_sub_pow_le {N m : ℕ} {ε δ : ℝ≥0} (hδ : 0 < δ)
    (h : Real.log N + Real.log (1 / (δ : ℝ)) ≤ (ε : ℝ) * m) :
    (N : ℝ≥0∞) * (1 - (ε : ℝ≥0∞)) ^ m ≤ δ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hδ' : (0 : ℝ) < δ := hδ
  have hexp := one_sub_ofReal_pow_le_ofReal_exp ε.coe_nonneg m
  rw [ENNReal.ofReal_coe_nnreal] at hexp
  calc (N : ℝ≥0∞) * (1 - (ε : ℝ≥0∞)) ^ m
      ≤ N * ENNReal.ofReal (Real.exp (-((ε : ℝ) * m))) := by gcongr
    _ = ENNReal.ofReal (N * Real.exp (-((ε : ℝ) * m))) := by
        rw [ENNReal.ofReal_mul hN'.le, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal δ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (N : ℝ) * Real.exp (-((ε : ℝ) * m))
            ≤ N * Real.exp (-(Real.log N + Real.log (1 / (δ : ℝ)))) := by gcongr
          _ = δ := by
            rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hN',
              Real.exp_log (one_div_pos.2 hδ'), one_div, inv_inv, ← mul_assoc,
              mul_inv_cancel₀ hN'.ne', one_mul]
    _ = δ := ENNReal.ofReal_coe_nnreal

-- With a point-mass prior at `K` and an inverter returning `J S` with probability one, an
-- event's probability is the probability of the inputs on which the returned key satisfies it.
private theorem inversionEventProbability_pure {κ : Type*} [Fintype κ] {n m : ℕ}
    (F : κ → (Fin n → Bool) → Bool) (I : LabeledSample (Fin n → Bool) Bool m → PMF κ)
    (J : LabeledSample (Fin n → Bool) Bool m → κ) (hIJ : ∀ S, I S = PMF.pure (J S)) (K : κ)
    (event : κ → (Fin m → Fin n → Bool) → κ → Prop) :
    inversionEventProbability F I (PMF.pure K) event =
      Measure.pi (fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool)))
        {s | event K s (J fun i => (s i, F K (s i)))} := by
  classical
  rw [inversionEventProbability, Finset.sum_eq_single K
    (fun K₀ _ hK₀ => by rw [PMF.pure_apply_of_ne _ _ hK₀, zero_mul])
    (fun h => absurd (Finset.mem_univ K) h), PMF.pure_apply_self, one_mul]
  calc _ = ∫⁻ s, {s | event K s (J fun i => (s i, F K (s i)))}.indicator 1 s
          ∂(Measure.pi fun _ : Fin m =>
            Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))) := by
        refine lintegral_congr fun s => ?_
        rw [hIJ, PMF.toOuterMeasure_pure_apply]
        by_cases h : event K s (J fun i => (s i, F K (s i))) <;> simp [h]
    _ = _ := lintegral_indicator_one MeasurableSet.of_discrete

-- The statement names the hypothesis `hδ : 0 < δ` without referring to it inside the statement,
-- which the unused-variables linter reports; the proof uses it.
set_option linter.unusedVariables false in
/-- **Learning by inverting the labelling map (Occam form).** For a finite keyed Boolean
family `F` and any randomized inverter `I`, the probability that its returned hypothesis has
uniform prediction error above `ε ≥ 0` is at most its sample-inconsistency probability plus
`|κ| (1 - ε)^m`. If `δ > 0` and `log |κ| + log (1 / δ) ≤ ε m`, the latter term can be replaced
by `δ`. Both bounds hold for every prior `ρ`; `ρ = PMF.pure K` gives the fixed-target bounds.
There is no running-time or consistency assumption on `I`, and `F` need not be injective.

Subtraction is truncated in `ℝ≥0∞`, as in `pi_exists_bad_consistent_le`: it agrees with the
usual expression for `ε ≤ 1` and preserves the statement for all nonnegative thresholds.
The positivity of `δ` is the domain condition for the logarithmic refinement. The final
conjunct records the deterministic instance using the existing `LearnsUniformExamples` API:
a uniform inconsistency bound `η` gives failure bound `η + |κ| (1 - ε)^m`.

The inequality is derived here by applying the finite-class Occam bound
`pi_exists_bad_consistent_le` to the inverter's output; it is not credited to a theorem of the
background sources. Background: Avrim Blum, Merrick Furst, Michael Kearns and Richard J.
Lipton, "Cryptographic Primitives Based on Hard Learning Problems", CRYPTO 1993; Russell
Impagliazzo and Leonid A. Levin, "No Better Ways to Generate Hard NP Instances than Picking
Uniformly at Random", FOCS 1990, §5, Lemma 1 and Proposition 1, which estimate preimage mass
under a computational inversion hypothesis. -/
theorem labelling_map_inverter_learns_wanted {κ : Type*} [Fintype κ] (n m : ℕ)
    (F : κ → (Fin n → Bool) → Bool)
    (I : LabeledSample (Fin n → Bool) Bool m → PMF κ) (ρ : PMF κ) (ε : ℝ≥0) :
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))
    let bad : κ → (Fin m → Fin n → Bool) → κ → Prop :=
      fun K _ K' => (ε : ℝ≥0∞) < trueError μ (F K) (F K')
    let inconsistent : κ → (Fin m → Fin n → Bool) → κ → Prop :=
      fun K s K' => ∃ i, F K' (s i) ≠ F K (s i)
    (inversionEventProbability F I ρ bad ≤
      inversionEventProbability F I ρ inconsistent +
        (Fintype.card κ : ℝ≥0∞) * (1 - (ε : ℝ≥0∞)) ^ m) ∧
    (∀ (δ : ℝ≥0) (hδ : 0 < δ),
      Real.log (Fintype.card κ) + Real.log (1 / (δ : ℝ)) ≤ (ε : ℝ) * m →
      inversionEventProbability F I ρ bad ≤
        inversionEventProbability F I ρ inconsistent + (δ : ℝ≥0∞)) ∧
    (∀ (J : LabeledSample (Fin n → Bool) Bool m → κ) (η : ℝ≥0),
      (∀ S, I S = PMF.pure (J S)) →
      (∀ K, inversionEventProbability F I (PMF.pure K) inconsistent ≤ (η : ℝ≥0∞)) →
      LearnsUniformExamples (fun S => F (J S)) (Set.range F) ε
        (η + (Fintype.card κ : ℝ≥0) * (1 - ε) ^ m)) := by
  dsimp only
  have hbound := inversionEventProbability_bad_le F I ρ ε
  refine ⟨hbound, fun δ hδ hlog => hbound.trans ?_, fun J η hIJ hη => ?_⟩
  · gcongr
    exact natCast_mul_one_sub_pow_le hδ hlog
  · rintro _ ⟨K, rfl⟩
    have hK := inversionEventProbability_bad_le F I (PMF.pure K) ε
    rw [inversionEventProbability_pure F I J hIJ K (fun K _ K' =>
      (ε : ℝ≥0∞) < trueError (Measure.uniformOfFinset Finset.univ) (F K) (F K'))] at hK
    calc _ ≤ _ := hK
      _ ≤ (η : ℝ≥0∞) + (Fintype.card κ : ℝ≥0∞) * (1 - (ε : ℝ≥0∞)) ^ m := by
          gcongr
          exact hη K
      _ = _ := by norm_cast

end Cslib.LabellingMapInversionWanted
