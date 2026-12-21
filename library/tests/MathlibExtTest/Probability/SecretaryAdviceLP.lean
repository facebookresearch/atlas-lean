/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SecretaryAdviceLP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! # Tests for `MathlibExt.Probability.SecretaryAdviceLP` -/

namespace MathlibExtTest.Probability.SecretaryAdviceLP

open MathlibExt.Probability.SecretaryAdviceLP MathlibExt.Probability.SecretaryWithAdvice
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The model's rank orders have measurable singletons. -/
instance (n : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin n)) where
  measurableSet_singleton σ := MeasurableSpace.measurableSet_comap.mpr
    ⟨{fun i ↦ σ i}, measurableSet_singleton _, by
      ext τ
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ Equiv.ext (congrFun h), fun h ↦ h ▸ rfl⟩⟩

/-! ### Best so far and overall best -/

/-- Ranks `1, 0, 2` at positions `0, 1, 2`, with no advice. -/
abbrev x₃ : Arrival 3 Unit := (Equiv.swap 0 1, fun _ ↦ ())

/-- The candidate at position `0`, of rank `1`, is best so far. -/
example : IsBestSoFar 0 x₃ := by unfold IsBestSoFar; decide

/-- The candidate at position `1`, of rank `0`, is not best so far. -/
example : ¬ IsBestSoFar 1 x₃ := by unfold IsBestSoFar; decide

/-- The candidate at position `2`, of rank `2`, is best so far and the overall best. -/
example : IsBestSoFar 2 x₃ ∧ IsOverallBest 2 x₃ := by
  unfold IsBestSoFar IsOverallBest; decide

/-- The candidate at position `0`, of rank `1`, is not the overall best. -/
example : ¬ IsOverallBest 0 x₃ := by unfold IsOverallBest; decide

/-! ### Coefficients of the program for three candidates -/

/-- The arrival of three candidates with no advice whose ranks at positions `0, 1, 2` are given
by `σ`. -/
abbrev arr (σ : Equiv.Perm (Fin 3)) : Arrival 3 Unit := (σ, fun _ ↦ ())

/-- The uniform law on the rank orders `0 1 2`, `1 0 2` and `2 1 0` (ranks by position). -/
noncomputable def μ₃ : Measure (Arrival 3 Unit) :=
  (3 : ℝ≥0∞)⁻¹ • (Measure.dirac (arr 1) + Measure.dirac (arr (Equiv.swap 0 1)) +
    Measure.dirac (arr (Equiv.swap 0 2)))

lemma μ₃_apply (A : Set (Arrival 3 Unit)) :
    μ₃ A = 3⁻¹ * (A.indicator 1 (arr 1) + A.indicator 1 (arr (Equiv.swap 0 1)) +
      A.indicator 1 (arr (Equiv.swap 0 2))) := by
  simp [μ₃, Measure.dirac_apply, mul_add]

/-- The overall best sits at position `1` in none of the three orders. -/
lemma objectiveCoeff_μ₃_one : objectiveCoeff μ₃ 1 () = 0 := by
  have h₁ : arr 1 ∉ {x : Arrival 3 Unit | IsOverallBest 1 x ∧ x.2 1 = ()} := by
    simp only [Set.mem_ofPred_eq, IsOverallBest, and_true]; decide
  have h₂ : arr (Equiv.swap 0 1) ∉ {x : Arrival 3 Unit | IsOverallBest 1 x ∧ x.2 1 = ()} := by
    simp only [Set.mem_ofPred_eq, IsOverallBest, and_true]; decide
  have h₃ : arr (Equiv.swap 0 2) ∉ {x : Arrival 3 Unit | IsOverallBest 1 x ∧ x.2 1 = ()} := by
    simp only [Set.mem_ofPred_eq, IsOverallBest, and_true]; decide
  rw [objectiveCoeff, Measure.real, μ₃_apply, Set.indicator_of_notMem h₁,
    Set.indicator_of_notMem h₂, Set.indicator_of_notMem h₃]
  simp

/-- The overall best sits at position `2` in two of the three orders. -/
lemma objectiveCoeff_μ₃_two : objectiveCoeff μ₃ 2 () = 2 / 3 := by
  have h₁ : arr 1 ∈ {x : Arrival 3 Unit | IsOverallBest 2 x ∧ x.2 2 = ()} := by
    simp only [Set.mem_ofPred_eq, IsOverallBest, and_true]; decide
  have h₂ : arr (Equiv.swap 0 1) ∈ {x : Arrival 3 Unit | IsOverallBest 2 x ∧ x.2 2 = ()} := by
    simp only [Set.mem_ofPred_eq, IsOverallBest, and_true]; decide
  have h₃ : arr (Equiv.swap 0 2) ∉ {x : Arrival 3 Unit | IsOverallBest 2 x ∧ x.2 2 = ()} := by
    simp only [Set.mem_ofPred_eq, IsOverallBest, and_true]; decide
  rw [objectiveCoeff, Measure.real, μ₃_apply, Set.indicator_of_mem h₁, Set.indicator_of_mem h₂,
    Set.indicator_of_notMem h₃]
  norm_num [ENNReal.toReal_inv]

/-- The third candidate is best so far in the orders `0 1 2` and `1 0 2`, and the second candidate
is best so far in the first of them only, so `c(2, s, 1, s') = 1 / 2`. -/
lemma constraintCoeff_μ₃_two_one : constraintCoeff μ₃ 2 () 1 () = 1 / 2 := by
  set E := {x : Arrival 3 Unit | IsBestSoFar 2 x ∧ x.2 2 = ()}
  set F := {x : Arrival 3 Unit | IsBestSoFar 1 x ∧ x.2 1 = ()}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have e₁ : arr 1 ∈ E := by simp only [E, Set.mem_ofPred_eq, IsBestSoFar, and_true]; decide
  have e₂ : arr (Equiv.swap 0 1) ∈ E := by
    simp only [E, Set.mem_ofPred_eq, IsBestSoFar, and_true]; decide
  have e₃ : arr (Equiv.swap 0 2) ∉ E := by
    simp only [E, Set.mem_ofPred_eq, IsBestSoFar, and_true]; decide
  have f₁ : arr 1 ∈ E ∩ F := by
    simp only [E, F, Set.mem_inter_iff, Set.mem_ofPred_eq, IsBestSoFar, and_true]; decide
  have f₂ : arr (Equiv.swap 0 1) ∉ E ∩ F := by
    simp only [E, F, Set.mem_inter_iff, Set.mem_ofPred_eq, IsBestSoFar, and_true]; decide
  have f₃ : arr (Equiv.swap 0 2) ∉ E ∩ F := fun h ↦ e₃ h.1
  rw [constraintCoeff, Measure.real, cond_apply hE, μ₃_apply, μ₃_apply, Set.indicator_of_mem e₁,
    Set.indicator_of_mem e₂, Set.indicator_of_notMem e₃, Set.indicator_of_mem f₁,
    Set.indicator_of_notMem f₂, Set.indicator_of_notMem f₃]
  norm_num [ENNReal.toReal_inv]

/-- When the conditioning event is null, the constraint coefficient is `0`: under the order
`2 1 0` the third candidate is never best so far. -/
example : constraintCoeff (Measure.dirac (arr (Equiv.swap 0 2))) 2 () 1 () = 0 := by
  have h : (Measure.dirac (arr (Equiv.swap 0 2)))
      {x : Arrival 3 Unit | IsBestSoFar 2 x ∧ x.2 2 = ()} = 0 := by
    have e : arr (Equiv.swap 0 2) ∉ {x : Arrival 3 Unit | IsBestSoFar 2 x ∧ x.2 2 = ()} := by
      simp only [Set.mem_ofPred_eq, IsBestSoFar, and_true]; decide
    rw [Measure.dirac_apply, Set.indicator_of_notMem e]
  rw [constraintCoeff, cond_eq_zero_of_meas_eq_zero h]
  simp [Measure.real]

/-! ### Feasible points and objective for three candidates -/

/-- A point of the program for `μ₃` whose last constraint is tight. -/
noncomputable def z₃ : Fin 3 → Unit → ℝ := fun i _ ↦ ![0, 1, 1 / 2] i

lemma Iio_zero : Finset.Iio (0 : Fin 3) = ∅ := by decide

lemma Iio_one : Finset.Iio (1 : Fin 3) = {0} := by decide

lemma Iio_two : Finset.Iio (2 : Fin 3) = {0, 1} := by decide

/-- `z(0) = 0`, `z(1) = 1` and `z(2) = 1 / 2` is feasible: the last constraint reads
`1 / 2 ≤ 1 - c(2, s, 1, s') = 1 / 2`. -/
example : IsFeasible μ₃ z₃ := by
  have h₀ : 0 ≤ z₃ 0 () ∧
      z₃ 0 () ≤ 1 - ∑ j ∈ Finset.Iio 0, ∑ s', constraintCoeff μ₃ 0 () j s' * z₃ j s' := by
    simp [z₃, Iio_zero]
  have h₁ : 0 ≤ z₃ 1 () ∧
      z₃ 1 () ≤ 1 - ∑ j ∈ Finset.Iio 1, ∑ s', constraintCoeff μ₃ 1 () j s' * z₃ j s' := by
    simp [z₃, Iio_one]
  have h₂ : 0 ≤ z₃ 2 () ∧
      z₃ 2 () ≤ 1 - ∑ j ∈ Finset.Iio 2, ∑ s', constraintCoeff μ₃ 2 () j s' * z₃ j s' := by
    simp [z₃, Iio_two, constraintCoeff_μ₃_two_one]
    norm_num
  intro i s
  fin_cases i
  exacts [h₀, h₁, h₂]

/-- Raising `z(2)` to `1` breaks the last constraint. -/
example : ¬ IsFeasible μ₃ (fun i _ ↦ ![0, 1, 1] i) := by
  intro h
  have h₂ := (h 2 ()).2
  simp [Iio_two, constraintCoeff_μ₃_two_one] at h₂
  norm_num at h₂

/-- The objective value of `z₃` is `a(1) · 1 + a(2) · 1 / 2 = 1 / 3`. -/
example : objective μ₃ z₃ = 1 / 3 := by
  simp [objective, Fin.sum_univ_three, objectiveCoeff_μ₃_one, objectiveCoeff_μ₃_two, z₃]
  norm_num

/-! ### Non-Filtering and History-Irrelevance -/

/-- With no advice, the history at time `0` of two candidates is constant. -/
lemma history_zero_eq :
    history (0 : Fin 2) = fun _ : Arrival 2 Unit ↦ ((fun _ ↦ ()), fun _ _ ↦ false) := by
  funext x
  refine Prod.ext (funext fun _ ↦ rfl) (funext fun j ↦ funext fun k ↦ ?_)
  fin_cases j; fin_cases k
  simp [history]

/-- With two candidates and no advice, every law is non-filtering and history-irrelevant: the
history at time `0` is constant, and at the last position best so far means overall best. -/
example (μ : Measure (Arrival 2 Unit)) : NonFiltering μ ∧ HistoryIrrelevant μ := by
  refine ⟨fun j i hji s' s ↦ ?_, fun i s ↦ ?_⟩
  · obtain rfl : j = 0 := by
      fin_cases j <;> fin_cases i <;> simp_all
    rw [history_zero_eq]
    exact indepFun_const_left _ _
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [history_zero_eq]
      exact indepFun_const_left _ _
    · have hE : MeasurableSet {x : Arrival 2 Unit | IsBestSoFar 1 x ∧ x.2 1 = s} :=
        (Set.toFinite _).measurableSet
      refine (indepFun_const_right (history (1 : Fin 2)) True).congr (ae_eq_refl _) ?_
      filter_upwards [ae_cond_mem hE] with x hx
      exact propext ⟨fun _ ↦ fun j ↦ hx.1 j (by fin_cases j <;> decide), fun _ ↦ trivial⟩

/-- Under the zero measure any two functions are independent. -/
lemma indepFun_zero {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    (f : Ω → β) (g : Ω → γ) : IndepFun f g (0 : Measure Ω) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro _ _ _ _
  simp

/-- Independence on the source of a measurable map gives independence under its image measure. -/
lemma indepFun_map_of_comp {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} {h : Ω → α} {f : α → β} {g : α → γ}
    (hh : Measurable h) (hf : Measurable f) (hg : Measurable g)
    (H : IndepFun (f ∘ h) (g ∘ h) P) : IndepFun f g (P.map h) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at H ⊢
  intro s t hs ht
  rw [Measure.map_apply hh ((hf hs).inter (hg ht)), Measure.map_apply hh (hf hs),
    Measure.map_apply hh (hg ht)]
  exact H s t hs ht

/-- With `ω = (b, c)`: the first signal is `b`, the other two signals are `false`, and the ranks
are `0 1 2` if `c = false` and `0 2 1` if `c = true`. -/
def goodArrival (ω : Bool × Bool) : Arrival 3 Bool :=
  (if ω.2 then Equiv.swap 1 2 else 1, ![ω.1, false, false])

/-- The image of `P₁ ⊗ P₂` under `goodArrival`: the first signal has law `P₁`, and the ranks,
`0 1 2` or `0 2 1`, are drawn independently of it, by `P₂`. -/
noncomputable def μgood (P₁ P₂ : Measure Bool) : Measure (Arrival 3 Bool) :=
  (P₁.prod P₂).map goodArrival

/-- At time `0` the history records only the first signal. -/
lemma history_zero_three (x : Arrival 3 Bool) :
    history (0 : Fin 3) x = ((fun _ ↦ x.2 0), fun _ _ ↦ false) := by
  refine Prod.ext (funext fun (k : Fin 1) ↦ ?_)
    (funext fun (k : Fin 1) ↦ funext fun (l : Fin 1) ↦ ?_)
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    rfl
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    obtain rfl : l = 0 := Subsingleton.elim l 0
    simp [history]

-- Every arrival of `μgood P₁ P₂` has its candidate at position `1` best so far with signal `false`;
-- given that, the history at time `1` records the first signal, which is not almost surely constant
-- unless `P₁` is a point mass. So the independences below are not against a constant.
/-- For any probability laws `P₁` and `P₂` on `Bool`, the law `μgood P₁ P₂` is non-filtering and
history-irrelevant. -/
example (P₁ P₂ : Measure Bool) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    NonFiltering (μgood P₁ P₂) ∧ HistoryIrrelevant (μgood P₁ P₂) := by
  have hga : Measurable goodArrival := measurable_of_countable _
  -- Conditioning on an event that every arrival `goodArrival ω` satisfies changes nothing.
  have hfull : ∀ E : Set (Arrival 3 Bool), (∀ ω, goodArrival ω ∈ E) →
      (μgood P₁ P₂)[|E] = μgood P₁ P₂ := by
    intro E hE
    have hEm : MeasurableSet E := (Set.toFinite E).measurableSet
    have hpre : goodArrival ⁻¹' E = Set.univ := Set.eq_univ_of_forall hE
    have h1 : μgood P₁ P₂ E = 1 := by rw [μgood, Measure.map_apply hga hEm, hpre, measure_univ]
    have hae : ∀ᵐ x ∂(μgood P₁ P₂), x ∈ E := by
      rw [ae_iff]
      change μgood P₁ P₂ Eᶜ = 0
      rw [μgood, Measure.map_apply hga hEm.compl, Set.preimage_compl, hpre, Set.compl_univ,
        measure_empty]
    rw [ProbabilityTheory.cond, h1, inv_one, one_smul, Measure.restrict_eq_self_of_ae_mem hae]
  -- Conditioning on an event that no arrival `goodArrival ω` satisfies gives the zero measure.
  have hnull : ∀ E : Set (Arrival 3 Bool), (∀ ω, goodArrival ω ∉ E) → (μgood P₁ P₂)[|E] = 0 := by
    intro E hE
    have hEm : MeasurableSet E := (Set.toFinite E).measurableSet
    have hpre : goodArrival ⁻¹' E = ∅ := Set.eq_empty_of_forall_notMem hE
    apply cond_eq_zero_of_meas_eq_zero
    rw [μgood, Measure.map_apply hga hEm, hpre, measure_empty]
  -- A function of the first signal and a function of the order are independent.
  have hprod : ∀ {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
      (f : Arrival 3 Bool → β) (g : Arrival 3 Bool → γ),
      (∀ b c, f (goodArrival (b, c)) = f (goodArrival (b, false))) →
      (∀ b c, g (goodArrival (b, c)) = g (goodArrival (false, c))) →
      IndepFun f g (μgood P₁ P₂) := by
    intro β γ _ _ f g hf hg
    refine indepFun_map_of_comp hga (measurable_of_countable f) (measurable_of_countable g) ?_
    have e₁ : f ∘ goodArrival = fun ω ↦ f (goodArrival (ω.1, false)) :=
      funext fun ω ↦ hf ω.1 ω.2
    have e₂ : g ∘ goodArrival = fun ω ↦ g (goodArrival (false, ω.2)) :=
      funext fun ω ↦ hg ω.1 ω.2
    rw [e₁, e₂]
    exact indepFun_prod (X := fun b ↦ f (goodArrival (b, false)))
      (Y := fun c ↦ g (goodArrival (false, c))) (measurable_of_countable _)
      (measurable_of_countable _)
  -- Given the first signal, the history at time `0` is almost surely constant.
  have hzero : ∀ (s' : Bool) {γ : Type} [MeasurableSpace γ] (g : Arrival 3 Bool → γ),
      IndepFun (history (0 : Fin 3)) g (μgood P₁ P₂)[|{x | IsBestSoFar 0 x ∧ x.2 0 = s'}] := by
    intro s' γ _ g
    have hE : MeasurableSet {x : Arrival 3 Bool | IsBestSoFar 0 x ∧ x.2 0 = s'} :=
      (Set.toFinite _).measurableSet
    refine (indepFun_const_left ((fun _ ↦ s'), fun _ _ ↦ false) g).congr ?_ (ae_eq_refl _)
    filter_upwards [ae_cond_mem hE] with x hx
    rw [history_zero_three, hx.2]
  -- Every arrival `goodArrival ω` has its second candidate best so far, with signal `false`.
  have hmem : ∀ ω, goodArrival ω ∈ {x : Arrival 3 Bool | IsBestSoFar 1 x ∧ x.2 1 = false} := by
    rintro ⟨b, c⟩
    cases b <;> cases c <;> simp only [Set.mem_ofPred_eq, IsBestSoFar] <;> decide
  have hnot : ∀ ω, goodArrival ω ∉ {x : Arrival 3 Bool | IsBestSoFar 1 x ∧ x.2 1 = true} :=
    fun ω h ↦ absurd h.2 (by simp [goodArrival])
  -- The history at time `1` depends only on the first signal.
  have hhist : ∀ b c, history (1 : Fin 3) (goodArrival (b, c)) =
      history (1 : Fin 3) (goodArrival (b, false)) := by
    intro b c
    cases b <;> cases c <;> decide
  refine ⟨fun j i hji s' s ↦ ?_, fun i s ↦ ?_⟩
  · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · exact hzero s' _
    · obtain rfl : i = 2 := by fin_cases i <;> simp_all
      cases s'
      · rw [hfull _ hmem]
        exact hprod _ _ hhist fun b c ↦ by cases b <;> rfl
      · rw [hnull _ hnot]
        exact indepFun_zero _ _
    · exact absurd hji (by fin_cases i <;> decide)
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · exact hzero s _
    · cases s
      · rw [hfull _ hmem]
        exact hprod _ _ hhist fun b c ↦ rfl
      · rw [hnull _ hnot]
        exact indepFun_zero _ _
    · have hE : MeasurableSet {x : Arrival 3 Bool | IsBestSoFar 2 x ∧ x.2 2 = s} :=
        (Set.toFinite _).measurableSet
      refine (indepFun_const_right (history (2 : Fin 3)) True).congr (ae_eq_refl _) ?_
      filter_upwards [ae_cond_mem hE] with x hx
      exact propext ⟨fun _ ↦ fun j ↦ hx.1 j (by fin_cases j <;> decide), fun _ ↦ trivial⟩

/-- Ranks `0 1 2` and signals `false false false`. -/
def bad₁ : Arrival 3 Bool := ((1 : Equiv.Perm (Fin 3)), ![false, false, false])

/-- Ranks `0 2 1` and signals `true false false`. -/
def bad₂ : Arrival 3 Bool := (Equiv.swap 1 2, ![true, false, false])

/-- The arrivals `bad₁` and `bad₂`, equally likely: the first signal says whether the second
candidate is the overall best. -/
noncomputable def μbad : Measure (Arrival 3 Bool) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac bad₁ + Measure.dirac bad₂)

lemma μbad_apply (A : Set (Arrival 3 Bool)) :
    μbad A = 2⁻¹ * (A.indicator 1 bad₁ + A.indicator 1 bad₂) := by
  simp [μbad, Measure.dirac_apply, mul_add]

/-- In `μbad`, the history at time `1` reveals whether the third candidate is best so far, so the
law is not non-filtering. -/
example : ¬ NonFiltering μbad := by
  intro h
  set E := {x : Arrival 3 Bool | IsBestSoFar 1 x ∧ x.2 1 = false}
  set A := history (1 : Fin 3) ⁻¹' {p | p.1 0 = true}
  set B := (fun x : Arrival 3 Bool ↦ IsBestSoFar 2 x ∧ x.2 2 = false) ⁻¹' {True}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have key : μbad[|E] (A ∩ B) = μbad[|E] A * μbad[|E] B :=
    (h 1 2 (by decide) false false).measure_inter_preimage_eq_mul _ _
      (Set.toFinite _).measurableSet MeasurableSpace.measurableSet_top
  have e₁ : bad₁ ∈ E := by show IsBestSoFar 1 bad₁ ∧ bad₁.2 1 = false; unfold IsBestSoFar; decide
  have e₂ : bad₂ ∈ E := by show IsBestSoFar 1 bad₂ ∧ bad₂.2 1 = false; unfold IsBestSoFar; decide
  have a₁ : bad₁ ∉ E ∩ A := fun hc ↦ absurd (show (history (1 : Fin 3) bad₁).1 0 = true from hc.2)
    (by decide)
  have a₂ : bad₂ ∈ E ∩ A := ⟨e₂, show (history (1 : Fin 3) bad₂).1 0 = true by decide⟩
  have b₁ : bad₁ ∈ E ∩ B :=
    ⟨e₁, show (IsBestSoFar 2 bad₁ ∧ bad₁.2 2 = false) = True from
      eq_true (by unfold IsBestSoFar; decide)⟩
  have b₂ : bad₂ ∉ E ∩ B := fun hc ↦ absurd
    (of_eq_true (show (IsBestSoFar 2 bad₂ ∧ bad₂.2 2 = false) = True from hc.2)).1
    (by unfold IsBestSoFar; decide)
  have c₁ : bad₁ ∉ E ∩ (A ∩ B) := fun hc ↦ a₁ ⟨hc.1, hc.2.1⟩
  have c₂ : bad₂ ∉ E ∩ (A ∩ B) := fun hc ↦ b₂ ⟨hc.1, hc.2.2⟩
  rw [cond_apply hE, cond_apply hE, cond_apply hE] at key
  simp only [μbad_apply, Set.indicator_of_mem e₁, Set.indicator_of_mem e₂,
    Set.indicator_of_notMem a₁, Set.indicator_of_mem a₂, Set.indicator_of_mem b₁,
    Set.indicator_of_notMem b₂, Set.indicator_of_notMem c₁, Set.indicator_of_notMem c₂] at key
  norm_num at key

/-- In `μbad`, the history at time `1` reveals whether the second candidate is the overall best,
so the law is not history-irrelevant. -/
example : ¬ HistoryIrrelevant μbad := by
  intro h
  set E := {x : Arrival 3 Bool | IsBestSoFar 1 x ∧ x.2 1 = false}
  set A := history (1 : Fin 3) ⁻¹' {p | p.1 0 = true}
  set B := IsOverallBest (1 : Fin 3) ⁻¹' {True}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have key : μbad[|E] (A ∩ B) = μbad[|E] A * μbad[|E] B :=
    (h 1 false).measure_inter_preimage_eq_mul _ _
      (Set.toFinite _).measurableSet MeasurableSpace.measurableSet_top
  have e₁ : bad₁ ∈ E := by show IsBestSoFar 1 bad₁ ∧ bad₁.2 1 = false; unfold IsBestSoFar; decide
  have e₂ : bad₂ ∈ E := by show IsBestSoFar 1 bad₂ ∧ bad₂.2 1 = false; unfold IsBestSoFar; decide
  have a₁ : bad₁ ∉ E ∩ A := fun hc ↦ absurd (show (history (1 : Fin 3) bad₁).1 0 = true from hc.2)
    (by decide)
  have a₂ : bad₂ ∈ E ∩ A := ⟨e₂, show (history (1 : Fin 3) bad₂).1 0 = true by decide⟩
  have b₁ : bad₁ ∉ E ∩ B := fun hc ↦ absurd
    (of_eq_true (show IsOverallBest 1 bad₁ = True from hc.2)) (by unfold IsOverallBest; decide)
  have b₂ : bad₂ ∈ E ∩ B :=
    ⟨e₂, show IsOverallBest 1 bad₂ = True from eq_true (by unfold IsOverallBest; decide)⟩
  have c₁ : bad₁ ∉ E ∩ (A ∩ B) := fun hc ↦ a₁ ⟨hc.1, hc.2.1⟩
  have c₂ : bad₂ ∈ E ∩ (A ∩ B) := ⟨e₂, a₂.2, b₂.2⟩
  rw [cond_apply hE, cond_apply hE, cond_apply hE] at key
  simp only [μbad_apply, Set.indicator_of_mem e₁, Set.indicator_of_mem e₂,
    Set.indicator_of_notMem a₁, Set.indicator_of_mem a₂, Set.indicator_of_notMem b₁,
    Set.indicator_of_mem b₂, Set.indicator_of_notMem c₁, Set.indicator_of_mem c₂] at key
  norm_num at key
  rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), inv_one, one_mul] at key
  have h' := congrArg ENNReal.toReal key
  norm_num [ENNReal.toReal_inv] at h'

/-! ### Memoryless policies -/

open Classical in
/-- With two candidates and binary signals, hire the first candidate that is best so far and has
signal `true`, ignoring the seed. -/
noncomputable def recordRule (w : Arrival 2 Bool × Unit) : Option (Fin 2) :=
  if w.1.2 0 = true then some 0 else if IsBestSoFar 1 w.1 ∧ w.1.2 1 = true then some 1 else none

/-- The record rule is memoryless, with acceptance probability `1` for signal `true` and `0` for
signal `false`. -/
example : IsMemoryless (Measure.dirac ()) recordRule := by
  refine ⟨fun x r i h ↦ ?_, fun _ s ↦ if s then 1 else 0, fun _ s ↦ by cases s <;> simp, ?_⟩
  · unfold recordRule at h
    split_ifs at h with h₀ h₁
    · cases h
      intro j hj
      rw [Fin.le_zero_iff.mp hj]
    · cases h
      exact h₁.1
  · intro x i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · cases h₀ : x.2 0 <;> simp [recordRule, h₀]
    · cases h₀ : x.2 0 <;> cases h₁ : x.2 1 <;>
        simp [recordRule, h₀, h₁, hi]

/-- A rule that reads the signal alone, hiring the first candidate whose signal is `true`. -/
def signalRule (w : Arrival 2 Bool × Unit) : Option (Fin 2) :=
  if w.1.2 0 = true then some 0 else if w.1.2 1 = true then some 1 else none

/-- The signal-only rule is not memoryless: it can hire a candidate that is not best so far. -/
example : ¬ IsMemoryless (Measure.dirac ()) signalRule := by
  intro h
  have hbest := h.1 (Equiv.swap 0 1, ![false, true]) () 1 (by simp [signalRule])
  revert hbest
  unfold IsBestSoFar
  decide

end MathlibExtTest.Probability.SecretaryAdviceLP
