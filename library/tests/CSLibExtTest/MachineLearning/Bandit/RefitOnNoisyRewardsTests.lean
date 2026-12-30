/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.RefitOnNoisyRewards
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bayesian
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.RefitOnNoisyRewards
open scoped ENNReal NNReal

namespace CSLibExtTest.MachineLearning.Bandit.RefitOnNoisyRewards

/-! ### A probability space for the prior guess and the perturbations of one arm -/

/-- The laws of the prior guess (`none`) and of the perturbations of the responses (`some i`). -/
noncomputable def factor (n : ℕ) (m₀ : ℝ) (s₀ σ2 : ℝ≥0) (j : Option (Fin n)) : Measure ℝ :=
  j.elim (gaussianReal m₀ s₀) fun _ ↦ gaussianReal 0 σ2

/-- Every factor is a probability measure. -/
instance factor_isProbabilityMeasure (n : ℕ) (m₀ : ℝ) (s₀ σ2 : ℝ≥0) (j : Option (Fin n)) :
    IsProbabilityMeasure (factor n m₀ s₀ σ2 j) := by
  cases j
  · change IsProbabilityMeasure (gaussianReal m₀ s₀)
    infer_instance
  · change IsProbabilityMeasure (gaussianReal 0 σ2)
    infer_instance

/-- The product of the factors: independent prior guess and perturbations. -/
noncomputable def noiseLaw (n : ℕ) (m₀ : ℝ) (s₀ σ2 : ℝ≥0) : Measure (Option (Fin n) → ℝ) :=
  Measure.pi (factor n m₀ s₀ σ2)

/-- The product of the factors is a probability measure. -/
instance noiseLaw_isProbabilityMeasure (n : ℕ) (m₀ : ℝ) (s₀ σ2 : ℝ≥0) :
    IsProbabilityMeasure (noiseLaw n m₀ s₀ σ2) := by
  unfold noiseLaw
  infer_instance

lemma hasLaw_none (n : ℕ) (m₀ : ℝ) (s₀ σ2 : ℝ≥0) :
    HasLaw (fun ω : Option (Fin n) → ℝ ↦ ω none) (gaussianReal m₀ s₀) (noiseLaw n m₀ s₀ σ2) :=
  ⟨(measurable_pi_apply _).aemeasurable, (measurePreserving_eval (factor n m₀ s₀ σ2) none).map_eq⟩

lemma hasLaw_some (n : ℕ) (m₀ : ℝ) (s₀ σ2 : ℝ≥0) (i : Fin n) :
    HasLaw (fun ω : Option (Fin n) → ℝ ↦ ω (some i)) (gaussianReal 0 σ2) (noiseLaw n m₀ s₀ σ2) :=
  ⟨(measurable_pi_apply _).aemeasurable,
    (measurePreserving_eval (factor n m₀ s₀ σ2) (some i)).map_eq⟩

lemma indep_noise (n : ℕ) (m₀ : ℝ) (s₀ σ2 : ℝ≥0) :
    iIndepFun (fun j : Option (Fin n) ↦
      j.elim (fun ω : Option (Fin n) → ℝ ↦ ω none) fun i ω ↦ ω (some i)) (noiseLaw n m₀ s₀ σ2) := by
  have h := iIndepFun_pi (μ := factor n m₀ s₀ σ2) (X := fun _ (t : ℝ) ↦ t)
    fun _ ↦ aemeasurable_id
  unfold noiseLaw
  convert h using 1
  funext j
  cases j <;> rfl

/-! ### The refit -/

-- One observation with exact numbers: prior N(0, 1), noise variance 1, input 2, response 3 and no
-- perturbation give the refitted value 6/5, the only minimizer of the objective.
example : refit 1 1 ![2] ![3] ![0] 0 = 6 / 5 ∧
    ∀ θ : ℝ, (∀ θ' : ℝ, refitLoss 1 1 ![2] ![3] ![0] 0 θ ≤ refitLoss 1 1 ![2] ![3] ![0] 0 θ') ↔
      θ = 6 / 5 := by
  have hr : refit 1 1 ![2] ![3] ![0] 0 = 6 / 5 := by
    simp [refit]
    norm_num
  obtain ⟨h, -⟩ := refit_unique_minimizer (n := 1) (s₀ := 1) (σ2 := 1) one_ne_zero one_ne_zero
    ![2] ![3] ![0] 0
  exact ⟨hr, fun θ ↦ hr ▸ h θ⟩

/-! ### A draw from the posterior -/

-- Without data the refitted value is the perturbed prior guess, a draw from the prior N(m₀, s₀).
example (m₀ : ℝ) {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (hσ : σ2 ≠ 0) :
    HasLaw (fun ω : Option (Fin 0) → ℝ ↦ refit s₀ σ2 ![] ![] (fun i ↦ ω (some i)) (ω none))
      (gaussianReal m₀ s₀) (noiseLaw 0 m₀ s₀ σ2) := by
  have h := (refit_hasLaw_posterior m₀ hs₀ hσ ![]
    (z := fun i (ω : Option (Fin _) → ℝ) ↦ ω (some i))
    (w := fun (ω : Option (Fin _) → ℝ) ↦ ω none)
    (hasLaw_some 0 m₀ s₀ σ2) (hasLaw_none 0 m₀ s₀ σ2)
    (indep_noise 0 m₀ s₀ σ2)).1 ![]
  have hm : linRegPostMean m₀ s₀ σ2 ![] ![] = m₀ := by
    have hσ' : (σ2 : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
    simp [linRegPostMean, hσ']
  have hv : linRegPostVar s₀ σ2 ![] = s₀ := by
    apply NNReal.eq
    rw [coe_linRegPostVar]
    have hσ' : (σ2 : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
    simp [hσ']
  rwa [hm, hv] at h

-- The mean of an arm: with all inputs 1 the refitted value has the normal law with mean
-- (σ² m₀ + s₀ ∑ yᵢ)/(σ² + n s₀) and variance s₀ σ²/(σ² + n s₀).
example (n : ℕ) (m₀ : ℝ) {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (hσ : σ2 ≠ 0) (y : Fin n → ℝ) :
    HasLaw (fun ω : Option (Fin n) → ℝ ↦
        refit s₀ σ2 (fun _ ↦ 1) y (fun i ↦ ω (some i)) (ω none))
      (gaussianReal ((σ2 * m₀ + s₀ * ∑ i, y i) / (σ2 + n * s₀))
        (linRegPostVar s₀ σ2 fun _ : Fin n ↦ (1 : ℝ))) (noiseLaw n m₀ s₀ σ2) ∧
    (linRegPostVar s₀ σ2 (fun _ : Fin n ↦ (1 : ℝ)) : ℝ) = s₀ * σ2 / (σ2 + n * s₀) := by
  have h := (refit_hasLaw_posterior m₀ hs₀ hσ (fun _ ↦ 1)
    (z := fun i (ω : Option (Fin _) → ℝ) ↦ ω (some i))
    (w := fun (ω : Option (Fin _) → ℝ) ↦ ω none)
    (hasLaw_some n m₀ s₀ σ2) (hasLaw_none n m₀ s₀ σ2)
    (indep_noise n m₀ s₀ σ2)).1 y
  have hm : linRegPostMean m₀ s₀ σ2 (fun _ ↦ 1) y = (σ2 * m₀ + s₀ * ∑ i, y i) / (σ2 + n * s₀) := by
    simp [linRegPostMean, mul_comm]
  refine ⟨by rwa [hm] at h, ?_⟩
  rw [coe_linRegPostVar]
  simp [mul_comm]

-- One observation with exact numbers: prior N(0, 1), noise variance 1, input 2 and response 3 give
-- the posterior law N(6/5, 1/5) as the law of the refitted value.
example : HasLaw (fun ω : Option (Fin 1) → ℝ ↦ refit 1 1 ![2] ![3] (fun i ↦ ω (some i)) (ω none))
    (gaussianReal (6 / 5) (1 / 5)) (noiseLaw 1 0 1 1) := by
  have h := (refit_hasLaw_posterior (n := 1) 0 (s₀ := 1) (σ2 := 1) one_ne_zero one_ne_zero ![2]
    (z := fun i (ω : Option (Fin _) → ℝ) ↦ ω (some i))
    (w := fun (ω : Option (Fin _) → ℝ) ↦ ω none) (hasLaw_some 1 0 1 1)
    (hasLaw_none 1 0 1 1) (indep_noise 1 0 1 1)).1 ![3]
  have hm : linRegPostMean 0 1 1 ![2] ![3] = 6 / 5 := by
    simp [linRegPostMean]
    norm_num
  have hv : linRegPostVar 1 1 ![2] = 1 / 5 := by
    apply NNReal.eq
    rw [coe_linRegPostVar]
    simp
    norm_num
  rwa [hm, hv] at h

/-! ### The prior guess needs noise too -/

-- One observation with exact numbers and the prior guess fixed at the prior mean 0: the law of
-- the refitted value is N(6/5, 4/25), with the variance (1/5)(1 − 1/5) below the posterior
-- variance 1/5.
example : HasLaw (fun ω : Option (Fin 1) → ℝ ↦ refit 1 1 ![2] ![3] (fun i ↦ ω (some i)) 0)
    (gaussianReal (6 / 5) (4 / 25)) (noiseLaw 1 0 1 1) := by
  have hind : iIndepFun (fun i : Fin 1 ↦ fun ω : Option (Fin 1) → ℝ ↦ ω (some i))
      (noiseLaw 1 0 1 1) :=
    (indep_noise 1 0 1 1).precomp (g := some) (Option.some_injective _)
  have h := (refit_fixed_prior_guess (n := 1) 0 (s₀ := 1) (σ2 := 1) one_ne_zero one_ne_zero ![2]
    (z := fun i (ω : Option (Fin _) → ℝ) ↦ ω (some i))
    (hasLaw_some 1 0 1 1) hind).1 ![3]
  have hm : linRegPostMean 0 1 1 ![2] ![3] = 6 / 5 := by
    simp [linRegPostMean]
    norm_num
  have hv : ((linRegPostVar 1 1 ![2] : ℝ) * (1 - linRegPostVar 1 1 ![2] / (1 : ℝ≥0))).toNNReal =
      4 / 25 := by
    rw [coe_linRegPostVar]
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by norm_num)]
    simp
    norm_num
  rwa [hm, hv] at h

-- Without data and with the prior guess fixed at the prior mean, the refitted value is the prior
-- mean with probability one: the arm is never tried out of curiosity.
example (m₀ : ℝ) {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (hσ : σ2 ≠ 0) :
    HasLaw (fun ω : Option (Fin 0) → ℝ ↦ refit s₀ σ2 ![] ![] (fun i ↦ ω (some i)) m₀)
      (Measure.dirac m₀) (noiseLaw 0 m₀ s₀ σ2) := by
  have hind : iIndepFun (fun i : Fin 0 ↦ fun ω : Option (Fin 0) → ℝ ↦ ω (some i))
      (noiseLaw 0 m₀ s₀ σ2) :=
    (indep_noise 0 m₀ s₀ σ2).precomp (g := some) (Option.some_injective _)
  exact (refit_fixed_prior_guess m₀ hs₀ hσ ![]
    (z := fun i (ω : Option (Fin _) → ℝ) ↦ ω (some i))
    (hasLaw_some 0 m₀ s₀ σ2) hind).2.2.2.2 (by simp) ![]

/-! ### Several arms -/

/-- Independent arms: the product over the arms of the laws of one arm. -/
noncomputable def armsLaw {K : ℕ} (n : ℕ) (m₀ : Fin K → ℝ) (s₀ σ2 : Fin K → ℝ≥0) :
    Measure (Fin K → Option (Fin n) → ℝ) :=
  Measure.pi fun k ↦ noiseLaw n (m₀ k) (s₀ k) (σ2 k)

/-- The product over the arms is a probability measure. -/
instance armsLaw_isProbabilityMeasure {K : ℕ} (n : ℕ) (m₀ : Fin K → ℝ) (s₀ σ2 : Fin K → ℝ≥0) :
    IsProbabilityMeasure (armsLaw n m₀ s₀ σ2) := by
  unfold armsLaw
  infer_instance

lemma armsLaw_eval {K : ℕ} (n : ℕ) (m₀ : Fin K → ℝ) (s₀ σ2 : Fin K → ℝ≥0) (k : Fin K) :
    HasLaw (fun ω : Fin K → Option (Fin n) → ℝ ↦ ω k) (noiseLaw n (m₀ k) (s₀ k) (σ2 k))
      (armsLaw n m₀ s₀ σ2) :=
  ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩

lemma arms_indep_within {K : ℕ} (n : ℕ) (m₀ : Fin K → ℝ) (s₀ σ2 : Fin K → ℝ≥0) (k : Fin K) :
    iIndepFun (fun j : Option (Fin n) ↦ j.elim (fun ω : Fin K → Option (Fin n) → ℝ ↦ ω k none)
      fun i ω ↦ ω k (some i)) (armsLaw n m₀ s₀ σ2) := by
  have e : (fun j : Option (Fin n) ↦ j.elim (fun ω : Fin K → Option (Fin n) → ℝ ↦ ω k none)
      fun i ω ↦ ω k (some i)) = fun j ω ↦ ω k j := by
    funext j
    cases j <;> rfl
  have hm (j : Option (Fin n)) : Measurable fun ω : Fin K → Option (Fin n) → ℝ ↦ ω k j :=
    (measurable_pi_apply j).comp (measurable_pi_apply k)
  rw [e, iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hm j).aemeasurable]
  have h1 : (armsLaw n m₀ s₀ σ2).map (fun ω j ↦ ω k j) =
      Measure.pi (factor n (m₀ k) (s₀ k) (σ2 k)) := (armsLaw_eval n m₀ s₀ σ2 k).map_eq
  have h2 (j : Option (Fin n)) :
      (armsLaw n m₀ s₀ σ2).map (fun ω ↦ ω k j) = factor n (m₀ k) (s₀ k) (σ2 k) j := by
    rw [show (fun ω : Fin K → Option (Fin n) → ℝ ↦ ω k j) = (fun v ↦ v j) ∘ fun ω ↦ ω k from rfl,
      ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply k),
      (armsLaw_eval n m₀ s₀ σ2 k).map_eq]
    exact (measurePreserving_eval _ j).map_eq
  rw [h1]
  exact congrArg Measure.pi (funext fun j ↦ (h2 j).symm)

lemma arms_indep_across {K : ℕ} (n : ℕ) (m₀ : Fin K → ℝ) (s₀ σ2 : Fin K → ℝ≥0) :
    iIndepFun (fun k (ω : Fin K → Option (Fin n) → ℝ) ↦ (ω k none, fun i ↦ ω k (some i)))
      (armsLaw n m₀ s₀ σ2) :=
  iIndepFun_pi (X := fun _ (v : Option (Fin n) → ℝ) ↦ (v none, fun i ↦ v (some i)))
    fun _ ↦ by fun_prop

lemma arms_hasLaw_none {K : ℕ} (n : ℕ) (m₀ : Fin K → ℝ) (s₀ σ2 : Fin K → ℝ≥0) (k : Fin K) :
    HasLaw (fun ω : Fin K → Option (Fin n) → ℝ ↦ ω k none) (gaussianReal (m₀ k) (s₀ k))
      (armsLaw n m₀ s₀ σ2) :=
  (hasLaw_none n (m₀ k) (s₀ k) (σ2 k)).comp (armsLaw_eval n m₀ s₀ σ2 k)

lemma arms_hasLaw_some {K : ℕ} (n : ℕ) (m₀ : Fin K → ℝ) (s₀ σ2 : Fin K → ℝ≥0) (k : Fin K)
    (i : Fin n) :
    HasLaw (fun ω : Fin K → Option (Fin n) → ℝ ↦ ω k (some i)) (gaussianReal 0 (σ2 k))
      (armsLaw n m₀ s₀ σ2) :=
  (hasLaw_some n (m₀ k) (s₀ k) (σ2 k) i).comp (armsLaw_eval n m₀ s₀ σ2 k)

-- Two arms with the same prior and the same data: the arm of largest refitted value is each arm
-- with probability 1/2.
example (n : ℕ) (m₀ : ℝ) {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (hσ : σ2 ≠ 0) (x y : Fin n → ℝ) :
    armsLaw (K := 2) n (fun _ ↦ m₀) (fun _ ↦ s₀) (fun _ ↦ σ2)
      {ω | thompsonWinner (fun k ↦ refit s₀ σ2 x y (fun i ↦ ω k (some i)) (ω k none)) = 0} =
      1 / 2 := by
  set P := armsLaw (K := 2) n (fun _ ↦ m₀) (fun _ ↦ s₀) (fun _ ↦ σ2)
  have h := refit_thompson_sampling (K := 2) (P := P) (fun _ ↦ m₀) (s₀ := fun _ ↦ s₀)
    (σ2 := fun _ ↦ σ2) (fun _ ↦ hs₀) (fun _ ↦ hσ) (fun _ ↦ x) (fun _ ↦ y)
    (z := fun k i (ω : Fin 2 → Option (Fin n) → ℝ) ↦ ω k (some i))
    (w := fun k (ω : Fin 2 → Option (Fin n) → ℝ) ↦ ω k none)
    (arms_hasLaw_some n _ _ _) (arms_hasLaw_none n _ _ _) (arms_indep_within n _ _ _)
    (arms_indep_across n _ _ _)
  dsimp only at h
  obtain ⟨hL, -, hmatch⟩ := h
  set μ := gaussianReal (linRegPostMean m₀ s₀ σ2 x y) (linRegPostVar s₀ σ2 x)
  have : NullSingletonClass μ :=
    nullSingletonClass_gaussianReal (linRegPostVar_ne_zero hs₀ hσ x)
  set Q := Measure.pi fun _ : Fin 2 ↦ μ
  have hA : {q : Fin 2 → ℝ | ∀ k, k ≠ 0 → q k < q 0} = {q | q 1 < q 0} := by
    ext q
    simp [Fin.forall_fin_two]
  have hB : {q : Fin 2 → ℝ | ∀ k, k ≠ 1 → q k < q 1} = {q | q 0 < q 1} := by
    ext q
    simp [Fin.forall_fin_two]
  have h0 := hmatch 0
  have h1 := hmatch 1
  rw [hA] at h0
  rw [hB] at h1
  -- the two events partition the space
  have hsum : P {ω | thompsonWinner (fun k ↦ refit s₀ σ2 x y (fun i ↦ ω k (some i))
      (ω k none)) = 0} + P {ω | thompsonWinner (fun k ↦ refit s₀ σ2 x y
        (fun i ↦ ω k (some i)) (ω k none)) = 1} = 1 := by
    rw [h0, h1]
    -- under the product of two atomless laws, the two values differ almost surely
    have hT : Q {q | q 0 = q 1} = 0 := by
      have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
      rw [show {q : Fin 2 → ℝ | q 0 = q 1} = MeasurableEquiv.piFinTwo (fun _ ↦ ℝ) ⁻¹'
          {p : ℝ × ℝ | p.1 = p.2} from rfl,
        (measurePreserving_piFinTwo fun _ ↦ μ).measure_preimage hD.nullMeasurableSet,
        Measure.prod_apply hD]
      simp [Set.preimage]
    have hdisj : Disjoint {q : Fin 2 → ℝ | q 1 < q 0} {q | q 0 < q 1} := by
      rw [Set.disjoint_left]
      intro q h1 h2
      exact lt_asymm (show q 1 < q 0 from h1) (show q 0 < q 1 from h2)
    rw [← measure_union hdisj (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1))]
    apply le_antisymm prob_le_one
    calc (1 : ℝ≥0∞) = Q Set.univ := measure_univ.symm
      _ ≤ Q ({q | q 1 < q 0} ∪ {q | q 0 < q 1}) + Q {q | q 0 = q 1} := by
        refine (measure_mono fun q _ ↦ ?_).trans (measure_union_le _ _)
        rcases lt_trichotomy (q 0) (q 1) with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
      _ = Q ({q | q 1 < q 0} ∪ {q | q 0 < q 1}) := by rw [hT, add_zero]
  -- the two events have the same probability, by symmetry of the arms
  have hsym : Q {q | q 1 < q 0} = Q {q | q 0 < q 1} := by
    have hmp := measurePreserving_piFinTwo fun _ : Fin 2 ↦ μ
    have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    rw [show {q : Fin 2 → ℝ | q 1 < q 0} = MeasurableEquiv.piFinTwo (fun _ ↦ ℝ) ⁻¹'
        {p : ℝ × ℝ | p.2 < p.1} from rfl,
      show {q : Fin 2 → ℝ | q 0 < q 1} = MeasurableEquiv.piFinTwo (fun _ ↦ ℝ) ⁻¹'
        (Prod.swap ⁻¹' {p : ℝ × ℝ | p.2 < p.1}) from rfl,
      hmp.measure_preimage hS.nullMeasurableSet,
      hmp.measure_preimage (measurable_swap hS).nullMeasurableSet,
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).measure_preimage hS.nullMeasurableSet]
  rw [h0, h1, ← hsym, ← two_mul] at hsum
  rw [h0, ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top]
  exact hsum

end CSLibExtTest.MachineLearning.Bandit.RefitOnNoisyRewards
