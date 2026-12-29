/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.ProbabilisticCounterMachines

/-!
# Tests for probabilistic counter machines and their Markov chains

Covers degenerate parameter values (zero control states, zero counters, zero transitions),
deadlock configurations with nonempty transition sets, additive weight accumulation when multiple
enabled transitions share a successor, renormalization when a zero-test becomes disabled,
counter subtraction in ordinary transitions, all four `WeightData` constructors (static, natural
polynomial, nonnegative rational polynomial, and certified program weights), uniqueness of the
associated chain, and compatibility with `DTMC.pathMeasure`.
-/

namespace CSLibExtTest.TheoryOfComputation.ProbabilisticCounterMachines

open Cslib.Probabilistic Cslib.ProbabilisticCounterMachinesWanted
open scoped ENNReal

/-- Helper constructor for a one-counter configuration with control state `0` and counter `n`. -/
private def cfg1 (n : ℕ) : Configuration 1 1 := (0, fun _ => n)

private theorem cfg1_injective : Function.Injective cfg1 := by
  intro a b h
  exact congrFun (congrArg Prod.snd h) 0

/-- Degenerate case `q = 0`: `Configuration 0 d` is empty and the chain family still typechecks. -/
example (d z o : ℕ) (M : Machine 0 d z o) (s₀ : Configuration 0 d) :
    AssociatedChain 0 d z o M s₀ (probabilisticCounterMachineChain 0 d z o M s₀).1 :=
  (probabilisticCounterMachineChain 0 d z o M s₀).2

/-! ### Degenerate case: zero counters and zero transitions -/
section ZeroCountersZeroTransitions

private def emptyMachine : Machine 1 0 0 0 where
  zeroTests i := Fin.elim0 i
  ordinary i := Fin.elim0 i
  weights := .static fun t => Sum.elim Fin.elim0 Fin.elim0 t

private def emptyInit : Configuration 1 0 := (0, Fin.elim0)

example :
    let D := (probabilisticCounterMachineChain 1 0 0 0 emptyMachine emptyInit).1
    D.initial = emptyInit ∧ D.label emptyInit = ∅ ∧ D.transition emptyInit emptyInit = 1 := by
  refine ⟨rfl, rfl, ?_⟩
  change transitionProbability 1 0 0 0 emptyMachine emptyInit emptyInit = 1
  unfold transitionProbability
  have hno : ¬ ∃ t : Transition 0 0, Enabled 1 0 0 0 emptyMachine t emptyInit := by
    rintro ⟨t, -⟩
    rcases t with i | i <;> exact Fin.elim0 i
  simp only [hno, ite_false, ite_true]

end ZeroCountersZeroTransitions

/-! ### Deadlock with nonempty transition sets -/
section NonemptyDeadlock

private def deadlockMachine : Machine 1 1 1 1 where
  zeroTests _ := { source := 0, counter := 0, post := fun _ => 1, target := 0 }
  ordinary _ := { source := 0, pre := fun _ => 2, post := fun _ => 0, target := 0 }
  weights := .static fun _ => 1

private theorem deadlock_no_enabled :
    ¬ ∃ t : Transition 1 1, Enabled 1 1 1 1 deadlockMachine t (cfg1 1) := by
  rintro ⟨t, ht⟩
  rcases t with i | i
  · fin_cases i
    simp [Enabled, deadlockMachine, cfg1] at ht
  · fin_cases i
    have h2 : 2 ≤ 1 := ht.2 0
    omega

example :
    let D := (probabilisticCounterMachineChain 1 1 1 1 deadlockMachine (cfg1 1)).1
    D.transition (cfg1 1) (cfg1 1) = 1 ∧ D.transition (cfg1 1) (cfg1 0) = 0 := by
  have hno := deadlock_no_enabled
  constructor
  · change transitionProbability 1 1 1 1 deadlockMachine (cfg1 1) (cfg1 1) = 1
    unfold transitionProbability
    simp only [hno, ite_false, ite_true]
  · change transitionProbability 1 1 1 1 deadlockMachine (cfg1 1) (cfg1 0) = 0
    unfold transitionProbability
    have hne : cfg1 0 ≠ cfg1 1 := fun h => by
      have := cfg1_injective h
      omega
    simp only [hno, hne, ite_false]

end NonemptyDeadlock

/-! ### Shared-successor weight addition, renormalization, uniqueness, and path measure -/
section SharedSuccessorStatic

private def sharedMachine : Machine 1 1 1 2 where
  zeroTests _ := { source := 0, counter := 0, post := fun _ => 1, target := 0 }
  ordinary i :=
    match i with
    | ⟨0, _⟩ => { source := 0, pre := fun _ => 0, post := fun _ => 1, target := 0 }
    | ⟨1, _⟩ => { source := 0, pre := fun _ => 0, post := fun _ => 2, target := 0 }
  weights := .static fun t =>
    match t with
    | .inl _ => 2
    | .inr ⟨0, _⟩ => 3
    | .inr ⟨1, _⟩ => 5

private theorem shared_totalWeight_zero :
    totalWeight 1 1 1 2 sharedMachine (cfg1 0) = 10 := by
  unfold totalWeight
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  simp [Enabled, Machine.weight, WeightData.value, sharedMachine, cfg1]

private theorem shared_totalWeight_one :
    totalWeight 1 1 1 2 sharedMachine (cfg1 1) = 8 := by
  unfold totalWeight
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  simp [Enabled, Machine.weight, WeightData.value, sharedMachine, cfg1]

private theorem shared_prob_0_1 :
    (probabilisticCounterMachineChain 1 1 1 2 sharedMachine (cfg1 0)).1.transition
      (cfg1 0) (cfg1 1) = (5 : ℝ≥0∞) / 10 := by
  change transitionProbability 1 1 1 2 sharedMachine (cfg1 0) (cfg1 1) = (5 : ℝ≥0∞) / 10
  unfold transitionProbability
  have hen : ∃ t : Transition 1 2, Enabled 1 1 1 2 sharedMachine t (cfg1 0) :=
    ⟨.inl 0, by simp [Enabled, sharedMachine, cfg1]⟩
  have he0 : Enabled 1 1 1 2 sharedMachine (.inl 0) (cfg1 0) := by
    simp [Enabled, sharedMachine, cfg1]
  have he1 : Enabled 1 1 1 2 sharedMachine (.inr 0) (cfg1 0) := by
    simp [Enabled, sharedMachine, cfg1]
  have hs0 : successor 1 1 1 2 sharedMachine (.inl 0) (cfg1 0) = cfg1 1 := by
    ext <;> simp [successor, sharedMachine, cfg1]
  have hs1 : successor 1 1 1 2 sharedMachine (.inr 0) (cfg1 0) = cfg1 1 := by
    ext <;> simp [successor, sharedMachine, cfg1]
  have hs2 : successor 1 1 1 2 sharedMachine (.inr 1) (cfg1 0) ≠ cfg1 1 := by
    intro h
    have h0 := congrFun (congrArg Prod.snd h) 0
    simp [successor, sharedMachine, cfg1] at h0
  simp only [hen, ite_true, shared_totalWeight_zero]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [he0, he1, hs0, hs1, hs2, true_and, and_false, ite_true, ite_false, add_zero]
  have hw0 : sharedMachine.weight 1 1 1 2 (.inl 0) (cfg1 0).2 = 2 := rfl
  have hw1 : sharedMachine.weight 1 1 1 2 (.inr 0) (cfg1 0).2 = 3 := rfl
  rw [hw0, hw1, ← ENNReal.add_div]
  norm_num

private theorem shared_prob_0_2 :
    (probabilisticCounterMachineChain 1 1 1 2 sharedMachine (cfg1 0)).1.transition
      (cfg1 0) (cfg1 2) = (5 : ℝ≥0∞) / 10 := by
  change transitionProbability 1 1 1 2 sharedMachine (cfg1 0) (cfg1 2) = (5 : ℝ≥0∞) / 10
  unfold transitionProbability
  have hen : ∃ t : Transition 1 2, Enabled 1 1 1 2 sharedMachine t (cfg1 0) :=
    ⟨.inl 0, by simp [Enabled, sharedMachine, cfg1]⟩
  have he2 : Enabled 1 1 1 2 sharedMachine (.inr 1) (cfg1 0) := by
    simp [Enabled, sharedMachine, cfg1]
  have hs0 : successor 1 1 1 2 sharedMachine (.inl 0) (cfg1 0) ≠ cfg1 2 := by
    intro h
    have h0 := congrFun (congrArg Prod.snd h) 0
    simp [successor, sharedMachine, cfg1] at h0
  have hs1 : successor 1 1 1 2 sharedMachine (.inr 0) (cfg1 0) ≠ cfg1 2 := by
    intro h
    have h0 := congrFun (congrArg Prod.snd h) 0
    simp [successor, sharedMachine, cfg1] at h0
  have hs2 : successor 1 1 1 2 sharedMachine (.inr 1) (cfg1 0) = cfg1 2 := by
    ext <;> simp [successor, sharedMachine, cfg1]
  simp only [hen, ite_true, shared_totalWeight_zero]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [he2, hs0, hs1, hs2, true_and, and_false, ite_true, ite_false, zero_add]
  have hw2 : sharedMachine.weight 1 1 1 2 (.inr 1) (cfg1 0).2 = 5 := rfl
  rw [hw2]
  norm_num

/-- At counter `1`, the zero-test is disabled and the remaining two ordinary transitions
renormalize with denominator `3 + 5 = 8`. -/
example :
    (probabilisticCounterMachineChain 1 1 1 2 sharedMachine (cfg1 0)).1.transition
      (cfg1 1) (cfg1 2) = (3 : ℝ≥0∞) / 8 := by
  change transitionProbability 1 1 1 2 sharedMachine (cfg1 1) (cfg1 2) = (3 : ℝ≥0∞) / 8
  unfold transitionProbability
  have hen : ∃ t : Transition 1 2, Enabled 1 1 1 2 sharedMachine t (cfg1 1) :=
    ⟨.inr 0, by simp [Enabled, sharedMachine, cfg1]⟩
  have hne0 : ¬ Enabled 1 1 1 2 sharedMachine (.inl 0) (cfg1 1) := by
    simp [Enabled, sharedMachine, cfg1]
  have he1 : Enabled 1 1 1 2 sharedMachine (.inr 0) (cfg1 1) := by
    simp [Enabled, sharedMachine, cfg1]
  have hs1 : successor 1 1 1 2 sharedMachine (.inr 0) (cfg1 1) = cfg1 2 := by
    ext <;> simp [successor, sharedMachine, cfg1]
  have hs2 : successor 1 1 1 2 sharedMachine (.inr 1) (cfg1 1) ≠ cfg1 2 := by
    intro h
    have h0 := congrFun (congrArg Prod.snd h) 0
    simp [successor, sharedMachine, cfg1] at h0
  simp only [hen, ite_true, shared_totalWeight_one]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [hne0, he1, hs1, hs2, true_and, false_and, and_false, ite_true, ite_false, zero_add,
    add_zero]
  have hw1 : sharedMachine.weight 1 1 1 2 (.inr 0) (cfg1 1).2 = 3 := rfl
  rw [hw1]
  norm_num

/-- Uniqueness of the associated Markov chain. -/
example (D : DTMC (Configuration 1 1) Empty)
    (hD : AssociatedChain 1 1 1 2 sharedMachine (cfg1 0) D) :
    D = (probabilisticCounterMachineChain 1 1 1 2 sharedMachine (cfg1 0)).1 :=
  AssociatedChain.unique hD (probabilisticCounterMachineChain 1 1 1 2 sharedMachine (cfg1 0)).2

/-- Cylinder probability under `DTMC.pathMeasure` matches `transitionProbability` on a one-step
path from `(0, 0)` to `(0, 1)`. -/
example :
    let D := (probabilisticCounterMachineChain 1 1 1 2 sharedMachine (cfg1 0)).1
    let p : D.FinitePath (cfg1 0) 1 :=
      { states := fun i => if i = 0 then cfg1 0 else cfg1 1
        starts := rfl
        step_pos := fun i => by
          fin_cases i
          change 0 < D.transition (cfg1 0) (cfg1 1)
          rw [shared_prob_0_1]
          exact ENNReal.div_pos (by norm_num) (by norm_num) }
    D.pathMeasure (cfg1 0) (DTMC.cylinder p) = (5 : ℝ≥0∞) / 10 := by
  intro D p
  rw [DTMC.pathMeasure_cylinder,
    p.probability_eq_of_transitions (fun _ => (5 : ℝ≥0∞) / 10) (fun i => by
      fin_cases i
      exact shared_prob_0_1),
    Fin.prod_univ_one]

end SharedSuccessorStatic

/-! ### Ordinary transition subtraction (`m - pre + post`) -/
section SubtractionStep

private def decMachine : Machine 1 1 0 1 where
  zeroTests i := Fin.elim0 i
  ordinary _ := { source := 0, pre := fun _ => 2, post := fun _ => 1, target := 0 }
  weights := .static fun _ => 1

example :
    (probabilisticCounterMachineChain 1 1 0 1 decMachine (cfg1 3)).1.transition
      (cfg1 3) (cfg1 2) = 1 := by
  change transitionProbability 1 1 0 1 decMachine (cfg1 3) (cfg1 2) = 1
  unfold transitionProbability totalWeight
  have hen : ∃ t : Transition 0 1, Enabled 1 1 0 1 decMachine t (cfg1 3) :=
    ⟨.inr 0, by simp [Enabled, decMachine, cfg1]⟩
  have he : Enabled 1 1 0 1 decMachine (.inr 0) (cfg1 3) := by
    simp [Enabled, decMachine, cfg1]
  have hs : successor 1 1 0 1 decMachine (.inr 0) (cfg1 3) = cfg1 2 := by
    ext <;> simp [successor, decMachine, cfg1]
  simp only [hen, ite_true]
  rw [Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add, Fin.sum_univ_one,
    Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add, Fin.sum_univ_one]
  simp only [he, hs, true_and, ite_true]
  have hw : decMachine.weight 1 1 0 1 (.inr 0) (cfg1 3).2 = 1 := rfl
  rw [hw]
  simp

end SubtractionStep

/-! ### Natural-coefficient polynomial weights (`WeightData.polynomial`) -/
section PolynomialWeights

private noncomputable def polyOnePlusX : PolynomialWeight 1 where
  coefficients := 1 + MvPolynomial.X 0
  positiveConstant := by
    simp [MvPolynomial.constantCoeff_X]

private noncomputable def polyOne : PolynomialWeight 1 where
  coefficients := 1
  positiveConstant := by simp

private noncomputable def polyMachine : Machine 1 1 0 2 where
  zeroTests i := Fin.elim0 i
  ordinary i :=
    match i with
    | ⟨0, _⟩ => { source := 0, pre := fun _ => 0, post := fun _ => 1, target := 0 }
    | ⟨1, _⟩ => { source := 0, pre := fun _ => 0, post := fun _ => 0, target := 0 }
  weights := .polynomial fun t =>
    match t with
    | .inl i => Fin.elim0 i
    | .inr ⟨0, _⟩ => polyOnePlusX
    | .inr ⟨1, _⟩ => polyOne

example :
    (probabilisticCounterMachineChain 1 1 0 2 polyMachine (cfg1 0)).1.transition
      (cfg1 2) (cfg1 3) = (3 : ℝ≥0∞) / 4 := by
  change transitionProbability 1 1 0 2 polyMachine (cfg1 2) (cfg1 3) = (3 : ℝ≥0∞) / 4
  unfold transitionProbability totalWeight
  have hen : ∃ t : Transition 0 2, Enabled 1 1 0 2 polyMachine t (cfg1 2) :=
    ⟨.inr 0, by simp [Enabled, polyMachine, cfg1]⟩
  have he0 : Enabled 1 1 0 2 polyMachine (.inr 0) (cfg1 2) := by
    simp [Enabled, polyMachine, cfg1]
  have he1 : Enabled 1 1 0 2 polyMachine (.inr 1) (cfg1 2) := by
    simp [Enabled, polyMachine, cfg1]
  have hs0 : successor 1 1 0 2 polyMachine (.inr 0) (cfg1 2) = cfg1 3 := by
    ext <;> simp [successor, polyMachine, cfg1]
  have hs1 : successor 1 1 0 2 polyMachine (.inr 1) (cfg1 2) ≠ cfg1 3 := by
    intro h
    have h0 := congrFun (congrArg Prod.snd h) 0
    simp [successor, polyMachine, cfg1] at h0
  have hw0 : polyMachine.weight 1 1 0 2 (.inr 0) (cfg1 2).2 = 3 := by
    simp [Machine.weight, WeightData.value, polyMachine, polyOnePlusX, cfg1]
  have hw1 : polyMachine.weight 1 1 0 2 (.inr 1) (cfg1 2).2 = 1 := by
    simp [Machine.weight, WeightData.value, polyMachine, polyOne, cfg1]
  simp only [hen, ite_true]
  rw [Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add, Fin.sum_univ_two,
    Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add, Fin.sum_univ_two]
  simp only [he0, he1, hs0, hs1, true_and, and_false, ite_true, ite_false, add_zero, hw0, hw1]
  norm_num

end PolynomialWeights

/-! ### Nonnegative rational-coefficient polynomial weights (`WeightData.rationalPolynomial`) -/
section RationalPolynomialWeights

private noncomputable def ratTriangularPoly : MvPolynomial (Fin 1) ℚ :=
  1 + MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 0 +
    MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 0 ^ 2

private theorem ratTriangularPoly_coeff_nonneg (e : Fin 1 →₀ ℕ) :
    0 ≤ ratTriangularPoly.coeff e := by
  have hadd (p q : MvPolynomial (Fin 1) ℚ) : (p + q).coeff e = p.coeff e + q.coeff e :=
    DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) e
  unfold ratTriangularPoly
  rw [hadd, hadd, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> norm_num

private theorem ratTriangularPoly_eval (m : Counters 1) :
    MvPolynomial.eval (fun i ↦ (m i : ℚ)) ratTriangularPoly =
      ((1 + m 0 * (m 0 + 1) / 2 : ℕ) : ℚ) := by
  have heven : 2 ∣ m 0 * (m 0 + 1) := (Nat.even_mul_succ_self (m 0)).two_dvd
  unfold ratTriangularPoly
  simp only [map_add, map_one, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_div heven (by norm_num)]
  push_cast
  ring

private noncomputable def ratTriangularWeight : RationalPolynomialWeight 1 where
  coefficients := ratTriangularPoly
  coefficients_nonnegative := ratTriangularPoly_coeff_nonneg
  positiveConstant := by
    unfold ratTriangularPoly
    simp [MvPolynomial.constantCoeff_X]
  evaluatesPositive m :=
    ⟨⟨1 + m 0 * (m 0 + 1) / 2, by omega⟩, by simpa using ratTriangularPoly_eval m⟩

private noncomputable def ratOneWeight : RationalPolynomialWeight 1 where
  coefficients := 1
  coefficients_nonnegative e := by
    rw [MvPolynomial.coeff_one]
    split_ifs <;> norm_num
  positiveConstant := by simp
  evaluatesPositive _ := ⟨1, by simp⟩

private noncomputable def ratPolyMachine : Machine 1 1 0 2 where
  zeroTests i := Fin.elim0 i
  ordinary i :=
    match i with
    | ⟨0, _⟩ => { source := 0, pre := fun _ => 0, post := fun _ => 1, target := 0 }
    | ⟨1, _⟩ => { source := 0, pre := fun _ => 0, post := fun _ => 0, target := 0 }
  weights := .rationalPolynomial fun t =>
    match t with
    | .inl i => Fin.elim0 i
    | .inr ⟨0, _⟩ => ratTriangularWeight
    | .inr ⟨1, _⟩ => ratOneWeight

example :
    (probabilisticCounterMachineChain 1 1 0 2 ratPolyMachine (cfg1 0)).1.transition
      (cfg1 2) (cfg1 3) = (4 : ℝ≥0∞) / 5 := by
  change transitionProbability 1 1 0 2 ratPolyMachine (cfg1 2) (cfg1 3) = (4 : ℝ≥0∞) / 5
  have hw0 : ratPolyMachine.weight 1 1 0 2 (.inr 0) (cfg1 2).2 = 4 := by
    have hspec := Classical.choose_spec (ratTriangularWeight.evaluatesPositive (cfg1 2).2)
    have hev := ratTriangularPoly_eval (cfg1 2).2
    have hq : ((Classical.choose (ratTriangularWeight.evaluatesPositive (cfg1 2).2) : ℕ+) : ℚ) =
        (4 : ℚ) := by
      calc
        ((Classical.choose (ratTriangularWeight.evaluatesPositive (cfg1 2).2) : ℕ+) : ℚ)
            = MvPolynomial.eval (fun i ↦ ((cfg1 2).2 i : ℚ)) ratTriangularPoly := hspec.symm
        _ = ((1 + (cfg1 2).2 0 * ((cfg1 2).2 0 + 1) / 2 : ℕ) : ℚ) := hev
        _ = (4 : ℚ) := by simp [cfg1]
    have hnat :
        ((Classical.choose (ratTriangularWeight.evaluatesPositive (cfg1 2).2) : ℕ+) : ℕ) = 4 := by
      exact_mod_cast hq
    exact hnat
  have hw1 : ratPolyMachine.weight 1 1 0 2 (.inr 1) (cfg1 2).2 = 1 := by
    have hspec := Classical.choose_spec (ratOneWeight.evaluatesPositive (cfg1 2).2)
    have hq : ((Classical.choose (ratOneWeight.evaluatesPositive (cfg1 2).2) : ℕ+) : ℚ) =
        (1 : ℚ) := by
      rw [← hspec]
      simp [ratOneWeight]
    have hnat :
        ((Classical.choose (ratOneWeight.evaluatesPositive (cfg1 2).2) : ℕ+) : ℕ) = 1 := by
      exact_mod_cast hq
    exact hnat
  unfold transitionProbability totalWeight
  have hen : ∃ t : Transition 0 2, Enabled 1 1 0 2 ratPolyMachine t (cfg1 2) :=
    ⟨.inr 0, by simp [Enabled, ratPolyMachine, cfg1]⟩
  have hs0 : successor 1 1 0 2 ratPolyMachine (.inr 0) (cfg1 2) = cfg1 3 := by
    ext <;> simp [successor, ratPolyMachine, cfg1]
  have hs1 : successor 1 1 0 2 ratPolyMachine (.inr 1) (cfg1 2) ≠ cfg1 3 := by
    intro h
    have h0 := congrFun (congrArg Prod.snd h) 0
    simp [successor, ratPolyMachine, cfg1] at h0
  have he0 : Enabled 1 1 0 2 ratPolyMachine (.inr 0) (cfg1 2) := by
    simp [Enabled, ratPolyMachine, cfg1]
  have he1 : Enabled 1 1 0 2 ratPolyMachine (.inr 1) (cfg1 2) := by
    simp [Enabled, ratPolyMachine, cfg1]
  simp only [hen, ite_true]
  rw [Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add, Fin.sum_univ_two,
    Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add, Fin.sum_univ_two]
  simp only [hs0, hs1, he0, he1, and_true, and_false, ite_true, ite_false, add_zero, hw0, hw1]
  norm_num

end RationalPolynomialWeights

/-! ### Program-computed weights (`WeightData.program`) -/
section ProgramWeights

private def progMachine : Machine 1 1 0 1 where
  zeroTests i := Fin.elim0 i
  ordinary _ := { source := 0, pre := fun _ => 0, post := fun _ => 1, target := 0 }
  weights := .program (Nat.Partrec.Code.const 3) fun _ _ => ⟨3, by omega, by simp⟩

example :
    (probabilisticCounterMachineChain 1 1 0 1 progMachine (cfg1 0)).1.transition
      (cfg1 0) (cfg1 1) = 1 := by
  change transitionProbability 1 1 0 1 progMachine (cfg1 0) (cfg1 1) = 1
  have hw : progMachine.weight 1 1 0 1 (.inr 0) (cfg1 0).2 = 3 := by
    have hspec := Classical.choose_spec
      ((fun (_ : Transition 0 1) (_ : Counters 1) =>
        ⟨3, by omega, by simp⟩ :
          ∀ (t : Transition 0 1) (m : Counters 1),
            ∃ w : ℕ, 0 < w ∧
              (Nat.Partrec.Code.const 3).eval (weightArgument 1 0 1 t m) = Part.some w)
        (.inr 0) (cfg1 0).2)
    have heq : Part.some (progMachine.weight 1 1 0 1 (.inr 0) (cfg1 0).2) = Part.some 3 := by
      simpa [Machine.weight, WeightData.value, progMachine] using hspec.2.symm
    exact Part.some_injective heq
  unfold transitionProbability totalWeight
  have hen : ∃ t : Transition 0 1, Enabled 1 1 0 1 progMachine t (cfg1 0) :=
    ⟨.inr 0, by simp [Enabled, progMachine, cfg1]⟩
  have hs : successor 1 1 0 1 progMachine (.inr 0) (cfg1 0) = cfg1 1 := by
    ext <;> simp [successor, progMachine, cfg1]
  have he : Enabled 1 1 0 1 progMachine (.inr 0) (cfg1 0) := by
    simp [Enabled, progMachine, cfg1]
  simp only [hen, ite_true]
  rw [Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add, Fin.sum_univ_one,
    Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add, Fin.sum_univ_one]
  simp only [hs, he, and_true, ite_true, hw]
  exact ENNReal.div_self (by norm_num) (by norm_num)

end ProgramWeights

end CSLibExtTest.TheoryOfComputation.ProbabilisticCounterMachines
