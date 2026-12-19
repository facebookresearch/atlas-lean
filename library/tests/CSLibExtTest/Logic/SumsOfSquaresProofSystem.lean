/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.SumsOfSquaresProofSystem
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Tests for multiplier-bound SoS agreement

Concrete instances of
`MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds`:
inequality derivations (nonzero, zero hypothesis, zero multiplier and
Boolean-axiom hypothesis), refutations (membership and Boolean-axiom
hypotheses), mixed derivations, degree bounds, monomial size, split multipliers
and the `x₁` contrast.
-/

namespace CSLibExtTest.Logic.SumsOfSquaresProofSystem

open scoped BigOperators

private noncomputable def testP : Finset (MvPolynomial (Fin 2) Real) :=
  {MvPolynomial.X 0}

example : MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundDerivation
    testP 1 (MvPolynomial.X 0) 0 0 (fun _ : Fin 1 => MvPolynomial.X 0)
    (fun _ : Fin 1 => 1) := by
  have hiff :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.1
      2 1 testP 1 (MvPolynomial.X 0) 0 0 (fun _ : Fin 1 => MvPolynomial.X 0)
      (fun _ : Fin 1 => 1)
  apply hiff.mp
  rw [Cslib.Logic.SoS.inequalityDerivation_iff]
  refine ⟨⟨IsSumSq.zero, by simp⟩, fun i => ?_, by simp⟩
  refine ⟨Or.inl ?_, IsSumSq.one, ?_⟩
  · simp [testP]
  · simp

private noncomputable def testPZero : Finset (MvPolynomial (Fin 2) Real) := {0}

example : Cslib.Logic.SoS.InequalityDerivation testPZero 1 0 0 0
    (fun _ : Fin 1 => 0) (fun _ : Fin 1 => MvPolynomial.X 0 ^ 2) := by
  have hiff :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.1
      2 1 testPZero 1 0 0 0 (fun _ : Fin 1 => 0)
      (fun _ : Fin 1 => MvPolynomial.X 0 ^ 2)
  apply hiff.mpr
  unfold MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundDerivation
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.IsSOSBounded
  have hsq : IsSumSq (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) Real) := by
    rw [pow_two]
    exact IsSumSq.mul_self _
  refine ⟨⟨IsSumSq.zero, by simp⟩, fun i => ?_, by simp⟩
  refine ⟨Or.inl ?_, hsq, Or.inl rfl⟩
  simp [testPZero]

example : MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundDerivation
    testP 0 0 0 0 (fun _ : Fin 1 => MvPolynomial.X 0) (fun _ : Fin 1 => 0) := by
  have hiff :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.1
      2 1 testP 0 0 0 0 (fun _ : Fin 1 => MvPolynomial.X 0) (fun _ : Fin 1 => 0)
  apply hiff.mp
  rw [Cslib.Logic.SoS.inequalityDerivation_iff]
  refine ⟨⟨IsSumSq.zero, by simp⟩, fun i => ?_, by simp⟩
  refine ⟨Or.inl ?_, IsSumSq.zero, ?_⟩
  · simp [testP]
  · simp

example : MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundDerivation
    testP 2 (-(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0)) 0 0
    (fun _ : Fin 1 => -(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0))
    (fun _ : Fin 1 => 1) := by
  have hiff :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.1
      2 1 testP 2 (-(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0)) 0 0
      (fun _ : Fin 1 => -(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0))
      (fun _ : Fin 1 => 1)
  apply hiff.mp
  rw [Cslib.Logic.SoS.inequalityDerivation_iff]
  have hdeg : (-(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0) :
      MvPolynomial (Fin 2) Real).totalDegree ≤ 2 := by
    rw [MvPolynomial.totalDegree_neg]
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    simp [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X]
  refine ⟨⟨IsSumSq.zero, by simp⟩, fun i => ?_, by simp⟩
  refine ⟨Or.inr ⟨0, Or.inr (neg_sub _ _)⟩, IsSumSq.one, ?_⟩
  simpa using hdeg

example : Cslib.Logic.SoS.InequalityDerivation testP 2
    (-(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0)) 0 0
    (fun _ : Fin 1 => -(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0))
    (fun _ : Fin 1 => 1) := by
  have hiff :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.1
      2 1 testP 2 (-(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0)) 0 0
      (fun _ : Fin 1 => -(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0))
      (fun _ : Fin 1 => 1)
  apply hiff.mpr
  unfold MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundDerivation
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.IsSOSBounded
  have hdeg : (-(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0) :
      MvPolynomial (Fin 2) Real).totalDegree ≤ 2 := by
    rw [MvPolynomial.totalDegree_neg]
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    simp [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X]
  refine ⟨⟨IsSumSq.zero, by simp⟩, fun i => ?_, by simp⟩
  refine ⟨Or.inr ⟨0, Or.inr rfl⟩, IsSumSq.one, Or.inr (Or.inr ?_)⟩
  have ha : ((fun _ : Fin 1 =>
      (-(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0) :
        MvPolynomial (Fin 2) Real)) i).totalDegree ≤ 2 := by
    simpa using hdeg
  have hq : ((fun _ : Fin 1 => (1 : MvPolynomial (Fin 2) Real)) i).totalDegree = 0 := by
    simp
  omega

private noncomputable def testPRef : Finset (MvPolynomial (Fin 2) Real) :=
  {-MvPolynomial.X 0 ^ 2 - 1}

example : MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundRefutation
    testPRef 2 (MvPolynomial.X 0 ^ 2)
    (fun _ : Fin 1 => -MvPolynomial.X 0 ^ 2 - 1) (fun _ : Fin 1 => 1) := by
  have hiff :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.1
      2 1 testPRef 2 (MvPolynomial.X 0 ^ 2)
      (fun _ : Fin 1 => -MvPolynomial.X 0 ^ 2 - 1) (fun _ : Fin 1 => 1)
  apply hiff.mp
  rw [Cslib.Logic.SoS.inequalityRefutation_iff]
  have hsq : IsSumSq (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) Real) := by
    rw [pow_two]
    exact IsSumSq.mul_self _
  have hdeg : (-MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) Real).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X_pow]
    simp
  refine ⟨⟨hsq, by simp [MvPolynomial.totalDegree_X_pow]⟩, fun i => ?_, by simp; ring⟩
  refine ⟨Or.inl ?_, IsSumSq.one, ?_⟩
  · simp [testPRef]
  · simpa using hdeg

example : Cslib.Logic.SoS.InequalityRefutation testPRef 2 (MvPolynomial.X 0 ^ 2)
    (fun _ : Fin 1 => -MvPolynomial.X 0 ^ 2 - 1) (fun _ : Fin 1 => 1) := by
  have hiff :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.1
      2 1 testPRef 2 (MvPolynomial.X 0 ^ 2)
      (fun _ : Fin 1 => -MvPolynomial.X 0 ^ 2 - 1) (fun _ : Fin 1 => 1)
  apply hiff.mpr
  unfold MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundRefutation
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundDerivation
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.IsSOSBounded
  have hsq : IsSumSq (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) Real) := by
    rw [pow_two]
    exact IsSumSq.mul_self _
  have hdeg : (-MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) Real).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X_pow]
    simp
  refine ⟨⟨hsq, by simp [MvPolynomial.totalDegree_X_pow]⟩, fun i => ?_, by simp; ring⟩
  refine ⟨Or.inl ?_, IsSumSq.one, Or.inr (Or.inr ?_)⟩
  · simp [testPRef]
  · have ha : ((fun _ : Fin 1 =>
        (-MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) Real)) i).totalDegree ≤ 2 := by
      simpa using hdeg
    have hq : ((fun _ : Fin 1 => (1 : MvPolynomial (Fin 2) Real)) i).totalDegree = 0 := by
      simp
    omega

private noncomputable def testARefBool : Fin 2 → MvPolynomial (Fin 2) Real :=
  fun i => if i = 0 then (-MvPolynomial.X 0 ^ 2 - 1)
    else (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0)

private noncomputable def testQRefBool : Fin 2 → MvPolynomial (Fin 2) Real :=
  fun i => if i = 0 then 1 else 0

private theorem testARefBool_zero :
    testARefBool 0 = -MvPolynomial.X 0 ^ 2 - 1 := by
  simp [testARefBool]

private theorem testARefBool_ne_zero {i : Fin 2} (hi : i ≠ 0) :
    testARefBool i = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 := by
  simp [testARefBool, hi]

private theorem testQRefBool_zero : testQRefBool 0 = 1 := by
  simp [testQRefBool]

private theorem testQRefBool_ne_zero {i : Fin 2} (hi : i ≠ 0) :
    testQRefBool i = 0 := by
  simp [testQRefBool, hi]

example : MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundRefutation
    testPRef 2 (MvPolynomial.X 0 ^ 2) testARefBool testQRefBool := by
  have hiff :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.1
      2 2 testPRef 2 (MvPolynomial.X 0 ^ 2) testARefBool testQRefBool
  apply hiff.mp
  rw [Cslib.Logic.SoS.inequalityRefutation_iff]
  have hsq : IsSumSq (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) Real) := by
    rw [pow_two]
    exact IsSumSq.mul_self _
  have hdeg0 : (-MvPolynomial.X 0 ^ 2 - 1 :
      MvPolynomial (Fin 2) Real).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X_pow]
    simp
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  have hsum : ∑ i : Fin 2, testARefBool i * testQRefBool i =
      -MvPolynomial.X 0 ^ 2 - 1 := by
    rw [Fin.sum_univ_two, testARefBool_zero, testQRefBool_zero,
      testARefBool_ne_zero h1, testQRefBool_ne_zero h1]
    simp
  refine ⟨⟨hsq, by simp [MvPolynomial.totalDegree_X_pow]⟩, fun i => ?_, ?_⟩
  · by_cases hi : i = 0
    · subst hi
      rw [testARefBool_zero, testQRefBool_zero]
      refine ⟨Or.inl ?_, IsSumSq.one, ?_⟩
      · simp [testPRef]
      · simpa using hdeg0
    · rw [testARefBool_ne_zero hi, testQRefBool_ne_zero hi]
      refine ⟨Or.inr ⟨0, Or.inl rfl⟩, IsSumSq.zero, ?_⟩
      simp
  · rw [hsum]
    ring

example : Cslib.Logic.SoS.InequalityRefutation testPRef 2 (MvPolynomial.X 0 ^ 2)
    testARefBool testQRefBool := by
  have hiff :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.1
      2 2 testPRef 2 (MvPolynomial.X 0 ^ 2) testARefBool testQRefBool
  apply hiff.mpr
  unfold MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundRefutation
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundDerivation
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.IsSOSBounded
  have hsq : IsSumSq (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) Real) := by
    rw [pow_two]
    exact IsSumSq.mul_self _
  have hdeg0 : (-MvPolynomial.X 0 ^ 2 - 1 :
      MvPolynomial (Fin 2) Real).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X_pow]
    simp
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  have hsum : ∑ i : Fin 2, testARefBool i * testQRefBool i =
      -MvPolynomial.X 0 ^ 2 - 1 := by
    rw [Fin.sum_univ_two, testARefBool_zero, testQRefBool_zero,
      testARefBool_ne_zero h1, testQRefBool_ne_zero h1]
    simp
  refine ⟨⟨hsq, by simp [MvPolynomial.totalDegree_X_pow]⟩, fun i => ?_, ?_⟩
  · by_cases hi : i = 0
    · subst hi
      rw [testARefBool_zero, testQRefBool_zero]
      refine ⟨Or.inl ?_, IsSumSq.one, Or.inr (Or.inr ?_)⟩
      · simp [testPRef]
      · have hq : ((1 : MvPolynomial (Fin 2) Real)).totalDegree = 0 := by simp
        omega
    · rw [testARefBool_ne_zero hi, testQRefBool_ne_zero hi]
      exact ⟨Or.inr ⟨0, Or.inl rfl⟩, IsSumSq.zero, Or.inr (Or.inl rfl)⟩
  · rw [hsum]
    simp only [map_zero, sub_zero]
    ring

example : MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundMixedDerivation
    testP (fun _ : Fin 1 => MvPolynomial.X 1) 2
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1) 0 0
    (fun _ : Fin 1 => MvPolynomial.X 0) (fun _ : Fin 1 => 1)
    (fun _ : Fin 1 => MvPolynomial.X 0) (fun _ : Fin 2 => 1) := by
  have hiff :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.2.1
      2 1 1 testP (fun _ : Fin 1 => MvPolynomial.X 1) 2
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1) 0 0
      (fun _ : Fin 1 => MvPolynomial.X 0) (fun _ : Fin 1 => 1)
      (fun _ : Fin 1 => MvPolynomial.X 0) (fun _ : Fin 2 => 1)
  apply hiff.mp
  rw [Cslib.Logic.SoS.mixedDerivation_iff]
  refine ⟨⟨IsSumSq.zero, by simp⟩, fun i => ?_, fun i => ?_, fun j => ?_, by simp; ring⟩
  · refine ⟨?_, IsSumSq.one, ?_⟩
    · simp [testP]
    · simp
  · have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) Real) ≠ 0 :=
      MvPolynomial.X_ne_zero (0 : Fin 2)
    have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) Real) ≠ 0 :=
      MvPolynomial.X_ne_zero (1 : Fin 2)
    rw [MvPolynomial.totalDegree_mul_of_isDomain h0 h1, MvPolynomial.totalDegree_X,
      MvPolynomial.totalDegree_X]
  · rw [one_mul]
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    simp [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X]

example : Cslib.Logic.SoS.MixedDerivation testP (fun _ : Fin 1 => MvPolynomial.X 1) 2
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1) 0 0
    (fun _ : Fin 1 => MvPolynomial.X 0) (fun _ : Fin 1 => 1)
    (fun _ : Fin 1 => MvPolynomial.X 0) (fun _ : Fin 2 => 1) := by
  have hiff :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.2.1
      2 1 1 testP (fun _ : Fin 1 => MvPolynomial.X 1) 2
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1) 0 0
      (fun _ : Fin 1 => MvPolynomial.X 0) (fun _ : Fin 1 => 1)
      (fun _ : Fin 1 => MvPolynomial.X 0) (fun _ : Fin 2 => 1)
  apply hiff.mpr
  unfold MathlibExt.Logic.SumsOfSquaresProofSystemWanted.MultiplierBoundMixedDerivation
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.IsSOSBounded
  refine ⟨⟨IsSumSq.zero, by simp⟩, fun i => ?_, fun i => ?_, fun j => ?_, by simp; ring⟩
  · refine ⟨?_, IsSumSq.one, Or.inr (Or.inr ?_)⟩
    · simp [testP]
    · have ha : ((fun _ : Fin 1 =>
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) Real)) i).totalDegree = 1 := by
        simp [MvPolynomial.totalDegree_X]
      have hq : ((fun _ : Fin 1 => (1 : MvPolynomial (Fin 2) Real)) i).totalDegree = 0 := by
        simp
      omega
  · have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) Real) ≠ 0 :=
      MvPolynomial.X_ne_zero (0 : Fin 2)
    have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) Real) ≠ 0 :=
      MvPolynomial.X_ne_zero (1 : Fin 2)
    rw [MvPolynomial.totalDegree_mul_of_isDomain h0 h1, MvPolynomial.totalDegree_X,
      MvPolynomial.totalDegree_X]
  · rw [one_mul]
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    simp [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X]

example : Cslib.Logic.SoS.degree (MvPolynomial.X 0 : MvPolynomial (Fin 2) Real)
    (fun _ : Fin 1 => MvPolynomial.X 1 * MvPolynomial.X 0) ≤ 2 := by
  have hiff :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.2.2.1
      2 1 (MvPolynomial.X 0) (fun _ : Fin 1 => MvPolynomial.X 1 * MvPolynomial.X 0) 2
  apply hiff.mpr
  constructor
  · simp [MvPolynomial.totalDegree_X]
  · intro i
    have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) Real) ≠ 0 :=
      MvPolynomial.X_ne_zero (1 : Fin 2)
    have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) Real) ≠ 0 :=
      MvPolynomial.X_ne_zero (0 : Fin 2)
    rw [MvPolynomial.totalDegree_mul_of_isDomain h1 h0, MvPolynomial.totalDegree_X,
      MvPolynomial.totalDegree_X]

example : ¬ Cslib.Logic.SoS.degree (MvPolynomial.X 0 : MvPolynomial (Fin 2) Real)
    (fun _ : Fin 1 => MvPolynomial.X 1 * MvPolynomial.X 0) ≤ 1 := by
  have hiff :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.2.2.1
      2 1 (MvPolynomial.X 0) (fun _ : Fin 1 => MvPolynomial.X 1 * MvPolynomial.X 0) 1
  rw [hiff]
  intro h
  have ht := h.2 0
  have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) Real) ≠ 0 :=
    MvPolynomial.X_ne_zero (1 : Fin 2)
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) Real) ≠ 0 :=
    MvPolynomial.X_ne_zero (0 : Fin 2)
  have hdeg : (MvPolynomial.X 1 * MvPolynomial.X 0 : MvPolynomial (Fin 2) Real).totalDegree
      = 2 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain h1 h0, MvPolynomial.totalDegree_X,
      MvPolynomial.totalDegree_X]
  rw [hdeg] at ht
  exact (by decide : ¬ (2 : ℕ) ≤ 1) ht

example : Cslib.Logic.SoS.degree (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) Real)
    (fun i : Fin 1 => (fun _ : Fin 1 =>
      (-MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) Real)) i *
      (fun _ : Fin 1 => (1 : MvPolynomial (Fin 2) Real)) i) =
    Finset.univ.sup (fun i : Fin 1 =>
      ((fun _ : Fin 1 => (-MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) Real)) i *
        (fun _ : Fin 1 => (1 : MvPolynomial (Fin 2) Real)) i).totalDegree) := by
  have hsq : IsSumSq (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) Real) := by
    rw [pow_two]
    exact IsSumSq.mul_self _
  have hdeg : (-MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) Real).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X_pow]
    simp
  have href : Cslib.Logic.SoS.InequalityRefutation testPRef 2 (MvPolynomial.X 0 ^ 2)
      (fun _ : Fin 1 => (-MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) Real))
      (fun _ : Fin 1 => (1 : MvPolynomial (Fin 2) Real)) := by
    rw [Cslib.Logic.SoS.inequalityRefutation_iff]
    refine ⟨⟨hsq, by simp [MvPolynomial.totalDegree_X_pow]⟩, fun i => ?_, by simp; ring⟩
    refine ⟨Or.inl ?_, IsSumSq.one, ?_⟩
    · simp [testPRef]
    · simpa using hdeg
  exact MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.2.2.2.1
    2 1 testPRef 2 (MvPolynomial.X 0 ^ 2)
    (fun _ : Fin 1 => (-MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) Real))
    (fun _ : Fin 1 => (1 : MvPolynomial (Fin 2) Real)) href

example : Cslib.Logic.SoS.monomialSize (MvPolynomial.X 0 : MvPolynomial (Fin 2) Real)
    (fun _ : Fin 1 => MvPolynomial.X 1) =
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) Real).support.card +
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) Real).support.card := by
  have h :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.2.2.2.2.1
      2 1 (MvPolynomial.X 0) (fun _ : Fin 1 => MvPolynomial.X 1)
  simpa using h

example : (MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) Real).totalDegree
    ≤ 2 * ((3 - (MvPolynomial.X 0 : MvPolynomial (Fin 2) Real).totalDegree) / 2) := by
  have hf : (MvPolynomial.X 0 : MvPolynomial (Fin 2) Real) ≠ 0 :=
    MvPolynomial.X_ne_zero (0 : Fin 2)
  have hsPos : IsSumSq (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) Real) := by
    rw [pow_two]
    exact IsSumSq.mul_self _
  have hsNeg : IsSumSq (1 : MvPolynomial (Fin 2) Real) := IsSumSq.one
  have hdPos : (MvPolynomial.X 0 * MvPolynomial.X 0 ^ 2 :
      MvPolynomial (Fin 2) Real).totalDegree ≤ 3 := by
    have hpow : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) Real) ≠ 0 :=
      pow_ne_zero 2 hf
    rw [MvPolynomial.totalDegree_mul_of_isDomain hf hpow, MvPolynomial.totalDegree_X,
      MvPolynomial.totalDegree_X_pow]
  have hdNeg : (-MvPolynomial.X 0 * 1 : MvPolynomial (Fin 2) Real).totalDegree ≤ 3 := by
    simp [MvPolynomial.totalDegree_X]
  exact MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.2.2.2.2.2.1
    2 (MvPolynomial.X 0) (MvPolynomial.X 0 ^ 2) 1 3 hf hsPos hsNeg hdPos hdNeg

example (qPos qNeg : MvPolynomial (Fin 2) Real) (hsPos : IsSumSq qPos)
    (hsNeg : IsSumSq qNeg)
    (hdPos : (MvPolynomial.X 0 * qPos).totalDegree ≤ 2)
    (hdNeg : (-MvPolynomial.X 0 * qNeg).totalDegree ≤ 2) :
    (qPos - qNeg).totalDegree ≤ 0 := by
  have hsplit :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.2.2.2.2.2.1
      2 (MvPolynomial.X 0) qPos qNeg 2 (MvPolynomial.X_ne_zero (0 : Fin 2)) hsPos
      hsNeg hdPos hdNeg
  have hx :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.2.2.2.2.2.2
  rw [hx.2.1] at hsplit
  exact hsplit

example : ¬ (MvPolynomial.X 1 * MvPolynomial.X 0 :
    MvPolynomial (Fin 2) Real).totalDegree ≤ 1 := by
  have hx :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.2.2.2.2.2.2
  rw [hx.2.2]
  exact (by decide : ¬ (2 : ℕ) ≤ 1)

example : ¬ (MvPolynomial.X 0 : MvPolynomial (Fin 2) Real).totalDegree ≤ 0 := by
  have hx :=
    MathlibExt.Logic.SumsOfSquaresProofSystemWanted.sosCertificateModel_holds.2.2.2.2.2.2.2
  rw [hx.1]
  exact (by decide : ¬ (1 : ℕ) ≤ 0)

end CSLibExtTest.Logic.SumsOfSquaresProofSystem
