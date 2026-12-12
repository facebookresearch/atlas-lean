/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.BooleanCube
public import MathlibExt.Probability.HoeffdingBounded
public import CSLibExt.MachineLearning.PACLearning.UniformBooleanExamples
public import Mathlib.Algebra.Order.Round

@[expose] public section

namespace Cslib.MachineLearning.ExactBooleanLearningWanted

open BooleanCube MeasureTheory
open Cslib.MachineLearning.PACLearning
open scoped BigOperators NNReal ENNReal

/-- For natural numbers `n, k`, the family of subsets `S ⊆ {0, …, n-1}` with `|S| ≤ k`, including
the empty set. -/
def lowDegreeIndices (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ k)

/-- For `m` labelled Boolean vectors `(x_j, y_j)` and a coordinate set `S`, the coefficient is
`m⁻¹ ∑_{j=1}^m σ(y_j) ∏_{i ∈ S} σ(x_{j,i})`, where `σ(true) = 1` and `σ(false) = -1`. It is zero
when `m = 0`. -/
noncomputable def empiricalCoeff (n m : ℕ) (data : LabeledSample (BoolCube n) Bool m)
    (S : Finset (Fin n)) : ℝ :=
  (∑ j : Fin m, cubeVal (data j).2 * cubeChi n S (data j).1) / (m : ℝ)

/-- Round low-degree estimates to the lattice of spacing `2 / 2^k = 2^(1-k)`;
assign zero to higher-degree coefficients. Mathlib's `round` breaks ties upward. -/
noncomputable def roundedCoeff (n k m : ℕ) (data : LabeledSample (BoolCube n) Bool m)
    (S : Finset (Fin n)) : ℝ :=
  if S.card ≤ k then
    (2 / (2 : ℝ) ^ k) * (round (empiricalCoeff n m data S / (2 / (2 : ℝ) ^ k)) : ℝ)
  else 0

/-- The Fourier polynomial reconstructed from the rounded coefficients. -/
noncomputable def reconstruction (n k m : ℕ) (data : LabeledSample (BoolCube n) Bool m)
    (x : BoolCube n) : ℝ :=
  ∑ S ∈ lowDegreeIndices n k, roundedCoeff n k m data S * cubeChi n S x

/-- Predict the sign of the reconstructed polynomial, choosing true at zero. -/
noncomputable def fourierLearner (n k m : ℕ) : Learner (BoolCube n) Bool m :=
  fun data x => by
    classical
    exact decide (0 ≤ reconstruction n k m data x)

/-- **Exact learning of Boolean functions of Fourier degree at most `k`.** For `k ≥ 1`
and `0 < δ < 1`, let `N` count the Fourier indices of size at most `k`. With at least
`2 * 4^k * log (2N/δ)` independent uniform examples labeled by any target whose sign
representation has Fourier degree at most `k`, all empirical low-degree coefficients
are strictly within `2^(-k)` of their true values with probability at least `1 - δ`.
On the same event, lattice rounding recovers every Fourier coefficient, reconstruction
equals the target's sign representation, and the learner returns the target exactly.
Thus the class is learned with error zero and failure probability at most `δ`.

The final conjunct gives a sample size `m` with
`m ≤ ⌈4 * 4^k * (k * log (n+1) + log (1/δ))⌉` and `m ≤ 4 * 4^k * (k * log (n+1) + log (1/δ)) + 1`
for which the learner learns the class with error zero and failure probability at most `δ`,
that is `O(1 + 4^k * (k * log (n+1) + log (1/δ)))` examples. No condition `k ≤ n` is imposed.

Source: Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
§3.4, Theorem 3.36 and Exercises 1.11(b), 3.36, for exact learning and coefficient rounding.
The explicit sample and ceiling bounds are the quantitative formulation here, not bounds
stated in Theorem 3.36.
-/
public theorem_wanted exact_learning_of_fourier_degree_le (n k : ℕ) (hk : 1 ≤ k)
    (δ : ℝ≥0) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let N := (lowDegreeIndices n k).card
    N ≤ (n + 1) ^ k ∧
    (∀ m : ℕ, 2 * (4 : ℝ) ^ k * Real.log (2 * (N : ℝ) / (δ : ℝ)) ≤ (m : ℝ) →
      (∀ f : BoolCube n → Bool, MultilinearDegreeLE n (cubeVal ∘ f) k →
        ENNReal.ofReal (1 - (δ : ℝ)) ≤
          Measure.pi (fun _ : Fin m =>
            Measure.uniformOfFinset (Finset.univ : Finset (BoolCube n)))
            {s : Fin m → BoolCube n |
              (∀ S : Finset (Fin n), S.card ≤ k →
                |empiricalCoeff n m (fun j => (s j, f (s j))) S -
                  boolFourierCoeff n (cubeVal ∘ f) S| < 1 / (2 : ℝ) ^ k) ∧
              (∀ S : Finset (Fin n),
                roundedCoeff n k m (fun j => (s j, f (s j))) S =
                  boolFourierCoeff n (cubeVal ∘ f) S) ∧
              reconstruction n k m (fun j => (s j, f (s j))) = cubeVal ∘ f ∧
              fourierLearner n k m (fun j => (s j, f (s j))) = f}) ∧
      LearnsUniformExamples (fourierLearner n k m)
        {f | MultilinearDegreeLE n (cubeVal ∘ f) k} 0 δ) ∧
    (∃ m : ℕ,
      m ≤ ⌈4 * (4 : ℝ) ^ k *
        ((k : ℝ) * Real.log (n + 1) + Real.log (1 / (δ : ℝ)))⌉₊ ∧
      (m : ℝ) ≤ 4 * (4 : ℝ) ^ k *
        ((k : ℝ) * Real.log (n + 1) + Real.log (1 / (δ : ℝ))) + 1 ∧
      LearnsUniformExamples (fourierLearner n k m)
        {f | MultilinearDegreeLE n (cubeVal ∘ f) k} 0 δ)

end Cslib.MachineLearning.ExactBooleanLearningWanted
