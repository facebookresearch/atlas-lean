/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.InformationTheory.FiniteEntropy

/-!
# Fourier entropy on the Boolean cube

`BooleanCube.boolSpectralSample` packages the squared Fourier coefficients as a probability
mass function. `BooleanCube.boolFourierEntropy` takes its Shannon entropy in bits.
-/

@[expose] public section

namespace BooleanCube

variable {n : ℕ}

/-- **Total Fourier weight of a Boolean function.** For $f : \{-1,1\}^n \to \{-1,1\}$, the
squares of its Fourier coefficients, normalized using the uniform measure, sum to $1$ over
all subsets of the $n$ coordinates.

Source: [R. O'Donnell, J. Wright and Y. Zhou, *The Fourier Entropy–Influence Conjecture for
certain classes of Boolean functions* (§2.1) (not read; unverified)][odonnell2011fei]. -/
theorem sum_boolFourierCoeff_sq_eq_one {f : BoolCube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ S, boolFourierCoeff n f S ^ 2 = 1 := by
  rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
  simp only [show ∀ x, f x ^ 2 = 1 from fun x => sq_eq_one_iff.mpr (hf x), Fintype.expect_const]

/-- **Spectral sample of a Boolean function.** For $f : \{-1,1\}^n \to \{-1,1\}$, the law of
its spectral sample assigns each $S \subseteq \{0,\dots,n-1\}$ probability $\hat f(S)^2$,
where $\hat f(S)$ is the uniform average of $f(x) \prod_{i \in S} x_i$ over the cube.

Source: [R. O'Donnell, *Analysis of Boolean Functions* (Definitions 1.17 and 1.18)
(not read; unverified)][odonnell2021boolean]. -/
noncomputable def boolSpectralSample (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    PMF (Finset (Fin n)) :=
  PMF.ofFintype (fun S => ENNReal.ofReal (boolFourierCoeff n f S ^ 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      sum_boolFourierCoeff_sq_eq_one hf, ENNReal.ofReal_one])

@[simp] theorem boolSpectralSample_apply (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (S : Finset (Fin n)) :
    boolSpectralSample f hf S = ENNReal.ofReal (boolFourierCoeff n f S ^ 2) :=
  rfl

/-- **Fourier entropy of a Boolean function.** For $f : \{-1,1\}^n \to \{-1,1\}$, let
$p_S$ be the square of the uniform average of $f(x) \prod_{i \in S} x_i$ over the cube.
The Fourier (or spectral) entropy of $f$ is the Shannon entropy in bits of this law on
subsets $S$ of the $n$ coordinates: $\sum_S p_S \log_2(1/p_S)$, with zero contribution
from $p_S = 0$.

Source: [R. O'Donnell, J. Wright and Y. Zhou, *The Fourier Entropy–Influence Conjecture for
certain classes of Boolean functions* (§§2 and 2.1) (not read; unverified)][odonnell2011fei]. -/
noncomputable def boolFourierEntropy (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) : ℝ :=
  InformationTheory.shannonEntropy (boolSpectralSample f hf)

theorem boolFourierEntropy_eq_sum (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    boolFourierEntropy f hf =
      ∑ S, boolFourierCoeff n f S ^ 2 * Real.logb 2 (1 / boolFourierCoeff n f S ^ 2) := by
  simp only [boolFourierEntropy, InformationTheory.shannonEntropy, boolSpectralSample_apply,
    ENNReal.toReal_ofReal (sq_nonneg _), Finset.sum_div, Real.negMulLog_def, one_div,
    Real.logb, Real.log_inv, mul_neg, neg_mul, neg_div, mul_div_assoc]

end BooleanCube
