/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.JuntaCovarianceTests
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped NNReal

/-- **Small bias fools functions of bounded spectral norm.** Let $\phi$ be a nonnegative density
of uniform mean one on the Boolean cube, with every nonconstant parity expectation bounded in
absolute value by $\varepsilon\ge0$. For any real-valued test function $f$, the difference between
its means under $\phi$ and under the uniform distribution has magnitude at most $\varepsilon$
times the sum of the absolute Fourier coefficients of $f$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.1, Definition 6.5, p. 144, and §6.4, Lemma 6.38, p. 157. The bound
is the case $k=n$ of the covariance bound `BooleanCube.regularity_junta_covariance`. -/
theorem smallBias_mean_error_le {n : ℕ} (φ : BoolCube n → ℝ≥0) (f : BoolCube n → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hn : (𝔼 x, (φ x : ℝ)) = 1)
    (hb : ∀ S : Finset (Fin n), S ≠ ∅ → |boolFourierCoeff n (fun x => (φ x : ℝ)) S| ≤ ε) :
    |(𝔼 x, (φ x : ℝ) * f x) - 𝔼 x, f x| ≤ ε * ∑ S, |boolFourierCoeff n f S| := by
  have h := (regularity_junta_covariance (fun x => (φ x : ℝ)) n hε).1
    (fun S hS _ => hb S hS) f (multilinearDegreeLE_of_dimension_le f le_rfl)
  simpa only [hn, one_mul] using h

end BooleanCube
