/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Dynamics/PointwiseErgodicTheorems.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), module `LeanEval.Dynamics.PointwiseErgodicTheorems`,
problem `annals_pointwise_ergodic_theorems` (manifest
`manifests/problems/annals_pointwise_ergodic_theorems.toml`, rev 1, submitter David Ledvinka,
status active), whose statement is taken from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
`AnnalsChallenge/AnnalsOfMathematics/2022-195-3-PointwiseErgodicTheorems.lean`. Source: B. Krause,
M. Mirek, and T. Tao, `Pointwise ergodic theorems for non-conventional bilinear polynomial
averages`, Annals of Math, 195 (3) 2022.

Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except
in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License. lean-eval ships no `NOTICE` file.

Attribution and modification notice (Apache License 2.0, Section 4): the adapted portions are the
statement and docstring of `theorem_1_17_i`. ATLAS converted the `@[eval_problem]` theorem into a
Batteries `theorem_wanted`, replaced `EvalTools.Markers` with `Batteries.Util.ProofWanted`, inlined
any `LeanEval` helper modules and placed the declarations in the
`MathlibExt.Dynamics.PointwiseErgodicTheoremsWanted` namespace, recording the theorem as a wanted
statement. ATLAS subsequently moved the theorem to this module and supplied the proof. The
mathematical statement is unchanged.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import MathlibExt.Dynamics.PointwiseErgodicTheoremsShared
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import MathlibExt.Dynamics.Ergodic.PolynomialAverages.LpConvergence
import MathlibExt.Dynamics.Ergodic.PolynomialAverages.PolynomialSequence

/-!
# The mean ergodic theorem for bilinear polynomial averages

`theorem_1_17_i`: for a measure preserving invertible transformation `T` of a σ-finite measure
space, an integer polynomial `P` of degree at least `2`, exponents `1 < p₁, p₂ < ∞` with
`p₁⁻¹ + p₂⁻¹ = p⁻¹ ≤ 1`, and functions `f ∈ L^{p₁}` and `g ∈ L^{p₂}`, the averages over
`1 ≤ n ≤ N` of `f (T ^ n x) * g (T ^ P(n) x)` converge in `L^p` as `N → ∞`. This is part (i) of
Theorem 1.17 of Krause, Mirek and Tao. The general statement, for two polynomial sequences of
exponents whose difference is not constant, is
`MathlibExt.Dynamics.PolynomialAverages.exists_tendsto_eLpNorm_complexAvg_sub`.
-/

@[expose] public section

namespace MathlibExt.Dynamics.PointwiseErgodicTheoremsWanted

namespace PointwiseErgodicTheorems

open MeasureTheory Polynomial Finset Filter Topology

open scoped ENNReal NNReal PNat

open MathlibExt.Dynamics.PolynomialAverages

/- We assume that `(X, μ, T)` is a Measure-preserving system. That is `(X, μ)` is a
`σ`-finite measure space, and `T : X → X` is an invertible bimeasurable map that is
measure preserving in the sense that `μ(T(E)) = μ(E)` for all measurable `E`.-/
variable {𝓧 : Type*} [σX : MeasurableSpace 𝓧] {μ : Measure 𝓧} [SigmaFinite μ]
  {T : 𝓧 ≃ᵐ 𝓧} (hT : MeasurePreserving T μ μ)

include hT

/- Let `P : ℤ[X]` be a polynomial with degree at least `2`. -/
variable {P : ℤ[X]} (hP : P.degree ≥ 2)

include hP

/- Let `p₁, p₂, p` be real numbers such that `1 < p₁, p₂ < ∞` and `p₁⁻¹ + p₂⁻¹ = p⁻¹ ≤ 1`. -/
variable {p₁ p₂ p : ℝ≥0∞} (h₁p₁ : 1 < p₁) (h₁p₂ : 1 < p₂) (h₂p₁ : p₁ < ∞) (h₂p₂ : p₂ < ∞)
  (hp₁p₂p : p₁⁻¹ + p₂⁻¹ = p⁻¹) (hp : p⁻¹ ≤ 1)

include h₁p₁ h₁p₂ h₂p₁ h₁p₂ h₂p₂ hp₁p₂p hp

-- The proof uses neither the σ-finiteness of `μ` nor the hypotheses `1 < p₁` and `1 < p₂`; the
-- statement keeps them from the source.
set_option linter.unusedSectionVars false in
/--
**Mean ergodic theorem for bilinear polynomial averages.** Let $(X, \mu)$ be a $\sigma$-finite
measure space and let $T : X \to X$ be a measurable bijection with measurable inverse that
preserves $\mu$. Let $P \in \mathbb{Z}[t]$ have degree at least $2$, and let
$p_1, p_2 \in (1, \infty)$ and $p \in [0, \infty]$ satisfy $p_1^{-1} + p_2^{-1} = p^{-1}$ and
$p^{-1} \le 1$. For a real number $N \ge 0$, functions $f, g : X \to \mathbb{C}$ and $x \in X$ let

$$A_N(f, g)(x) = \frac{1}{\lfloor N \rfloor}
\sum_{n=1}^{\lfloor N \rfloor} f(T^n x)\, g(T^{P(n)} x),$$

with $A_N(f, g)(x) = 0$ when $\lfloor N \rfloor = 0$, where $T^k$ for $k \in \mathbb{Z}$ is the
$k$-th power of $T$ in the group of bijections of $X$. Then for all
$f \in L^{p_1}(\mu)$ and $g \in L^{p_2}(\mu)$ with values in $\mathbb{C}$ there is a function
$h : X \to \mathbb{C}$ in $L^p(\mu)$ such that $\|A_N(f, g) - h\|_{L^p(\mu)} \to 0$ as the real
number $N$ tends to $\infty$.

This is Theorem 1.17(i) of Krause, Mirek and Tao.

Source: B. Krause, M. Mirek, and T. Tao, `Pointwise ergodic theorems for non-conventional bilinear polynomial averages`, Annals of Math, 195 (3) 2022. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2022-195-3-PointwiseErgodicTheorems.lean Via leanprover/lean-eval@38361be, problem `annals_pointwise_ergodic_theorems`.
-/
theorem theorem_1_17_i {f g : 𝓧 → ℂ} (hf : MemLp f p₁ μ) (hg : MemLp g p₂ μ) :
    ∃ h : 𝓧 → ℂ, MemLp h p μ ∧
    Tendsto (fun N ↦ eLpNorm (A T N (X : ℤ[X]) P f g - h) p μ) atTop (𝓝 0) := by
  let q₁ : ℕ → ℤ := fun n => ((n + 1 : ℕ) : ℤ)
  let q₂ : ℕ → ℤ := fun n => P.eval ((n + 1 : ℕ) : ℤ)
  -- the averages are the averages along the sequences `q₁` and `q₂`
  have hA : ∀ N : ℝ≥0, A T N (X : ℤ[X]) P f g = complexAvg T q₁ q₂ f g ⌊N⌋₊ := by
    intro N
    funext x
    rw [A, complexAvg]
    congr 1
    have h1 : Icc 1 ⌊N⌋₊ = Ico (0 + 1) (⌊N⌋₊ + 1) := by
      ext n
      simp only [mem_Icc, mem_Ico]
      omega
    rw [h1, ← sum_Ico_add' _ 0 ⌊N⌋₊ 1, range_eq_Ico]
    simp only [eval_X, q₁, q₂]
  obtain ⟨e, he⟩ := exists_isPolySeq_eval P
  have hq₁ : IsPolySeq (max 1 e) q₁ := by
    refine IsPolySeq.of_le (le_max_left 1 e) ?_
    intro h n
    simp only [fwdDiff, q₁]
    push_cast
    ring
  have hq₂ : IsPolySeq (max 1 e) q₂ := (he.shift 1).of_le (le_max_right 1 e)
  -- the difference of the sequences is not constant, because the degree of `P` is at least two
  have hnc : ¬ IsPolySeq 0 (q₂ - q₁) := by
    intro h
    have h1 : P = X + C ((q₂ - q₁) 0) := by
      refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ => ((n + 1 : ℕ) : ℤ)) (fun a b hab => by simpa using hab) fun n => ?_)
      have h2 := h n
      simp only [Pi.sub_apply, q₁, q₂] at h2
      simp only [Set.mem_ofPred_eq, eval_add, eval_X, eval_C, Pi.sub_apply, q₁, q₂]
      linarith
    rw [h1, degree_X_add_C] at hP
    exact absurd hP (by decide)
  have : ENNReal.HolderTriple p₁ p₂ p := ⟨hp₁p₂p⟩
  obtain ⟨h, hh, hlim⟩ := exists_tendsto_eLpNorm_complexAvg_sub hT hq₁ hq₂ hnc
    (ENNReal.inv_le_one.1 hp) h₂p₁.ne h₂p₂.ne hf hg
  refine ⟨h, hh, ?_⟩
  simp only [hA]
  exact hlim.comp tendsto_nat_floor_atTop

end PointwiseErgodicTheorems

end MathlibExt.Dynamics.PointwiseErgodicTheoremsWanted
