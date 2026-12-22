/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Amplifying small bias by convolution.** Suppose a nonnegative density $\phi$ on the
Boolean cube has uniform mean one and all its nonconstant Fourier coefficients have absolute
value at most $\varepsilon$. The convolution of $d+1$ copies of $\phi$ is again a
nonnegative density of mean one and has bias at most $\varepsilon^{d+1}$. No sign condition on
$\varepsilon$ is needed: a nonconstant coefficient forces $\varepsilon \ge 0$, and on the cube of
dimension $0$ there are none, so the bias bound is vacuous there.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 6.4, p. 164, asks for the bias-power estimate for each positive
convolution power; §1.5, pp. 29–30, defines density and convolution. Mean-one normalization,
nonnegativity and the bias estimate for the stated iteration are proved here. -/
theorem convolution_power_bias {n : ℕ} (φ : BoolCube n → ℝ) {ε : ℝ}
    (hn : ∀ x, 0 ≤ φ x) (hm : (𝔼 x, φ x) = 1)
    (hb : ∀ S : Finset (Fin n), S ≠ ∅ → |boolFourierCoeff n φ S| ≤ ε) (d : ℕ) :
    let ψ := (boolConv φ)^[d] φ
    (∀ x, 0 ≤ ψ x) ∧ (𝔼 x, ψ x) = 1 ∧
      ∀ S : Finset (Fin n), S ≠ ∅ → |boolFourierCoeff n ψ S| ≤ ε ^ (d + 1) := by
  induction d with
  | zero => simpa using And.intro hn (And.intro hm hb)
  | succ d ih =>
    let ψ := (boolConv φ)^[d] φ
    obtain ⟨hψ, hmψ, hbψ⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨fun x => expect_nonneg fun y _ => mul_nonneg (hn y) (hψ _), ?_, ?_⟩
    · rw [expect_eq_boolFourierCoeff_empty, boolFourierCoeff_boolConv,
        ← expect_eq_boolFourierCoeff_empty, ← expect_eq_boolFourierCoeff_empty, hm, hmψ, mul_one]
    · intro S hS
      rw [boolFourierCoeff_boolConv, abs_mul, pow_succ, mul_comm (ε ^ (d + 1))]
      exact mul_le_mul (hb S hS) (hbψ S hS) (abs_nonneg _) ((abs_nonneg _).trans (hb S hS))

end BooleanCube
