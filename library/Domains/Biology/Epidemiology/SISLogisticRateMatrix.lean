/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-! # Rate matrix of the finite logistic SIS chain

For `λ, μ ≥ 0`, this is the rate matrix of a fixed population in which each jump is one infection
or one recovery and zero is absorbing. -/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SISLogisticExtinctionTimeWanted

/-- The rate matrix of the SIS logistic chain on the states `0, …, N`: from `x` the chain jumps
to `x + 1` at rate `λ x (1 - x / N)` and to `x - 1` at rate `μ x`; the diagonal entry is minus
the total rate. It is a rate matrix (`IsRateMatrix`) whenever `λ, μ ≥ 0`. -/
noncomputable def sisRateMatrix (N : ℕ) (lam mu : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j =>
    if (j : ℕ) = (i : ℕ) + 1 then lam * (i : ℝ) * (1 - (i : ℝ) / N)
    else if (j : ℕ) + 1 = (i : ℕ) then mu * (i : ℝ)
    else if j = i then -(lam * (i : ℝ) * (1 - (i : ℝ) / N) + mu * (i : ℝ))
    else 0

end WantedExt.Biology.Epidemiology.SISLogisticExtinctionTimeWanted
