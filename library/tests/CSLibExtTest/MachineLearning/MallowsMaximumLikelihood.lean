/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MallowsMaximumLikelihood
import Mathlib.Tactic

/-! # Tests for the most likely centre of the Mallows model

* For the three rankings of three items given by the identity twice and by the exchange of items $0$
  and $1$ once: at $\varphi = 1/2$ the identity maximizes the likelihood and the exchange does not;
  at $\varphi = 2$ the exchange of items $0$ and $2$ maximizes it.
* At $\varphi = 1/2$ and centre the identity, the identity is more likely than the exchange of items
  $0$ and $1$.

The examples assume no hypothesis: every hypothesis of the theorems is proved. -/

namespace CSLibExtTest.MachineLearning.MallowsMaximumLikelihood

open _root_.Cslib.MachineLearning.MallowsMaximumLikelihood
open Finset MetaMathlibExt

-- The three votes: twice the identity, once the ranking that exchanges items `0` and `1`.
private abbrev votes : Fin 3 → Equiv.Perm (Fin 3) := ![1, 1, Equiv.swap 0 1]

-- The likelihood of the three votes for the centre `τ` and the parameter `φ`.
private noncomputable abbrev lik (φ : ℝ) (τ : Equiv.Perm (Fin 3)) : ℝ :=
  ∏ k, φ ^ kendallTau (votes k) τ / ∑ σ : Equiv.Perm (Fin 3), φ ^ kendallTau σ τ

-- With `φ = 1/2`, the identity maximizes the likelihood of the three votes.
example : ∀ τ', lik (1 / 2) τ' ≤ lik (1 / 2) 1 :=
  (isMaxLikelihood_iff (by norm_num) (by norm_num) votes 1).2 (by decide)

-- With `φ = 1/2`, the ranking that exchanges items `0` and `1` does not maximize it.
example : ¬ ∀ τ', lik (1 / 2) τ' ≤ lik (1 / 2) (Equiv.swap 0 1) := by
  rw [isMaxLikelihood_iff (by norm_num) (by norm_num) votes]
  decide

-- With `φ = 2`, the ranking that exchanges items `0` and `2` maximizes the likelihood of the votes.
example : ∀ τ', lik 2 τ' ≤ lik 2 (Equiv.swap 0 2) :=
  (isMaxLikelihood_iff_of_one_lt (by norm_num) votes _).2 (by decide)

-- With `φ = 1/2`, the identity is more likely than the ranking that exchanges items `0` and `1`.
example : (1 / 2 : ℝ) ^ kendallTau (Equiv.swap (0 : Fin 3) 1) 1 /
      ∑ ρ : Equiv.Perm (Fin 3), (1 / 2 : ℝ) ^ kendallTau ρ 1 <
    (1 / 2 : ℝ) ^ kendallTau (1 : Equiv.Perm (Fin 3)) 1 /
      ∑ ρ : Equiv.Perm (Fin 3), (1 / 2 : ℝ) ^ kendallTau ρ 1 :=
  lt_weight_centre (by norm_num) (by norm_num) (by decide)

end CSLibExtTest.MachineLearning.MallowsMaximumLikelihood
