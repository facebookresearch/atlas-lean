/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SharedChannelSelectorMemory
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped BigOperators ENNReal

namespace SharedChannelSelectorTest

private noncomputable def W (s x : Bool) : PMF Bool :=
  if s then PMF.uniformFintype Bool else PMF.pure x

example :
    ∃ a : Bool, ¬ ∃ u v : PMF Bool, ∀ b c : Bool,
      (∑ s : Bool, (PMF.uniformFintype Bool s).toReal *
        (((W s a) b).toReal * ((W s a) c).toReal)) =
          (u b).toReal * (v c).toReal := by
  classical
  let π := PMF.uniformFintype Bool
  have h := InformationTheory.shared_channel_selector_memory π W
  by_contra! hall
  have hactive := h.2.2.2.2.mp (by
    intro a
    obtain ⟨u, v, huv⟩ := hall a
    refine ⟨u, v, fun b c => ?_⟩
    simpa [π, Fin.prod_univ_two] using huv b c)
  have hp (s : Bool) : π s ≠ 0 := by
    simp [π, PMF.uniformFintype_apply]
  have heq : W false = W true := (hactive false (hp false)).trans (hactive true (hp true)).symm
  have hmass := congrArg (fun f : Bool → PMF Bool => ((f true) false).toReal) heq
  norm_num [W, PMF.pure_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv] at hmass

-- With the fair selector, the repeated input `true` and output `false` give marginal `1/4`, joint
-- diagonal mass `1/8`, and selector variance `1/16`, equal to the diagonal gap `1/8 - (1/4)^2`.
example :
    ((PMF.uniformFintype Bool).bind (fun s => W s true) false).toReal = 1 / 4 ∧
      (∑ s : Bool, (PMF.uniformFintype Bool s).toReal *
        ((W s true false).toReal * (W s true false).toReal)) = 1 / 8 ∧
      (∑ s : Bool, (PMF.uniformFintype Bool s).toReal * ((W s true false).toReal - 1 / 4) ^ 2) =
        1 / 16 := by
  rw [PMF.toReal_bind_apply_of_fintype]
  norm_num [W, PMF.pure_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv]

-- The same two different channels with a point-mass selector on `false`: the unused uniform
-- channel differs from the active one, yet every block law factors into its one-use marginals.
example (n : ℕ) (x : Fin n → Bool) (y : Fin n → Bool) :
    (∑ s : Bool, (PMF.pure false s).toReal * ∏ i, ((W s (x i)) (y i)).toReal) =
      ∏ i, (((PMF.pure false).bind (fun s => W s (x i))) (y i)).toReal := by
  classical
  have h := InformationTheory.shared_channel_selector_memory (PMF.pure false) W
  refine h.2.2.2.1.mpr (h.2.2.2.2.mpr fun s hs => ?_) n x y
  have hs' : s = false := by simpa [PMF.pure_apply] using hs
  subst hs'
  funext a
  simp [PMF.pure_bind]

-- The unused channel is indeed different from the active one.
example : W true ≠ W false := by
  intro heq
  have hmass := congrArg (fun f : Bool → PMF Bool => ((f true) false).toReal) heq
  norm_num [W, PMF.pure_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv] at hmass

end SharedChannelSelectorTest
