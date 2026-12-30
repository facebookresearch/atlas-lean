/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.SameSignSelfRegulation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for same-sign self-regulation

The theorem excludes limit cycles for two coupled systems with an equilibrium at `(1, 1)`.
The tests use strictly negative and strictly positive diagonal per-capita derivatives.
-/

namespace DomainsTest.Biology.Ecology.SameSignSelfRegulation

open WantedExt.Biology.SameSignSelfRegulationWanted

private def f (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  a * (p.1 - 1) - (p.2 - 1)

private def g (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 - 1) + a * (p.2 - 1)

private theorem deriv_f (a : ℝ) (p : ℝ × ℝ) :
    deriv (fun u : ℝ => f a (u, p.2)) p.1 = a := by
  have hx : HasDerivAt (fun x : ℝ => x - 1) 1 p.1 := (hasDerivAt_id' p.1).sub_const 1
  simpa only [f, mul_one] using ((hx.const_mul a).sub_const (p.2 - 1)).deriv

private theorem deriv_g (a : ℝ) (p : ℝ × ℝ) :
    deriv (fun v : ℝ => g a (p.1, v)) p.2 = a := by
  have hy : HasDerivAt (fun y : ℝ => y - 1) 1 p.2 := (hasDerivAt_id' p.2).sub_const 1
  simpa only [g, mul_one] using ((hy.const_mul a).const_add (p.1 - 1)).deriv

private theorem no_cycles (a : ℝ) (ha : a ≠ 0) :
    ¬ ∃ c : ℝ → ℝ × ℝ, IsLimitCycleIn (f a) (g a) c := by
  have hf : ContDiff ℝ 1 (f a) := by unfold f; fun_prop
  have hg : ContDiff ℝ 1 (g a) := by unfold g; fun_prop
  apply no_limit_cycle_of_same_sign_self_regulation _ _ hf.contDiffOn hg.contDiffOn
  · simp only [deriv_f, deriv_g]
    rcases le_total a 0 with h | h
    · exact Or.inl fun _ _ => ⟨h, fun _ _ => h⟩
    · exact Or.inr fun _ _ => ⟨h, fun _ _ => h⟩
  · intro h
    have hmem : ((1, 1) : ℝ × ℝ) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 := ⟨zero_lt_one, zero_lt_one⟩
    exact ha ((deriv_f a (1, 1)).symm.trans (h.1 _ hmem))

example : ¬ ∃ c : ℝ → ℝ × ℝ, IsLimitCycleIn (f (-1)) (g (-1)) c :=
  no_cycles (-1) (by norm_num)

example : ¬ ∃ c : ℝ → ℝ × ℝ, IsLimitCycleIn (f 1) (g 1) c :=
  no_cycles 1 one_ne_zero

end DomainsTest.Biology.Ecology.SameSignSelfRegulation
