/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SymmetricGaussianSeparationFit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example {I : Type*} [Fintype I] (w x : I → ℝ) (pos : ∀ i,0<w i) (one : ∑ i,w i=1)
    (moment : 1<∑ i,w i*(x i)^2) :
    ∃ m : ℝ,0<m ∧ (∑ i,w i*log (cosh (0*x i)))-(0:ℝ)^2/2 <
      (∑ i,w i*log (cosh (m*x i)))-m^2/2 := by
  obtain ⟨m,pm,_,_,all⟩ := (symmetric_gaussian_separation_fit w x pos one).2.2 moment
  have top := (all m).mpr (abs_of_pos pm)
  have bad := (all 0).not.mpr (by simpa only [abs_zero] using pm.ne)
  refine ⟨m,pm,(top 0).lt_of_ne ?_⟩; intro eq; apply bad; intro a; exact (top a).trans_eq eq.symm
