/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SetupPricedPoissonBitExposure
import Mathlib.Tactic

open InformationTheory Real

-- Doubling setup time from one to two moves the optimal observation strictly later.
example : let J := fun c x : ℝ => x^2/((exp x-1)*(x+c))
    ∃ u v : ℝ,0<u ∧ u<v ∧ v<2 ∧ (∀ x>0,J 1 x≤J 1 u) ∧ ∀ x>0,J 2 x≤J 2 v := by
  intro J
  obtain ⟨u,hu,_,_,best,shift⟩ := (setup_priced_poisson_bit_exposure 1 (by norm_num)).2
  obtain ⟨v,hv,eq,_,best',_⟩ := (setup_priced_poisson_bit_exposure 2 (by norm_num)).2
  exact ⟨u,v,hu.1,shift 2 (by norm_num) v hv.1 eq,hv.2,
    fun x hx => (best x hx).1,fun x hx => (best' x hx).1⟩
