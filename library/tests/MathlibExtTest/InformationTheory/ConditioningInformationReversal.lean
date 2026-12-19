/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ConditioningInformationReversal

open InformationTheory

-- The witnesses also refute comparability before taking any supremum over laws.
example : ∃ p : PMF (Bool × Bool × Bool), finiteMutualInformation (p.map fun t => (t.1,t.2.1)) <
    finiteConditionalMutualInformation p := by
  obtain ⟨p,_,_,_,h₁,h₂,_,_⟩ := conditioning_information_reversal
  exact ⟨p,by rw [h₁,h₂]; norm_num⟩
