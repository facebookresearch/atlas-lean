/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OddIndependentProbeCoverage
import Mathlib.Tactic

/-! # Single shared slot in two independent coverage probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan defines samplers through their address outputs. The two independent designs and their worst named-target criterion are separate here. -/

namespace OddIndependentProbeCoverageTest
open MathlibExt.Probability.OddIndependentProbeCoverage

example (t : ℝ) (pos : 0 < t) (root : t+t^2=1) :
    ∃ p q : Fin 3 → ℝ,(∀ i,0≤p i ∧ 0≤q i) ∧ (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧
      ∀ i,cover (p i) (q i)=t := by
  obtain ⟨p,q,⟨nn,a,b⟩,hit⟩ := (optimum (I:=Fin 3) 1 (by decide) (by decide) t pos
    (by simpa using root)).1
  exact ⟨p,q,nn,a,b,hit⟩

end OddIndependentProbeCoverageTest
