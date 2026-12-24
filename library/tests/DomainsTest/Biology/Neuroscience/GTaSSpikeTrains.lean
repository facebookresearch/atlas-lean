/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.GTaSSpikeTrains

/-!
# Tests for generalized thinning-and-shift spike trains

On two neurons, the multiple interaction process with retention probability $1/2$ and rate $2$
copies each event to a given neuron with probability $1/2$, so the train of that neuron before
shifting is a Poisson process of rate $1$; the single interaction process with rates $1$, $2$ and
common rate $3$ gives neuron $0$ the rate $1 + 3 = 4$.
-/

namespace DomainsTest.Biology.Neuroscience.GTaSSpikeTrains

open Domains.Biology.Neuroscience.GTaS MeasureTheory ProbabilityTheory
open scoped NNReal

-- The multiple interaction process on two neurons with retention probability `1/2` and rate `2`.
noncomputable def mip2 : Params (Fin 2) := mipParams (1 / 2) (by norm_num) 2 (by norm_num)

-- Each neuron receives a copy with probability `1/2`.
theorem markedProb_mip2 (i : Fin 2) : markedProb mip2 {i} = 1 / 2 :=
  markedProb_mipParams _ _ i

-- Both neurons receive a copy of an event with probability `1/4`.
example : mip2.marking Finset.univ = 1 / 4 := by
  rw [mip2, mipParams_marking, mipMarking_apply]
  norm_num

-- Before shifting, the train of neuron `0` is a Poisson process of rate `1/2 · 2 = 1`.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℝ≥0 → Ω → ℕ}
    {D : ℕ → Ω → Finset (Fin 2)} (hM : IsPoissonProcess M 2 P) (hDm : ∀ j, Measurable (D j))
    (hD : ∀ j S, P.real {ω | D j ω = S} = mipMarking (1 / 2) S) (hDind : iIndepFun D P)
    (hMD : IndepFun (fun ω t ↦ M t ω) (fun ω j ↦ D j ω) P) :
    IsPoissonProcess (unshiftedTrain M D 0) 1 P := by
  have h := isPoissonProcess_unshiftedTrain mip2 (by rwa [mip2, mipParams_rate])
    hDm (by simpa [mip2, mipParams_marking] using hD) hDind hMD 0
  rwa [markedProb_mip2, mip2, mipParams_rate, show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num] at h

-- The single interaction process with rates `1, 2` and common rate `3`: neuron `0` has rate `4`.
example : markedProb (sipParams ![1, 2] 3 (by norm_num)) {0} *
    (sipParams ![1, 2] 3 (by norm_num)).rate = 4 := by
  norm_num [markedProb_sipParams_mul_rate]

-- The shift of an event copied to neuron `1` has the mixture law.
example (A : Set ℝ) (hA : MeasurableSet A) :
    markShiftLaw mip2 {q | 1 ∈ q.1 ∧ q.2 1 ∈ A} = (1 / 2 : ℝ≥0) * shiftMixture mip2 1 A := by
  rw [markShiftLaw_copied mip2 1 hA, markedProb_mip2]

end DomainsTest.Biology.Neuroscience.GTaSSpikeTrains
