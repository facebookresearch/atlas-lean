/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.MMcProcess

namespace MathlibExtTest.Probability.Queueing.MMcProcess

open ProbabilityTheory MMcQueue PoissonProcess
open scoped NNReal

noncomputable section

-- The rate of arrivals exceeds total service capacity.
private def queue : MMcQueue := ⟨2, 3, 1, by norm_num, by norm_num⟩

example : queue.step 0 (3 / 5) = 0 := by
  norm_num [step, queue, clockRate, mmsDeathRate]

example : queue.step 1 (3 / 5) = 0 := by
  norm_num [step, queue, clockRate, mmsDeathRate]

example : queue.step 1 (4 / 5) = 1 := by
  norm_num [step, queue, clockRate, mmsDeathRate]

example : queue.step 100 (4 / 5) = 99 := by
  norm_num [step, queue, clockRate, mmsDeathRate]

example : queue.step 100 (1 / 2) = 101 := by
  norm_num [step, queue, clockRate, mmsDeathRate]

-- Unit gaps. The first mark gives a null move, then the next gives an arrival.
private def sample : Sample := ((1, fun _ => 1), fun i => if i = 0 then 4 / 5 else 0)

example : queue.length 1 sample = 1 := by
  rw [queue.length_of_gap (ω := sample) (by intro i; exact zero_lt_one) 1 1
    (by norm_num [arrivalTime, Finset.sum_range_succ, gap, sample])]
  norm_num [after, step, mark, sample, queue, clockRate, mmsDeathRate]

example : queue.length 2 sample = 2 := by
  rw [queue.length_of_gap (ω := sample) (by intro i; exact zero_lt_one) 2 2
    (by norm_num [arrivalTime, Finset.sum_range_succ, gap, sample])]
  norm_num [after, step, mark, sample, queue, clockRate, mmsDeathRate]

end

end MathlibExtTest.Probability.Queueing.MMcProcess
