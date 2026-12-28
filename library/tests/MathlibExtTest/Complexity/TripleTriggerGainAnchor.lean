/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TripleTriggerGainAnchor
import Mathlib.Tactic

-- Extend an actual no-hit/hit distribution by each sensor's independent coins.
-- These rates have reciprocal roots 4 ± 1/5 and 4 ± 7/5 (squared offsets sum to 2).
private def report (p : List ℚ) (x : ℚ) := (p.foldl (fun s r =>
  (s.1*(1-x*r),s.2+s.1*x*r)) ((1:ℚ),(0:ℚ))).2
private def base := [(1/3:ℚ),1/3,1/5,1/5]
private def alt := [(5/13:ℚ),5/19,5/21,5/27]
private def gain : ℚ := (1-(24/25:ℚ)^2/225)/2

example : gain<1/2 ∧ (1/2)*report base (1/3)=gain*report alt (1/3) ∧
    (1/2)*report base (3/4)=gain*report alt (3/4) := by norm_num [report,base,alt,gain,List.foldl]

-- Tie the test directly to `triple_trigger_gain_anchor` at `e = 24 / 25`.
example := (MathlibExt.Probability.triple_trigger_gain_anchor).2 (24 / 25)
  ⟨by norm_num, by norm_num⟩
