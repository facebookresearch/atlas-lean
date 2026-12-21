/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReversibleTraceMirrorBit
import Mathlib.Tactic

/-! # Fair bits from mirrored walk arms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–36; §6.1.1, biased-source extraction, pp. 167–168. Vadhan motivates deterministic extraction from imperfect inputs. This finite trace calculation assumes detailed balance and uses neither independence of successive states nor a universal extractor for arbitrary Markov chains. -/

open MathlibExt.Probability.ReversibleTraceMirrorBit
namespace ReversibleTraceMirrorBitTest
-- Starting from a midpoint, two fair independent two-step arms coincide with
-- probability one quarter. In contrast, deterministic arms always coincide.
example (b : Bool) : ties (fun _ _ : Bool ↦ 1/2) 2 b=1/4 ∧
    ties (fun i j : Bool ↦ if i=j then 1 else 0) 2 b=1 := by
  cases b <;> norm_num [ties,Fintype.sum_bool]
-- An asymmetric chain with rows (1/2, 1/2) and (1/4, 3/4) and π = (1/3, 2/3), states
-- `false` and `true`. At midpoint `false`, the outward list [false, true] has forward weight
-- 1/4 and incoming weight 1/12; the reversed list [true, false] has incoming weight 1/24.
private noncomputable def P2 (i j : Bool) : ℝ := if i then (if j then 3/4 else 1/4) else 1/2
private noncomputable def π2 (i : Bool) : ℝ := if i then 2/3 else 1/3
example : arm P2 false [false, true] = 1/4 ∧ incoming π2 P2 false [false, true] = 1/12 ∧
    incoming π2 P2 false [true, false] = 1/24 := by
  norm_num [arm, incoming, P2, π2]
end ReversibleTraceMirrorBitTest
