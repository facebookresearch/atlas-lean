/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Sequence.BinaryPrefix

open Cslib.MachineLearning.Sequence.HiddenMarkov

private noncomputable def ones : HMM Unit Bool ℝ where
  init _ := 1
  trans _ _ := 1
  emit _ b := if b then 1 else 0

example : likelihood (fairPrefix ones) (Stream'.cons false (fun _ => true)).get 1 = 0 := by
  simpa [Stream'.get] using likelihood_fairPrefix ones false (fun _ => true) 0

example : likelihood (fairPrefix ones) (Stream'.cons true (fun _ => true)).get 1 = 1 / 2 := by
  simpa [likelihood_eq_sum_forward, forward, ones, Stream'.get] using
    likelihood_fairPrefix ones true (fun _ => true) 0
