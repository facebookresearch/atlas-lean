/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnlabeledNoiseRateSpectrum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Multiset

example (r s : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ({r,r} : Multiset ℝ).powerset.map Multiset.prod =
      ({s,s} : Multiset ℝ).powerset.map Multiset.prod →
      r = s := by
  intro eq
  have e := (unlabeled_noise_rate_spectrum {r,r} {s,s} (by simpa using hr)
    (by simpa using hs)).mp eq
  have mem : r ∈ ({s,s} : Multiset ℝ) := e ▸ (show r ∈ ({r,r} : Multiset ℝ) by simp)
  simpa using mem
