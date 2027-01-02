/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AMRMutationTransfer
import Mathlib.Tactic.NormNum

/-!
# Tests for the AMR mutation–transfer model
-/

namespace DomainsTest.Biology.Epidemiology.AMRMutationTransfer

open Domains.Biology.Epidemiology.AMRMutationTransfer

-- `β_s = 3`, `β_r = 2`, `α = 1`, `γ = 1`, `q = 1`, `h₁ = h₂ = 1 / 2`.
noncomputable def ex : Params where
  βs := 3
  βr := 2
  α := 1
  γ := 1
  q := 1
  h₁ := 1 / 2
  h₂ := 1 / 2

-- The loss rate is `α + γ + q (1 - h₁) = 5 / 2`, so `R_s = 6 / 5` and `h_s = 1 / 5`.
example : ex.lossRate = 5 / 2 := by norm_num [Params.lossRate, ex]

example : ex.Rs = 6 / 5 := by norm_num [Params.Rs, Params.lossRate, ex]

example : ex.hs = 1 / 5 := by norm_num [Params.hs, Params.lossRate, ex]

-- `R_r = β_r / γ = 2`, and `P₁ = (0, 1 / 2)`.
example : ex.Rr = 2 := by norm_num [Params.Rr, ex]

example : ex.resistantOnly = ![0, 1 / 2] := by
  norm_num [Params.resistantOnly, Params.Rr, ex]

-- `P₀` and `P₁` are equilibria.
example : vectorField ex bacteriaFree = 0 := vectorField_bacteriaFree ex

example : vectorField ex ex.resistantOnly = 0 := vectorField_resistantOnly ex

-- With `γ = 0`, `R_r = 0` and `P₁` is the origin.
example : ({ ex with γ := 0 } : Params).resistantOnly = ![0, 0] := by
  norm_num [Params.resistantOnly, Params.Rr]

end DomainsTest.Biology.Epidemiology.AMRMutationTransfer
