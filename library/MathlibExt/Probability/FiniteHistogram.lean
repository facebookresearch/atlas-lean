/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace CSLibExt.Privacy.DifferentialPrivacy

def histCount {n N : ℕ} (d : Fin n → Fin N) (c : Fin N) : ℕ := (Finset.univ.filter fun i => d i = c).card

noncomputable def histFreq {n N : ℕ} (d : Fin n → Fin N) (c : Fin N) : ℝ := (histCount d c : ℝ) / (n : ℝ)

end CSLibExt.Privacy.DifferentialPrivacy
