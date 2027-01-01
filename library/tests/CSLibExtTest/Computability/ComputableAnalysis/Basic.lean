/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.ComputableAnalysis.Basic

/-!
# Tests for computable sequences of reals and computable continuous functions

These tests use the constant `1/2` for the real sequence, the function and the sequence of
functions.

* The constant sequence `1/2` of reals is computable.
* The constant function `1/2` on the unit interval is computable continuous.
* The constant sequence of constant functions `1/2` is a computable sequence of computable
  continuous functions.
-/

namespace CSLibExtTest.Computability.ComputableAnalysis

open Cslib.ComputableAnalysis

-- The constant sequence `1/2` is computable: return `1/2` at every index and precision.
example : IsComputableSeq fun _ => (1 / 2 : ℝ) :=
  ⟨fun _ _ => 1 / 2, (Computable.const _).to₂, fun _ _ _ => by norm_num⟩

-- The constant function `1/2` is computable continuous, with modulus `d k = 1`.
example : IsComputableContinuous fun _ => (1 / 2 : ℝ) :=
  ⟨fun _ _ => ⟨fun _ _ => 1 / 2, (Computable.const _).to₂, fun _ _ _ => by norm_num⟩,
    fun _ => 1, Computable.const _, fun _ _ => ⟨Nat.one_pos, fun _ _ _ => by simp⟩⟩

-- The constant sequence of constant functions `1/2` is a computable sequence of computable
-- continuous functions, with modulus `d N k = 1`.
example : IsComputableContinuousSeq fun _ _ => (1 / 2 : ℝ) :=
  ⟨fun _ _ => ⟨fun _ _ _ => 1 / 2, Computable.const _, fun _ _ _ _ _ => by norm_num⟩,
    fun _ _ => 1, (Computable.const _).to₂, fun _ _ _ _ => ⟨Nat.one_pos, fun _ _ _ => by simp⟩⟩

end CSLibExtTest.Computability.ComputableAnalysis
