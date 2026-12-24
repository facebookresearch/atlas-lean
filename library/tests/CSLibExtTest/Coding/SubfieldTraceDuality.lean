/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.SubfieldTraceDuality
import Mathlib.FieldTheory.Finite.GaloisField

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode

-- Recover the adjoint identity in the other direction by taking double duals. No separate
-- separability hypothesis is needed by a caller using finite fields.
example (K : Type*) {L ι : Type*} [Field K] [Field L] [Algebra K L] [Finite K] [Finite L]
    [Fintype ι] (C : LinearCode L ι) : dual (traceCode K C) = subfieldSubcode K (dual C) := by
  have h := congrArg dual (dual_subfieldSubcode K (dual C))
  simpa only [dual_dual] using h.symm

-- In the quadratic binary extension the generator of the repetition code traces to zero,
-- but another multiple of that generator traces to the nonzero all-ones word.
example : let K := ZMod 2
    let L := GaloisField 2 2
    let C : LinearCode L (Fin 2) := Submodule.span L {(1 : Fin 2 → L)}
    Algebra.trace K L 1 = 0 ∧ (1 : Fin 2 → K) ∈ traceCode K C := by
  change Algebra.trace (ZMod 2) (GaloisField 2 2) 1 = 0 ∧ _
  constructor
  · have h := Algebra.trace_algebraMap (S := GaloisField 2 2) (1 : ZMod 2)
    rw [map_one, GaloisField.finrank 2 (by decide : 2 ≠ 0)] at h
    exact h.trans (by decide)
  · obtain ⟨a, ha⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 2) 1
    refine ⟨a • (1 : Fin 2 → GaloisField 2 2),
      Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _), ?_⟩
    funext i
    change Algebra.trace (ZMod 2) (GaloisField 2 2) (a * 1) = 1
    simpa only [mul_one] using ha
