/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PSL2ComplexWordMapsSurjective
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.NormNum

/-! # A commutator preimage of a nonidentity parabolic class -/

open Matrix
open scoped MatrixGroups commutatorElement
open MathlibExt.GroupTheory.WordMapsSurjectivityKourovka16Problem68Wanted

private noncomputable def parabolic : SL(2, ℂ) :=
  .mk !![1, 1; 0, 1] (by norm_num [det_fin_two])

example : (parabolic : PSL(2, ℂ)) ≠ 1 := by
  intro h
  obtain ⟨c, _, hc⟩ := SpecialLinearGroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp h)
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hc
  norm_num [parabolic, Matrix.scalar_apply] at he

example : ∃ xy : PSL(2, ℂ) × PSL(2, ℂ), ⁅xy.1, xy.2⁆ = (parabolic : PSL(2, ℂ)) := by
  let w := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆
  have hw : w ≠ 1 := by decide
  obtain ⟨xy, hxy⟩ := psl2ComplexWordMapsSurjective_holds w hw (parabolic : PSL(2, ℂ))
  exact ⟨xy, by simpa [wordMap, w] using hxy⟩
