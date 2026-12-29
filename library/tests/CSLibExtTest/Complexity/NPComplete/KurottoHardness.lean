/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KurottoHardness

/-! # Tests of the reduction to KUROTTO -/

namespace CSLibExtTest.Complexity.NPComplete.KurottoHardness

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.Kurotto

-- The single unnumbered border cell can be left white.
example : kurottoDec (bitEncode ([[(true, false, 0)]] : KurottoInstance)) = true := by
  simp only [kurottoDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, ∅, by simp, ?_⟩
  intro p _ hn
  change Fin 1 × Fin 1 at p
  have hp : p = (0, 0) := Subsingleton.elim _ _
  subst p
  cases hn

-- An empty board is not a well-formed instance.
example : kurottoDec (bitEncode ([] : KurottoInstance)) = false := by
  simp [kurottoDec, bitDecode_bitEncode, WellFormed, rows]

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec kurottoDec :=
  satDec_polyManyOneRed_kurotto

end CSLibExtTest.Complexity.NPComplete.KurottoHardness
