/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OneRelatorPowerResiduallyFiniteKourovka8Problem68

open MathlibExt.GroupTheory.OneRelatorPowerResiduallyFiniteKourovka8Problem68Wanted
open FiniteCovers

-- An inverse traversal is recorded at the origin of its positive edge.
example (x : F) (i : Fin 2) :
    traceEdges (MonoidHom.id F) [(i, true), (i, false)] x =
      [((i, x), true), ((i, x), false)] := by
  simp [traceEdges]

-- A repeated pivot in cancelling orientations cannot prescribe an arbitrary product.
example {A : Type} [Group A] (a : Fin 2 → A) :
    pathProd a [(0, true), (0, false)] = 1 := by
  simp [pathProd]

-- The one-letter relator satisfies both word hypotheses.
example (i : Fin 2) : Nonempty (Basis (FreeGroup.of i)) := by
  apply cohenLyndon
  · simp [FreeGroup.IsCyclicallyReduced]
  · rintro ⟨s, k, hk, h⟩
    let φ := FreeGroup.lift fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ)
    have he := congrArg (fun w ↦ (φ w).toAdd) h
    have hd : (k : ℤ) ∣ 1 := by
      refine ⟨(φ s).toAdd, ?_⟩
      simpa [φ] using he
    have := Int.natAbs_le_of_dvd_ne_zero hd (by decide)
    simp at this
    omega

example : oneRelatorPowerResiduallyFinite := oneRelatorPowerResiduallyFinite_holds
