/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.ComplexUltrafilterValuation

open Filter MathlibExt.AlgebraicGeometry.ComplexUltrafilter
open scoped Topology

variable {ι : Type} (u : Ultrafilter ι)

example : IsFractionRing (convergentGerms u) (Germ (u : Filter ι) ℂ) := inferInstance

-- At a principal ultrafilter the residue map is ordinary evaluation.
example (i : ι) (f : ι → ℂ) :
    ∃ x : convergentGerms (pure i), x.val = ↑f ∧ standardPart (pure i) x = f i := by
  have h : Tendsto f (↑(pure i : Ultrafilter ι) : Filter ι) (𝓝 (f i)) :=
    tendsto_pure_nhds f i
  exact ⟨⟨↑f, ⟨f i, h.germ_tendsto⟩⟩, rfl, standardPart_eq _ h.germ_tendsto⟩
