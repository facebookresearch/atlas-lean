/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.Combinatorics.Graph.CubicGenerator

/-! # Parallel edges in the theta graph and the L expansion -/

@[expose] public section

namespace EndpointMapMultigraph.FiniteMultigraphTest

open FiniteMultigraph

private abbrev theta : FiniteMultigraph :=
  ⟨Bool, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ => false, fun _ => true⟩

example : IsTheta theta := ⟨rfl, by decide, fun _ => Bool.false_ne_true⟩

-- Subdividing one of the three parallel edges and doubling the middle edge leaves the other
-- two parallel edges intact. The result has four vertices and six distinct edge identities.
private abbrev expanded : FiniteMultigraph :=
  ⟨Bool ⊕ Fin 2, Fin 6, inferInstance, inferInstance, inferInstance, inferInstance,
    ![.inl false, .inl false, .inl false, .inr 0, .inr 0, .inr 1],
    ![.inl true, .inl true, .inr 0, .inr 1, .inr 1, .inl true]⟩

example : IsHLExpansion theta expanded := by
  refine ⟨Equiv.refl _, Or.inr ⟨2, ?_⟩⟩
  decide

-- In H the two distinct chosen edges can have both endpoints in common. Subdividing two
-- parallel edges of theta and joining their subdivision vertices gives the six different
-- pairs on four vertices.
private abbrev crossed : FiniteMultigraph :=
  ⟨Bool ⊕ Fin 2, Fin 6, inferInstance, inferInstance, inferInstance, inferInstance,
    ![.inl false, .inl false, .inr 0, .inl false, .inr 1, .inr 0],
    ![.inl true, .inr 0, .inl true, .inr 1, .inl true, .inr 1]⟩

example : IsHLExpansion theta crossed := by
  refine ⟨Equiv.refl _, Or.inl ⟨0, 1, by decide, ?_⟩⟩
  decide

end EndpointMapMultigraph.FiniteMultigraphTest
