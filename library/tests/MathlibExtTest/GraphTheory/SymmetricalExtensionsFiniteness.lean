/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.SymmetricalExtensionsFiniteness

/-!
# A two-entry catalog misses a symmetrical extension

Even the catalog consisting of the base Cayley graph itself and the complete graph on the same
vertex set fails for some finitely presented base and finite fiber.
-/

open MathlibExt.GraphTheory.SymmetricalExtensionsFinitenessKourovka19Problem98Wanted

example : ∃ (H : Type) (_ : Group H), Group.IsFinitelyPresented H ∧
    ∃ S : Finset H, Subgroup.closure (S : Set H) = ⊤ ∧
      ∃ (U : Type) (_ : Finite U) (Δ : SimpleGraph U) (W : Type) (G : SimpleGraph W),
        IsSymmetricalExtension G (SimpleGraph.mulCayley (S : Set H)) Δ ∧
        ¬ Nonempty (G ≃g SimpleGraph.mulCayley (S : Set H)) ∧
        ¬ Nonempty (G ≃g (⊤ : SimpleGraph H)) := by
  classical
  by_contra bad
  apply finitelyManySymmetricalExtensions_refuted
  intro H inst fp S hs U fin Δ
  let pair (i : Fin 2) : SimpleGraph H := if i = 0 then SimpleGraph.mulCayley (S : Set H) else ⊤
  refine ⟨2, fun _ => H, pair, ?_⟩
  intro W G he
  by_contra none
  apply bad
  exact ⟨H, inst, fp, S, hs, U, fin, Δ, W, G, he,
    fun e => none ⟨0, by simpa [pair] using e⟩, fun e => none ⟨1, by simpa [pair] using e⟩⟩
