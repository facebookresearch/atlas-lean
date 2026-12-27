/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.UnionOfBallsShortCTwoAMR119Problem0013

/-!
# Finite subsets and global charts

There is a complex surface on which every finite subset lies in a ball chart,
yet none of the three model spaces parametrizes the whole surface biholomorphically.
-/

namespace MathlibExtTest.Analysis.UnionOfBallsShortCTwoAMR119Problem0013

open MathlibExt.Analysis.UnionOfBallsShortCTwoAMR119Problem0013Wanted
open scoped Manifold ContDiff

local notation "V" => EuclideanSpace ℂ (Fin 2)
local notation "J" => 𝓘(ℂ, V)

example : ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
    (_ : ChartedSpace V M) (_ : IsManifold J ∞ M),
    (∀ s : Set M, s.Finite → ∃ U : TopologicalSpace.Opens M, s ⊆ U ∧
      Nonempty (unitBall ≃ₘ⟮J, J⟯ U)) ∧
    IsEmpty (unitBall ≃ₘ⟮J, J⟯ M) ∧ IsEmpty (discTimesPlane ≃ₘ⟮J, J⟯ M) ∧
      IsEmpty (V ≃ₘ⟮J, J⟯ M) := by
  by_contra h
  apply unionOfBallsTrichotomy_refuted
  intro M t hT hC c hM hK
  by_contra hn
  refine h ⟨M, t, hT, hC, c, hM, ?_, ⟨fun e ↦ hn (.inl ⟨e.symm⟩)⟩,
    ⟨fun e ↦ hn (.inr (.inl ⟨e.symm⟩))⟩, ⟨fun e ↦ hn (.inr (.inr ⟨e.symm⟩))⟩⟩
  intro s hs
  obtain ⟨U, hU, ⟨e⟩⟩ := hK s hs.isCompact
  exact ⟨U, hU, ⟨e.symm⟩⟩

end MathlibExtTest.Analysis.UnionOfBallsShortCTwoAMR119Problem0013
