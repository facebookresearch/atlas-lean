/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.WeakMorseInequality

open MathlibExt.Geometry.MorseTheoryShared
open MathlibExt.Geometry.WeakMorseInequalityWanted.Geometry.WeakMorseInequality
open scoped Manifold ContDiff

-- On the one-point manifold the zero function bounds the zeroth Betti number by one.
example : bettiNumber (EuclideanSpace ℝ (Fin 0)) 0 ≤ 1 := by
  let E := EuclideanSpace ℝ (Fin 0)
  let f : E → ℝ := fun _ => 0
  have hf : IsMorseFunction 𝓘(ℝ, E) f :=
    ⟨contMDiff_const, Set.toFinite _, fun _ hx => ⟨hx, fun v _ => Subsingleton.elim v 0⟩⟩
  exact (weak_morse_inequality f hf 0).trans (Set.ncard_le_one_of_subsingleton _)

-- Positive homology in a given degree forces an actual critical point of that index.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (f : M → ℝ) (hf : IsMorseFunction I f) (k : ℕ)
    (hk : 0 < bettiNumber M (k + 1)) :
    ∃ x, IsCriticalPoint I f x ∧ morseIndex I f x = k + 1 :=
  Set.nonempty_of_ncard_ne_zero (hk.trans_le (weak_morse_inequality f hf (k + 1))).ne'
