/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.FibreDimension
import Mathlib.RingTheory.KrullDimension.Field

/-! # Tests for the dimension of fibres -/

open AlgebraicGeometry CategoryTheory WantedExt.AlgebraicGeometry.FibreDimension

universe u

variable (k : Type u) [Field k] [IsAlgClosed k]

-- On a zero-dimensional base, the nonempty open from the theorem is the entire
-- base. In particular the unique fibre of affine space has the source dimension.
example (ι : Type u) [Finite ι] (p : 𝔸(PEmpty.{u + 1}; Spec (CommRingCat.of k))) :
    let S := Spec (CommRingCat.of k)
    let X := 𝔸(ι; S)
    let Y := 𝔸(PEmpty.{u + 1}; S)
    let f := (X ↘ S) ≫ inv (Y ↘ S)
    Nonempty (f.fiber p) ∧ topologicalKrullDim (f.fiber p) = topologicalKrullDim X := by
  intro S X Y f
  have : IsVariety k X := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : IsVariety k Y := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : Subsingleton S := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Subsingleton Y := (Y ↘ S).homeomorph.injective.subsingleton
  have : f.IsOver S := ⟨by simp [f]⟩
  obtain ⟨U, -, ⟨q, hq⟩, h⟩ := (dimension_of_fibres k X Y f).2
  obtain ⟨hn, he⟩ := h p (Subsingleton.elim q p ▸ hq) isClosed_singleton
  have hzero : topologicalKrullDim Y = 0 := by
    rw [(Y ↘ S).homeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k).trans
      (ringKrullDim_eq_zero_of_field k)
  rw [hzero, zero_add] at he
  exact ⟨hn, he.symm⟩

-- A fibre of dimension zero at even one closed image point bounds the source
-- dimension, with no flatness assumption at the chosen point.
example (X Y : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    [IsVariety k X] [IsVariety k Y] [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) [f.IsOver (Spec (CommRingCat.of k))] [IsDominant f]
    (x : X) (hx : IsClosed {f x}) (h : topologicalKrullDim (f.fiber (f x)) = 0) :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  simpa only [h, add_zero] using (dimension_of_fibres k X Y f).1 (f x) hx ⟨x, rfl⟩
