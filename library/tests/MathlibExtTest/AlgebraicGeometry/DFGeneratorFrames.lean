/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFGeneratorFrames

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open Opposite TestSection
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

example {X T Y : Scheme.{u}} {A : MonoidSheaf X} (D : Structure A)
    (f : T ⟶ X) [HasInverseImage f] (U : X.Etale) (a : Label A U)
    (p : Y ⟶ ((etaleBaseChange f).obj U).left) (y : Y) :
    ∃ (Z : Scheme.{u}) (k : Z ⟶ Y), Etale k ∧ y ∈ Set.range k ∧
      ∃ P, Nonempty (D.BasisAt f (generator f A U a) (k ≫ p) P) := by
  obtain ⟨Z, k, hk, hy, P, i, ⟨s, hs⟩, _⟩ := D.generator_cover f a a p y
  exact ⟨Z, k, hk, hy, P, ⟨generatorBasis (D := D) a i rfl hs⟩⟩
