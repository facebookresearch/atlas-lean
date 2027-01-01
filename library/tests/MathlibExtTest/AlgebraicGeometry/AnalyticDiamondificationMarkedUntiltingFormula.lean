/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AffineUntiltingFibration
import MathlibExt.AlgebraicGeometry.AffineUntiltingLifts
import MathlibExt.AlgebraicGeometry.AnalyticDiamondificationMarkedUntiltingFormula

/-! Sections of the raw diamond as marked untilts, and lifts of morphisms to the tilt. -/

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.AlgebraicGeometry.AnalyticAdicDiamondification
open MathlibExt.AlgebraicGeometry.AnalyticTateAdicModels
open WantedExt.AlgebraicGeometry.AnalyticDiamondification

variable (p : ℕ) [Fact p.Prime] (R : AffineRealization p) (Y : AnalyticAdicSpace p) (P : Affine p)

-- Every section of the raw diamond comes from an untilt with a map to `Y`.
example (z : ((rawDiamondFunctor p R).obj Y).obj (op P)) :
    ∃ a : UntiltingWitness p R Y P, witnessMap a = z := by
  obtain ⟨a, rfl⟩ := (markedUntiltingFormula p R Y P).2 z
  exact Quotient.inductionOn a fun a => ⟨a, rfl⟩

-- Two untilts with maps to `Y` that give the same section are isomorphic.
example (a b : UntiltingWitness p R Y P) (h : witnessMap a = witnessMap b) :
    IsomorphicWitness a b :=
  Quotient.exact (s := witnessSetoid P) ((markedUntiltingFormula p R Y P).1 h)

-- A morphism from an affine pair to the tilt of an untilt `U` gives an untilt of the pair over `U`.
example (U : AffineUntilting p) (g : P ⟶ U.tilt.pair) :
    ∃ V : AffineUntilting p, Nonempty (V.tilt.pair ≅ P) ∧ Nonempty (V ⟶ U) := by
  obtain ⟨V, e, f, -⟩ := U.exists_untilt g
  exact ⟨V, ⟨e⟩, ⟨f⟩⟩

-- The identity of the tilt induces the identity of the integral tilt.
example (V : AffineUntilting p) : integralOfTilted (𝟙 V.tilt.pair) = RingHom.id _ :=
  RingHom.ext fun a => V.tilt.integralMap_injective (integralMap_integralOfTilted _ a)

-- Endomorphisms of an untilt over `U` are determined by their tilts.
example {U V : AffineUntilting p} (f : V ⟶ U) (h : V.tilt.pair ⟶ V.tilt.pair)
    (w : h ≫ f.tilted = f.tilted) : ∃! k : V ⟶ V, k.tilted = h ∧ k ≫ f = f :=
  (tiltFunctor_isGroupoidFibration p).existsUnique_hom f f h w
