/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidFiniteEtaleTilting
public import MathlibExt.AlgebraicGeometry.PerfectoidProEtalePresentationTilting

/-!
# Tilting preserves pro-étale maps

For a prime `p`, the tilt of an étale map of affine untilts is étale and the tilt of a pro-étale
map of affine untilts is pro-étale.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidProEtaleTilting

open CategoryTheory
open AffineUntiltingGeometry PerfectoidRationalModelTilting.Internal PerfectoidFiniteEtaleTilting
open PerfectoidProEtalePresentationTilting.Internal

variable {p : ℕ} [Fact p.Prime]

/-- The tilt of an étale chart. -/
private def tiltEtaleChart {P Q : AffineUntilting p} {f : P ⟶ Q} {x : P.pair.toHuberPair.Space}
    (c : PerfectoidUntiltingSites.EtaleChart p f x) :
    PerfectoidLocalModels.EtaleChart p f.tilted (P.points.homeomorph x) where
  source := tiltRationalModel c.source
  point := mem_range_tiltRationalModel c.source c.point
  target := tiltRationalModel c.target
  cover := c.cover.tilt.pair
  coverMap := c.coverMap.tilted
  finite_etale := isFiniteEtale_tilted c.coverMap c.finite_etale
  opening := tiltRationalModel c.opening
  identification := (tiltFunctor p).mapIso c.identification
  square := congrArg (fun g ↦ g.tilted.hom) c.square

/-- The tilt of an étale map of affine untilts is étale. -/
private theorem isEtale_tilted {P Q : AffineUntilting p} (f : P ⟶ Q)
    (hf : PerfectoidUntiltingSites.IsEtale p f) : PerfectoidLocalModels.IsEtale p f.tilted := by
  intro x
  obtain ⟨v, rfl⟩ := P.points.homeomorph.surjective x
  obtain ⟨c⟩ := hf v
  exact ⟨tiltEtaleChart c⟩

/-- The tilt of a pro-étale chart. -/
private def tiltProEtaleChart {P Q : AffineUntilting p} {f : P ⟶ Q} {x : P.pair.toHuberPair.Space}
    (c : PerfectoidUntiltingSites.ProEtaleChart p f x) :
    PerfectoidLocalModels.ProEtaleChart p f.tilted (P.points.homeomorph x) where
  source := tiltRationalModel c.source
  point := mem_range_tiltRationalModel c.source c.point
  target := tiltRationalModel c.target
  map := c.map.tilted
  square := congrArg (fun g ↦ g.tilted.hom) c.square
  presentation := tiltPresentation c.presentation fun i ↦
    isEtale_tilted _ (c.presentation.etale i)

/-- The tilt of a pro-étale map of affine untilts is pro-étale. -/
private theorem isProEtale_tilted {P Q : AffineUntilting p} (f : P ⟶ Q)
    (hf : PerfectoidUntiltingSites.IsProEtale p f) :
    PerfectoidLocalModels.IsProEtale p f.tilted := by
  intro x
  obtain ⟨v, rfl⟩ := P.points.homeomorph.surjective x
  obtain ⟨c⟩ := hf v
  exact ⟨tiltProEtaleChart c⟩

end MathlibExt.AlgebraicGeometry.PerfectoidProEtaleTilting

namespace WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting

open MathlibExt.AlgebraicGeometry.PerfectoidUntiltingSites

/-- Tilting preserves étale maps: for a prime $p$, the tilt of every étale map of affine perfectoid
untilts is étale. -/
public theorem tiltingPreservesEtale (p : ℕ) [Fact p.Prime] : PreservesEtale p := fun f hf ↦
  MathlibExt.AlgebraicGeometry.PerfectoidProEtaleTilting.isEtale_tilted f hf

/-- Tilting preserves pro-étale maps: for a prime $p$, the tilt of every pro-étale map of affine
perfectoid untilts is pro-étale. -/
public theorem tiltingPreservesProEtale (p : ℕ) [Fact p.Prime] :
    PreservesProEtale p := fun f hf ↦
  MathlibExt.AlgebraicGeometry.PerfectoidProEtaleTilting.isProEtale_tilted f hf

end WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting
