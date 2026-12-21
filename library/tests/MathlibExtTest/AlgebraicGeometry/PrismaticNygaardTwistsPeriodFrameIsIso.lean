/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PrismaticNygaardTwistsPeriodFrameIsIso

/-!
# Period frame coordinates

Every compatible conormal family has a unique period-frame coordinate, and the
inverse frame sends the period vector to the scalar one.
-/

open CategoryTheory
open MathlibExt.RingTheory MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.AlgebraicGeometry.PrismaticBreuilKisinSeeds
open MathlibExt.AlgebraicGeometry.PrismaticPeriodFrames
open WantedExt.AlgebraicGeometry.PrismaticNygaardTwists

section

variable (p : ℕ) [Fact p.Prime] (P : Prism.{0} p)
  (hPerfect : Function.Bijective (DeltaRing.frobenius p P.ring))
  (L : ClassicalSeed p P) (G : Generator p P hPerfect)

example (x : L.tower.SeedModule) :
    ∃! a : P.ring, ∀ n : ℕ,
      a • (periodIdeal p P n).toCotangent ⟨G.product n, G.product_mem n⟩ = x.val n := by
  let := periodFrameIsIso p P hPerfect L G
  let f := frameHom p P hPerfect L G
  have hx : f (inv f x) = x := by
    change (inv f ≫ f) x = x
    rw [IsIso.inv_hom_id]
    rfl
  refine ⟨inv f x, fun n ↦ congrArg (fun z : L.tower.SeedModule ↦ z.val n) hx, ?_⟩
  intro a ha
  have hax : f a = x := Subtype.ext (funext ha)
  have h := congrArg (fun z ↦ inv f z) hax
  change (f ≫ inv f) a = inv f x at h
  rw [IsIso.hom_inv_id] at h
  exact h

example :
    let := periodFrameIsIso p P hPerfect L G
    inv (frameHom p P hPerfect L G) (G.vector L.tower) = (1 : P.ring) := by
  let := periodFrameIsIso p P hPerfect L G
  let f := frameHom p P hPerfect L G
  have hone : f (1 : P.ring) = G.vector L.tower := one_smul _ _
  change inv f (G.vector L.tower) = _
  rw [← hone]
  change (f ≫ inv f) (1 : P.ring) = _
  rw [IsIso.hom_inv_id]
  rfl

end
