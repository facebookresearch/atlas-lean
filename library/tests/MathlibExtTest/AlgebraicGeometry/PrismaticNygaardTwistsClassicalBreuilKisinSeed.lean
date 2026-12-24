/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PrismaticNygaardTwistsClassicalBreuilKisinSeed

/-!
# Divided transitions and reduction of the classical Breuil–Kisin seed
-/

open MathlibExt.RingTheory MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.AlgebraicGeometry.PrismaticBreuilKisinSeeds
open WantedExt.AlgebraicGeometry.PrismaticNygaardTwists

variable (p : ℕ) [Fact p.Prime] (P : Prism.{0} p)
  (hPerfect : Function.Bijective (DeltaRing.frobenius p P.ring))
  (hTorsionFree : Function.Injective (fun x : P.Residue ↦ (p : P.Residue) * x))

include hPerfect in
example : ∃ d ∈ P.ideal, IsUnit (DeltaRing.delta p d) := by
  obtain ⟨d, he, _, hu⟩ := exists_distinguished_generator P hPerfect
  exact ⟨d, he.symm ▸ Ideal.subset_span (Set.mem_singleton d), hu⟩

local notation "L" => classicalBreuilKisinSeed p P hPerfect hTorsionFree

include hPerfect hTorsionFree in
example (n : ℕ) (x : (periodIdeal p P (n + 1)).Cotangent) :
    ∃! y : (periodIdeal p P n).Cotangent, (p : P.ring) • y = ordinaryTransition p P n x := by
  exact ⟨(L).tower.transition n x, (L).tower.normalization n x,
    fun _ hy ↦ (L).tower.p_regular n (hy.trans ((L).tower.normalization n x).symm)⟩

example (z : (L).tower.SeedModule) (x : periodIdeal p P 0)
    (hx : (periodIdeal p P 0).toCotangent x = z.val 0) (y : P.Residue)
    (hy : (p : P.Residue) * y = Ideal.Quotient.mk P.ideal x.val) :
    (L).reduction.reduction z - y ∈ Ideal.span {(p : P.Residue)} := by
  have he := (L).reduction.reduction_projection 0 z
  rw [← hx, (L).reduction.coefficient_generator 0 x y (by simpa using hy)] at he
  simpa [DividedConormalTower.residueIdeal] using Ideal.Quotient.eq.mp he

example : Nonempty ((L).tower.SeedModule ≃ₗ[P.ring] P.ring) := by
  let := (L).invertible
  exact Module.Invertible.free_iff_linearEquiv.mp (L).free
