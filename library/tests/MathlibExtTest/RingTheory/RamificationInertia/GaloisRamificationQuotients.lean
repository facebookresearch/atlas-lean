/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.GaloisRamificationQuotients

/-!
# Tests for the ramification groups of a Galois extension of complete discretely valued fields

Exercises for `MathlibExt.RingTheory.RamificationInertia.GaloisRamificationQuotients`: the test
for `G_1` through a uniformizer, the injectivity of `θ_0`, the commutativity of `G_1 / G_2`, and
the solvability of the inertia group and, for a finite residue field, of the Galois group.
-/

open IsLocalRing IsDiscreteValuationRing

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  (A : Type*) {B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Algebra A K] [IsFractionRing A K]
  [PerfectField (ResidueField A)]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra B L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsIntegralClosure B A L]
  [MulSemiringAction Gal(L/K) B] [SMulDistribClass Gal(L/K) B L]

-- An element of the inertia group lies in `G_1` exactly when `σ(ϖ)/ϖ ∈ U_L^1`.
example :
    haveI := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
    ∀ {ϖ : B} (hϖ : Irreducible ϖ) {σ : Gal(L/K)},
      σ ∈ Ideal.ramificationGroup Gal(L/K) (maximalIdeal B) 0 →
        (σ ∈ Ideal.ramificationGroup Gal(L/K) (maximalIdeal B) (1 : ℕ) ↔
          uniformizerRatio hϖ σ ∈ principalUnits B 1) := by
  have := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
  intro ϖ hϖ σ hσ
  have h :=
    Ideal.mem_ramificationGroup_iff_uniformizerRatio_mem_principalUnits_of_isAdicComplete A hϖ hσ
      le_rfl
  exact h.1.trans h.2

-- `θ_0 : G_0 / G_1 → U_L^0 / U_L^1` is injective.
example :
    haveI := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
    ∀ {ϖ : B} (hϖ : Irreducible ϖ),
      Function.Injective (Ideal.ramificationQuotientUnitsHom (G := Gal(L/K)) hϖ 0) := by
  have := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
  intro ϖ hϖ
  exact (Ideal.ramificationQuotientUnitsHom_injective_of_isAdicComplete A hϖ 0).1

-- `G_1 / G_2` is commutative.
example :
    haveI := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
    ∀ {ϖ : B} (_hϖ : Irreducible ϖ) (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p]
      (x y : Ideal.ramificationGroup Gal(L/K) (maximalIdeal B) (1 : ℕ) ⧸
        (Ideal.ramificationGroup Gal(L/K) (maximalIdeal B) ((1 : ℕ) + 1)).subgroupOf
          (Ideal.ramificationGroup Gal(L/K) (maximalIdeal B) (1 : ℕ))),
      x * y = y * x := by
  have := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
  intro ϖ hϖ p _ _ x y
  exact ((Ideal.ramificationQuotient_structure_of_isAdicComplete A hϖ p).2 1 le_rfl).1 x y

-- The Galois group is solvable when the residue field of `K` is finite.
example [Finite (ResidueField A)] (p : ℕ) [Fact p.Prime] :
    haveI := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
    CharP (ResidueField B) p → Group.IsSolvable Gal(L/K) := by
  have := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
  intro _
  exact (Ideal.exists_isComplement'_ramificationGroup_one_of_isAdicComplete (K := K) (L := L) A
    (B := B) p).2.2.2.2.2 inferInstance
