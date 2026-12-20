/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.ModuleCycleClassImageCriterion
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Reaching every class without reaching every cycle

The short complex has middle term \((\mathbb Z/9)^2\), incoming map
\(x\mapsto(x,0)\), and zero outgoing map. The second-coordinate section misses
cycles with nonzero first coordinate, but every cycle differs from its image by
an actual boundary. Its composite with the native homology class map is epi.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ModNineCycleClassRepresentatives

abbrev A := ZMod 9

/-- The native first-coordinate inclusion is the incoming boundary map.

It sends \(x\) to \((x,0)\). -/
def firstInclusion : A →ₗ[A] A × A :=
  LinearMap.inl A A A

/-- The short complex has all pairs as cycles and first-coordinate boundaries.

It is \(A\xrightarrow{(1,0)}A^2\xrightarrow0 A\). -/
def pairRow : ShortComplex (ModuleCat A) :=
  ShortComplex.moduleCatMk firstInclusion (0 : A × A →ₗ[A] A)
    (by exact LinearMap.zero_comp _)

/-- The second-coordinate section gives a map into the actual native cycle object.

It sends \(y\) to the cycle represented by \((0,y)\). -/
noncomputable def secondCycleMap : ModuleCat.of A A ⟶ pairRow.cycles :=
  pairRow.liftCycles (ModuleCat.ofHom (LinearMap.inr A A A)) (by
    change _ ≫ 0 = 0
    simp only [comp_zero])

/-- The cycle inclusion records the literal second-coordinate map.

Thus \(\iota\,s(y)=(0,y)\). -/
theorem secondCycleMap_value (y : A) : pairRow.iCycles (secondCycleMap y) = (0, y) := by
  have h := pairRow.liftCycles_i
    (ModuleCat.ofHom (LinearMap.inr A A A)) (by change _ ≫ 0 = 0; simp only [comp_zero])
  exact congrArg (fun f : ModuleCat.of A A ⟶ pairRow.X₂ => f y) h

/-- The second-coordinate map is not an epimorphism onto all cycles.

The cycle represented by \((1,0)\) has no second-coordinate preimage. -/
theorem secondCycleMap_not_epi : ¬ Epi secondCycleMap := by
  intro h
  let z : pairRow.cycles := pairRow.moduleCatCyclesIso.inv ⟨(1, 0), by rfl⟩
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective secondCycleMap).mp h z
  have hz : pairRow.iCycles z = (1, 0) := by
    simpa only [z] using
      pairRow.moduleCatCyclesIso_inv_iCycles_apply ⟨(1, 0), by rfl⟩
  have hv := (secondCycleMap_value y).symm.trans ((congrArg pairRow.iCycles hy).trans hz)
  have hn : (0 : A) = 1 := congrArg Prod.fst hv
  norm_num at hn
  all_goals exact absurd hn (by decide)

/-- Every cycle differs from a second-coordinate representative by an actual boundary.

For \(z=(x,y)\), the difference \(z-s(y)\) is the cycle of the
incoming boundary \((x,0)\), and its native homology class is zero. -/
theorem every_cycle_second_representative (z : pairRow.cycles) :
    ∃ y : A, pairRow.homologyπ (z - secondCycleMap y) = 0 := by
  refine ⟨(pairRow.iCycles z).2, ?_⟩
  have hz : z - secondCycleMap (pairRow.iCycles z).2 =
      pairRow.toCycles (pairRow.iCycles z).1 := by
    have hinj := (ModuleCat.mono_iff_injective pairRow.iCycles).mp
      (inferInstance : Mono pairRow.iCycles)
    apply hinj
    rw [map_sub, secondCycleMap_value]
    have h := pairRow.toCycles_i
    have hv := congrArg (fun f : pairRow.X₁ ⟶ pairRow.X₂ => f (pairRow.iCycles z).1) h
    change pairRow.iCycles (pairRow.toCycles (pairRow.iCycles z).1) =
      ((pairRow.iCycles z).1, 0) at hv
    rw [hv]
    apply Prod.ext
    · change (pairRow.iCycles z).1 - 0 = (pairRow.iCycles z).1
      simp only [sub_zero]
    · change (pairRow.iCycles z).2 - (pairRow.iCycles z).2 = 0
      simp only [sub_self]
  rw [hz]
  exact congrArg (fun f : pairRow.X₁ ⟶ pairRow.homology => f (pairRow.iCycles z).1)
    pairRow.toCycles_comp_homologyπ

/-- The composite from the second-coordinate section to homology is epi.

This follows from the actual representatives modulo boundaries, despite the
failure of epi on the full cycle object. -/
theorem secondCycleMap_homology_epi : Epi (pairRow.cycleClassMap secondCycleMap) :=
  (pairRow.cycleClassMap_epi_iff secondCycleMap).mpr every_cycle_second_representative

end ModNineCycleClassRepresentatives
