/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite residue fields in finite extensions of discrete valuation rings

Let `O` be a discrete valuation ring with fraction field `K` and residue field `k`, and `O'` a
local domain with an injective local homomorphism `O → O'`, that is, one whose maximal ideal meets
`O` in the maximal ideal of `O`. Elements of `O'` whose residues are linearly independent over `k`
are linearly independent over `O` (`IsDiscreteValuationRing.linearIndependent_of_residue`): `O'`
is torsion-free, hence flat, over `O`, so this is Mathlib's
`Module.IsLocalRing.linearIndependent_of_flat` read through the residue map
`k ⊗[O] O' → ResidueField O'`. Hence, when `O'` embeds in a finite
extension `K'` of `K` compatibly with `O → K → K'`, the residue field of `O'` is finite when `k`
is (`IsDiscreteValuationRing.finite_residueField_of_finiteDimensional`). Unlike Mathlib's
`Ideal.inertiaDeg_le_finrank`, `O'` need not be finite over `O`.
-/

@[expose] public section

set_option autoImplicit false

open IsLocalRing

/-- Let `O` be a discrete valuation ring with residue field `k`, and `O'` a local domain with an
injective local ring homomorphism `algebraMap O O'`. If `x : ι → O'` has residues
`residue O' (x i)` linearly independent over `k` (for the `k`-module structure of the residue field
of `O'` induced by `O → O'`), then `x` is linearly independent over `O`. The index type `ι` is
arbitrary. This is Mathlib's `Module.IsLocalRing.linearIndependent_of_flat`, since `O'` is
torsion-free, hence flat, over `O`, and the residues factor through `k ⊗[O] O'`. -/
theorem IsDiscreteValuationRing.linearIndependent_of_residue {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {O' : Type*} [CommRing O'] [IsDomain O']
    [IsLocalRing O'] [Algebra O O'] [IsLocalHom (algebraMap O O')]
    (hinj : Function.Injective (algebraMap O O')) {ι : Type*} (x : ι → O')
    (hx : LinearIndependent (ResidueField O) fun i => residue O' (x i)) :
    LinearIndependent O x := by
  have : Module.IsTorsionFree O O' := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  refine Module.IsLocalRing.linearIndependent_of_flat x (LinearIndependent.of_comp
    (LinearMap.liftBaseChange (ResidueField O)
      (IsScalarTower.toAlgHom O O' (ResidueField O')).toLinearMap) ?_)
  convert hx using 1
  ext i
  simp

/-- Let `O` be a discrete valuation ring with fraction field `K` and finite residue field, `K'` a
finite extension of `K`, and `O'` a local domain with an `O`-algebra structure and an injective
ring homomorphism `O' → K'` such that `O → O' → K'` equals `O → K → K'`. If the maximal ideal of
`O'` meets `O` in the maximal ideal of `O` (`(maximalIdeal O').comap (algebraMap O O') =
maximalIdeal O`), then the residue field of `O'` is finite. `O'` need not be finite over `O`. -/
theorem IsDiscreteValuationRing.finite_residueField_of_finiteDimensional {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (K : Type*) [Field K] [Algebra O K]
    [IsFractionRing O K] {K' : Type*} [Field K'] [Algebra K K'] [Algebra O K']
    [IsScalarTower O K K'] [FiniteDimensional K K'] {O' : Type*} [CommRing O'] [IsDomain O']
    [IsLocalRing O'] [Algebra O O'] [Algebra O' K'] [IsScalarTower O O' K']
    (hO' : Function.Injective (algebraMap O' K'))
    (hm : (IsLocalRing.maximalIdeal O').comap (algebraMap O O') = IsLocalRing.maximalIdeal O)
    [Finite (ResidueField O)] : Finite (ResidueField O') := by
  classical
  have : IsLocalHom (algebraMap O O') :=
    ((IsLocalRing.local_hom_tfae (algebraMap O O')).out 5 1).mp hm
  have hOK' : Function.Injective (algebraMap O K') := by
    rw [IsScalarTower.algebraMap_eq O K K']
    exact (algebraMap K K').injective.comp (IsFractionRing.injective O K)
  have hinj : Function.Injective (algebraMap O O') := by
    intro a b h
    apply hOK'
    rw [IsScalarTower.algebraMap_apply O O' K', h, ← IsScalarTower.algebraMap_apply]
  have hrank : Module.rank (ResidueField O) (ResidueField O') ≤ Module.finrank K K' := by
    refine rank_le fun s hs => ?_
    have hsurj : ∀ y : ResidueField O', ∃ x : O', residue O' x = y := residue_surjective
    choose x hx using hsurj
    have h1 : LinearIndependent O fun i : s => x i :=
      IsDiscreteValuationRing.linearIndependent_of_residue hinj _ (by simpa [hx] using hs)
    have h2 : LinearIndependent O fun i : s => algebraMap O' K' (x i) :=
      h1.map' (IsScalarTower.toAlgHom O O' K').toLinearMap
        (LinearMap.ker_eq_bot.mpr hO')
    have h3 := (LinearIndependent.iff_fractionRing O K).mp h2
    simpa using h3.fintype_card_le_finrank
  have : Module.Finite (ResidueField O) (ResidueField O') :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  exact Module.finite_of_finite (ResidueField O)
