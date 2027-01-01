/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.FiniteGroupAlgebraBasis
public import MathlibExt.RepresentationTheory.GroupAlgebraAugmentationIdeal
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.CharP.Defs
import MathlibExt.RepresentationTheory.PGroupFixedVector
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # Simple modules of finite p-groups in characteristic p -/

namespace SimplePGroup

open scoped MonoidAlgebra
open WantedExt.RepresentationTheory.AugmentationIdeal (augmentationIdeal)

universe u v w

/-- **The only simple module of a finite $p$-group in characteristic $p$.** Let $p$ be prime,
$k$ a field of characteristic $p$ and $G$ a finite $p$-group. Give $k$ the action of $k[G]$
through the augmentation of `WantedExt.RepresentationTheory.AugmentationIdeal.augmentationIdeal`.
Each group element in `MonoidAlgebra.finiteGroupAlgebraBasis` acts as the identity on $k$.
This module is simple, and every simple left $k[G]$-module is $k[G]$-linearly isomorphic to it.
No finiteness assumption on the field or on the module is required.

The fixed vector is supplied by `Representation.exists_ne_zero_forall_apply_eq_of_isPGroup`.

Source: [Peter Webb, *A Course in Finite Group Representation Theory* (author’s prepublication
version of 23 February 2016, Example 1.1.1, p. 2, and §6.2, Proposition 6.2.1, p. 88,
second proof)][webb2016course] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (isSimpleModule_iff_toSpanSingleton_surjective,
Representation.ofModule', MonoidAlgebra.equivariantOfLinearOfComm, LinearMap.bijective_of_ne_zero
and LinearEquiv.ofBijective)][mathlib-v4-36-0]. -/
public theorem classification (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (G : Type v) [Group G] [Finite G] (hG : IsPGroup p G) :
    let ε := (augmentationIdeal G k).val.1
    letI : Module k[G] k := Module.compHom k ε
    (∀ g : G, ∀ c : k, (MonoidAlgebra.finiteGroupAlgebraBasis k G).1 g • c = c) ∧
    IsSimpleModule k[G] k ∧
    ∀ (V : Type w) [AddCommGroup V] [Module k[G] V] [IsSimpleModule k[G] V],
      Nonempty (k ≃ₗ[k[G]] V) := by
  intro ε
  let _ : Module k[G] k := Module.compHom k ε
  have basis_act (g : G) (c : k) : (MonoidAlgebra.single g 1 : k[G]) • c = c := by
    rw [ε.toModule_smul, (augmentationIdeal G k).property.1]
    simp
  have constants (c : k) : ε (algebraMap k k[G] c) = c :=
    (Bialgebra.counitAlgHom k k[G]).commutes c
  have : IsScalarTower k k[G] k := IsScalarTower.of_algebraMap_smul fun c a => by
    rw [ε.toModule_smul, constants, smul_eq_mul]
  have simple : IsSimpleModule k[G] k := by
    refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, ?_⟩
    intro x hx y
    refine ⟨algebraMap k k[G] (y / x), ?_⟩
    rw [LinearMap.toSpanSingleton_apply, IsScalarTower.algebraMap_smul, smul_eq_mul,
      div_mul_cancel₀ _ hx]
  refine ⟨basis_act, simple, ?_⟩
  intro V _ _ _
  let _ : Module k V := Module.compHom V (algebraMap k k[G])
  have : IsScalarTower k k[G] V := IsScalarTower.of_compHom k k[G] V
  have : Nontrivial V := IsSimpleModule.nontrivial k[G] V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let ρ := Representation.ofModule' (k := k) (G := G) V
  obtain ⟨w, hw, hfix⟩ := Representation.exists_ne_zero_forall_apply_eq_of_isPGroup hG ρ hv
  have fixed (g : G) : (MonoidAlgebra.single g 1 : k[G]) • w = w := hfix g
  let f : k →ₗ[k[G]] V := MonoidAlgebra.equivariantOfLinearOfComm
    (LinearMap.toSpanSingleton k V w) fun g c => by
      rw [basis_act, LinearMap.toSpanSingleton_apply, smul_algebra_smul_comm, fixed]
  have hne : f ≠ 0 := by
    intro h
    have hz : (1 : k) • w = 0 := DFunLike.congr_fun h 1
    exact hw (by simpa using hz)
  exact ⟨LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hne)⟩

end SimplePGroup
