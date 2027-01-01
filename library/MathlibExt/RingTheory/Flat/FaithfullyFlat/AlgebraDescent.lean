/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_Algebra_bijective_tensorProduct_equalizer_of_faithfullyFlat_of_descentDatum.lean`
and
`P2M/Sol/S_Algebra_bijective_tensorProduct_equalizer_of_faithfullyFlat_of_descentDatum.lean`
and
`Theorems/Thm_Module_FaithfullyFlat_isBaseChange_eqLocus_of_descentDatum.lean`
and
`P2M/Sol/S_Module_FaithfullyFlat_isBaseChange_eqLocus_of_descentDatum.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

@[expose] public section

set_option autoImplicit false

open TensorProduct Algebra.TensorProduct

namespace FaithfullyFlatDescentAux

variable {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra A B]
  {N : Type*} [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
  (φ : N ⊗[A] B ≃ₗ[A] B ⊗[A] N)

private noncomputable abbrev δ : N →ₗ[A] B ⊗[A] N :=
  (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N) ∘ₗ (TensorProduct.mk A N B).flip 1

private noncomputable abbrev ι : N →ₗ[A] B ⊗[A] N := TensorProduct.mk A B N 1

private noncomputable abbrev Msub : Submodule A N := LinearMap.eqLocus (δ φ) ι

private theorem δ_apply (n : N) : δ φ n = φ (n ⊗ₜ 1) := rfl

private theorem ι_apply (n : N) : ι n = (1 : B) ⊗ₜ[A] n := rfl

private theorem mem_Msub {n : N} : n ∈ Msub φ ↔ φ (n ⊗ₜ 1) = 1 ⊗ₜ n := Iff.rfl

private theorem δ_smul_of_mem (hφ₁ : ∀ (b : B) (x : N ⊗[A] B), φ (b • x) = b • φ x)
    {m : N} (hm : m ∈ Msub φ) (b : B) : δ φ (b • m) = b ⊗ₜ m := by
  rw [δ_apply, show (b • m) ⊗ₜ[A] (1 : B) = b • (m ⊗ₜ[A] (1 : B)) from
    (TensorProduct.smul_tmul' b m (1 : B)).symm, hφ₁, (mem_Msub φ).mp hm, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

private theorem lTensor_δ_δ
    (hcoc : (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).lTensor B ∘ₗ (TensorProduct.assoc A B N B).toLinearMap ∘ₗ
        (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).rTensor B =
      (TensorProduct.comm A N B).toLinearMap.lTensor B ∘ₗ (TensorProduct.assoc A B N
          B).toLinearMap ∘ₗ
        (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).rTensor B ∘ₗ (TensorProduct.assoc A N B B).symm.toLinearMap ∘ₗ
        (TensorProduct.comm A B B).toLinearMap.lTensor N ∘ₗ (TensorProduct.assoc A N B
            B).toLinearMap)
    (n : N) : (δ φ).lTensor B (δ φ n) = ι.lTensor B (δ φ n) := by
  have h := LinearMap.congr_fun hcoc ((n ⊗ₜ[A] (1 : B)) ⊗ₜ[A] (1 : B))
  have e1 : ∀ z : B ⊗[A] N, (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).lTensor B
      (TensorProduct.assoc A B N B (z ⊗ₜ (1 : B))) = (δ φ).lTensor B z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul b n' => simp [δ_apply]
  have e2 : ∀ z : B ⊗[A] N, (TensorProduct.comm A N B).toLinearMap.lTensor B
      (TensorProduct.assoc A B N B (z ⊗ₜ (1 : B))) = ι.lTensor B z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul b n' => simp [ι_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul,
    TensorProduct.assoc_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul] at h
  rw [e1, e2] at h
  exact h

private theorem isBaseChange_Msub [Module.FaithfullyFlat A B] (hφ₁ : ∀ (b : B) (x : N ⊗[A] B), φ (b
    • x) = b • φ x)
    (hcoc : (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).lTensor B ∘ₗ (TensorProduct.assoc A B N B).toLinearMap ∘ₗ
        (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).rTensor B =
      (TensorProduct.comm A N B).toLinearMap.lTensor B ∘ₗ (TensorProduct.assoc A B N
          B).toLinearMap ∘ₗ
        (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).rTensor B ∘ₗ (TensorProduct.assoc A N B B).symm.toLinearMap ∘ₗ
        (TensorProduct.comm A B B).toLinearMap.lTensor N ∘ₗ (TensorProduct.assoc A N B
            B).toLinearMap) :
    IsBaseChange B (Msub φ).subtype := by
  let θ : B ⊗[A] Msub φ →ₗ[B] N := (Msub φ).subtype.liftBaseChange B
  let κ : B ⊗[A] Msub φ →ₗ[A] B ⊗[A] N := (Msub φ).subtype.lTensor B
  have hδθ : ∀ y, δ φ (θ y) = κ y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      simp only [θ, κ, LinearMap.liftBaseChange_tmul, LinearMap.lTensor_tmul,
          Submodule.subtype_apply]
      exact δ_smul_of_mem φ hφ₁ m.2 b
  have hκ : Function.Injective κ :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (Msub φ).injective_subtype
  have hδ : Function.Injective (δ φ) := φ.injective.comp <|
    (TensorProduct.comm A B N).injective.comp
      (Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) N)
  have hθ : Function.Bijective θ := by
    constructor
    · intro y₁ y₂ h
      apply hκ
      rw [← hδθ, ← hδθ, h]
    · intro n

      have hmem : δ φ n ∈ LinearMap.eqLocus (TensorProduct.AlgebraTensorModule.lTensor A B (δ φ))
          (TensorProduct.AlgebraTensorModule.lTensor A B ι) := by
        change TensorProduct.AlgebraTensorModule.lTensor A B (δ φ) (δ φ n) =
          TensorProduct.AlgebraTensorModule.lTensor A B ι (δ φ n)
        have := lTensor_δ_δ φ hcoc n
        convert this using 1 <;> rfl
      rw [Module.Flat.eqLocus_lTensor_eq] at hmem
      obtain ⟨y, hy⟩ := hmem
      refine ⟨y, hδ ?_⟩
      rw [hδθ]
      convert hy using 1
      rfl
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective θ hθ) fun m => ?_
  simp [θ, LinearMap.liftBaseChange_tmul]

end FaithfullyFlatDescentAux

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 800000

/-- Effective faithfully flat descent for algebras: the equalizer subalgebra
of a descent datum on an algebra base-changes back to the original algebra. -/
public theorem Algebra.bijective_tensorProduct_equalizer_of_faithfullyFlat_of_descentDatum
    {S : Type*} [CommRing S] (S' : Type*) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    (A' : Type*) [CommRing A'] [Algebra S A'] [Algebra S' A'] [IsScalarTower S S' A']
    (φ : A' ⊗[S] S' ≃ₐ[S] S' ⊗[S] A')

    (hφlin : φ.toAlgHom.comp (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S S' A') (AlgHom.id
        S S')) =
      Algebra.TensorProduct.map (AlgHom.id S S') (IsScalarTower.toAlgHom S S' A'))

    (hφcoc : (Algebra.TensorProduct.map (AlgHom.id S S') φ.toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' A' S').toAlgHom.comp
          (Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S'))) =
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.comm S A'
          S').toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' A' S').toAlgHom.comp
          ((Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S')).comp
            ((Algebra.TensorProduct.assoc S S S A' S' S').symm.toAlgHom.comp
              ((Algebra.TensorProduct.map (AlgHom.id S A') (Algebra.TensorProduct.comm S S'
                  S').toAlgHom).comp
                (Algebra.TensorProduct.assoc S S S A' S' S').toAlgHom)))))
    :
    let A : Subalgebra S A' :=
      AlgHom.equalizer (φ.toAlgHom.comp (Algebra.TensorProduct.includeLeft : A' →ₐ[S] A' ⊗[S] S'))
        (Algebra.TensorProduct.includeRight : A' →ₐ[S] S' ⊗[S] A')
    Function.Bijective (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S S' A') A.val (fun s a
        => Commute.all _ _)) := by
  intro A
  classical

  set φL : A' ⊗[S] S' ≃ₗ[S] S' ⊗[S] A' := φ.toLinearEquiv with hφL
  have φL_apply : ∀ x, φL x = φ x := fun _ => rfl

  have hlin : ∀ (s t : S'), φ (algebraMap S' A' s ⊗ₜ[S] t) = s ⊗ₜ[S] algebraMap S' A' t := by
    intro s t
    have := AlgHom.congr_fun hφlin (s ⊗ₜ[S] t)
    simpa [Algebra.TensorProduct.map_tmul] using this

  have hφ₁ : ∀ (b : S') (x : A' ⊗[S] S'), φL (b • x) = b • φL x := by
    intro b x
    rw [φL_apply, φL_apply, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, map_mul,
      hlin, map_one, Algebra.smul_def]
    rfl

  have hcoc :
      (φL : A' ⊗[S] S' →ₗ[S] S' ⊗[S] A').lTensor S' ∘ₗ
          (_root_.TensorProduct.assoc S S' A' S').toLinearMap ∘ₗ
          (φL : A' ⊗[S] S' →ₗ[S] S' ⊗[S] A').rTensor S' =
        (_root_.TensorProduct.comm S A' S').toLinearMap.lTensor S' ∘ₗ
          (_root_.TensorProduct.assoc S S' A' S').toLinearMap ∘ₗ
          (φL : A' ⊗[S] S' →ₗ[S] S' ⊗[S] A').rTensor S' ∘ₗ
          (_root_.TensorProduct.assoc S A' S' S').symm.toLinearMap ∘ₗ
          (_root_.TensorProduct.comm S S' S').toLinearMap.lTensor A' ∘ₗ
          (_root_.TensorProduct.assoc S A' S' S').toLinearMap :=
    -- Each algebra map in `hφcoc` (`map`, `assoc`, `comm`) is definitionally the
    -- corresponding linear map (`lTensor`/`rTensor`, `assoc`, `comm`) here.
    LinearMap.ext fun w => AlgHom.congr_fun hφcoc w

  have hbc : IsBaseChange S' A.toSubmodule.subtype := by
    rw [AlgHom.equalizer_toSubmodule]
    exact FaithfullyFlatDescentAux.isBaseChange_Msub φL hφ₁ hcoc

  have hfun : ∀ x : S' ⊗[S] ↥A,
      Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S S' A') A.val (fun s a => Commute.all _
          _) x = hbc.equiv x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s a =>
      rw [Algebra.TensorProduct.lift_tmul]
      erw [IsBaseChange.equiv_tmul]
      rw [Algebra.smul_def]
      rfl
    | add x y hx hy => rw [map_add, hx, hy]; erw [map_add]
  have : (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S S' A') A.val (fun s a => Commute.all
      _ _) :
      S' ⊗[S] ↥A → A') = hbc.equiv := funext hfun
  rw [this]
  exact hbc.equiv.bijective
