/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Galois invariants of a base change

* `Algebra.TensorProduct.injective_includeLeft_and_mem_range_iff_forall_map_eq`: for a finite
  Galois extension `k'/k` and a `k`-algebra `A`, the map `A → A ⊗[k] k'`, `a ↦ a ⊗ 1`, is injective
  with image the elements fixed by `Gal(k'/k)` acting on the second factor.

In a basis `1 ⊗ b i` of `k' ⊗[k] A` over `k'`, coming from a basis `b` of `A` over `k`, the Galois
group acts on the coordinates. An element fixed by it has coordinates in the fixed field `k`, so it
comes from `A`. This is also a case of Speiser's lemma
(`IsGaloisGroup.baseChangeInvariantsEquiv`).

Reference: the Stacks project, Varieties, Lemma 33.7.10 (Tag 038B), in its proof.
-/

@[expose] public section

open TensorProduct

namespace Algebra.TensorProduct

variable {k k' A : Type*} [Field k] [Field k'] [Algebra k k'] [Ring A] [Algebra k A]

-- The coordinates of `(σ ⊗ id) x` in the basis `1 ⊗ b i` of `k' ⊗[k] A` over `k'` are the images
-- under `σ` of those of `x`.
private theorem basis_repr_map_algEquiv {ι : Type*} (b : Module.Basis ι k A) (σ : k' ≃ₐ[k] k')
    (x : k' ⊗[k] A) (i : ι) :
    (Algebra.TensorProduct.basis k' b).repr (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A) x)
      i = σ ((Algebra.TensorProduct.basis k' b).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, AlgEquiv.commutes]
    rfl
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

private theorem mem_range_includeRight_iff [FiniteDimensional k k'] [IsGalois k k']
    (x : k' ⊗[k] A) :
    x ∈ Set.range (Algebra.TensorProduct.includeRight : A →ₐ[k] k' ⊗[k] A) ↔
      ∀ σ : k' ≃ₐ[k] k', Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A) x = x := by
  constructor
  · rintro ⟨a, rfl⟩ σ
    simp
  · intro hx
    let b := Module.Free.chooseBasis k A
    let c := Algebra.TensorProduct.basis k' b
    have hfix : ∀ i, c.repr x i ∈ Set.range (algebraMap k k') := fun i =>
      (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => by
        rw [← basis_repr_map_algEquiv b σ x i, hx σ]
    classical
    let f : k' → k := fun z => if h : z ∈ Set.range (algebraMap k k') then h.choose else 0
    have hf : ∀ i, algebraMap k k' (f (c.repr x i)) = c.repr x i := fun i => by
      simp only [f, hfix i, dite_true]
      exact (hfix i).choose_spec
    have hf0 : f 0 = 0 := by
      apply (algebraMap k k').injective
      have h0 : (0 : k') ∈ Set.range (algebraMap k k') := ⟨0, map_zero _⟩
      simp only [f, h0, dite_true, map_zero]
      exact h0.choose_spec
    refine ⟨b.repr.symm (Finsupp.mapRange f hf0 (c.repr x)), ?_⟩
    refine c.ext_elem fun i => ?_
    change c.repr (1 ⊗ₜ _) i = _
    rw [Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
      Module.Basis.repr_symm_apply, Module.Basis.repr_linearCombination, Finsupp.mapRange_apply,
      one_smul, hf]

/-- **Galois invariants of a base change.** Let `k'/k` be a finite Galois extension and `A` a
`k`-algebra, with `Gal(k'/k)` acting on `A ⊗[k] k'` through the second factor. Then
`a ↦ a ⊗ 1` is injective, and its image is the set of elements fixed by `Gal(k'/k)`; that is,
`(A ⊗[k] k')^{Gal(k'/k)} = A`. -/
theorem injective_includeLeft_and_mem_range_iff_forall_map_eq [FiniteDimensional k k']
    [IsGalois k k'] :
    Function.Injective (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] k') ∧
      ∀ x : A ⊗[k] k', x ∈ Set.range (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] k') ↔
        ∀ σ : k' ≃ₐ[k] k', Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom x = x := by
  refine ⟨Algebra.TensorProduct.includeLeft_injective (algebraMap k k').injective, fun x => ?_⟩
  let e := Algebra.TensorProduct.comm k A k'
  have hcomm : ∀ (σ : k' ≃ₐ[k] k') (y : A ⊗[k] k'),
      e (Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom y) =
        Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A) (e y) := fun σ y => by
    induction y using TensorProduct.inductionOn with
    | tmul a r => simp [e]
    | add y z hy hz => simp only [map_add, hy, hz]
  have hrange : x ∈ Set.range (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] k') ↔
      e x ∈ Set.range (Algebra.TensorProduct.includeRight : A →ₐ[k] k' ⊗[k] A) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, by simp [e]⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, e.injective ?_⟩
      rw [← ha]
      simp [e]
  rw [hrange, mem_range_includeRight_iff]
  refine forall_congr' fun σ => ?_
  rw [← hcomm, e.injective.eq_iff]

end Algebra.TensorProduct
