/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Exterior envelopes in a product of algebras

The coefficient of each exterior basis vector can be tested at individual coordinates,
even when the algebra in the first tensor factor is a subalgebra of an infinite product.
-/

namespace LieAlgebra.BoundedEngel.Internal

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K : Type} [Field K]

private theorem map_coordinate {A C D : Type} [Ring A] [Ring C] [Ring D]
    [Algebra K A] [Algebra K C] [Algebra K D] (f : A →ₐ[K] C) {ι : Type} [DecidableEq ι]
    (e : Module.Basis ι K D) (w : A ⊗[K] D) (i : ι) :
    f (TensorProduct.equivFinsuppOfBasisRight e w i) =
      TensorProduct.equivFinsuppOfBasisRight e
        (Algebra.TensorProduct.map f (AlgHom.id K D) w) i := by
  induction w using TensorProduct.inductionOn with
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
  | add _ _ hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

private theorem eq_zero_of_project {B : ℕ → Type} [∀ N, Ring (B N)] [∀ N, Algebra K (B N)]
    (B₀ : Subalgebra K (∀ N, B N)) {D : Type} [Ring D] [Algebra K D] (w : B₀ ⊗[K] D)
    (h : ∀ N, Algebra.TensorProduct.map ((Pi.evalAlgHom K B N).comp B₀.val)
      (AlgHom.id K D) w = 0) : w = 0 := by
  classical
  let e := Module.Free.chooseBasis K D
  apply (TensorProduct.equivFinsuppOfBasisRight e).injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  apply Subtype.ext
  funext N
  have he := map_coordinate ((Pi.evalAlgHom K B N).comp B₀.val) e w i
  rw [h N, map_zero] at he
  exact he

/-- The envelope power bound passes from each factor to any subalgebra of their product. -/
public theorem envelope_of_pi (n : ℕ) {B : ℕ → Type} [∀ N, Ring (B N)] [∀ N, Algebra K (B N)]
    (E O : ∀ N, Submodule K (B N))
    (henv : ∀ N, ∀ j : ℕ,
      ∀ z ∈ LieSubalgebra.lieSpan K (B N ⊗[K] ExteriorAlgebra K (Fin j → K))
        ({z | ∃ x ∈ E N, z = x ⊗ₜ[K] 1} ∪
          {z | ∃ x ∈ O N, ∃ v : Fin j → K, z = x ⊗ₜ[K] ExteriorAlgebra.ι K v}), z ^ n = 0)
    (B₀ : Subalgebra K (∀ N, B N)) :
    ∀ j : ℕ, ∀ z ∈ LieSubalgebra.lieSpan K (B₀ ⊗[K] ExteriorAlgebra K (Fin j → K))
      ({z | ∃ x ∈ (Submodule.pi Set.univ E).comap B₀.val.toLinearMap, z = x ⊗ₜ[K] 1} ∪
       {z | ∃ x ∈ (Submodule.pi Set.univ O).comap B₀.val.toLinearMap,
         ∃ v : Fin j → K, z = x ⊗ₜ[K] ExteriorAlgebra.ι K v}), z ^ n = 0 := by
  intro j z hz
  apply eq_zero_of_project B₀
  intro N
  rw [map_pow]
  apply henv N j
  let D := ExteriorAlgebra K (Fin j → K)
  let f := (Pi.evalAlgHom K B N).comp B₀.val
  let F := Algebra.TensorProduct.map f (AlgHom.id K D)
  let T := LieSubalgebra.lieSpan K (B N ⊗[K] D) ({z | ∃ x ∈ E N, z = x ⊗ₜ[K] 1} ∪
    {z | ∃ x ∈ O N, ∃ v : Fin j → K, z = x ⊗ₜ[K] ExteriorAlgebra.ι K v})
  change z ∈ T.comap F.toLieHom
  refine LieSubalgebra.lieSpan_le.mpr ?_ hz
  rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, v, rfl⟩)
  · apply (LieSubalgebra.mem_comap _ _).mpr
    apply LieSubalgebra.subset_lieSpan
    exact .inl ⟨f x, Submodule.mem_pi.mp hx N trivial,
      by simp only [F, AlgHom.toLieHom_apply, Algebra.TensorProduct.map_tmul, map_one]⟩
  · apply (LieSubalgebra.mem_comap _ _).mpr
    apply LieSubalgebra.subset_lieSpan
    exact .inr ⟨f x, Submodule.mem_pi.mp hx N trivial, v,
      by simp only [F, AlgHom.toLieHom_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]⟩

end LieAlgebra.BoundedEngel.Internal
