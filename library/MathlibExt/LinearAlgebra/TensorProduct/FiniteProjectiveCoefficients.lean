/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Finite dual-basis data for projective tensor coefficients

A finite projective module has actual finite generators and a linear
section of their finite-free presentation. The resulting coordinate maps
reconstruct each element. This data supplies finite formulas for tensor
coefficients; no product comparison isomorphism is an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped TensorProduct

universe u v

namespace Module

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Actual finite projective coefficient data, with its reconstruction law. -/
structure FiniteDualBasis where
  width : ℕ
  vector : Fin width → M
  coordinate : M →ₗ[R] (Fin width → R)
  reconstruct : ∀ m : M, ∑ j, coordinate m j • vector j = m

/-- Finite generation and projectivity earn a finite dual-basis presentation. -/
def FiniteDualBasis.ofFiniteProjective [Module.Finite R M] [Module.Projective R M] :
    FiniteDualBasis (R := R) (M := M) := by
  have hfamily := Module.Finite.exists_fin (R := R) (M := M)
  let n := Classical.choose hfamily
  have hspanning : ∃ v : Fin n → M, Submodule.span R (Set.range v) = ⊤ :=
    Classical.choose_spec hfamily
  let v : Fin n → M := Classical.choose hspanning
  have hv : Submodule.span R (Set.range v) = ⊤ := Classical.choose_spec hspanning
  let π := Fintype.linearCombination R v
  have hπ : LinearMap.range π = ⊤ := by
    rw [Fintype.range_linearCombination]
    exact hv
  have hsection := LinearMap.exists_rightInverse_of_surjective π hπ
  let σ := Classical.choose hsection
  have hσ : π.comp σ = LinearMap.id := Classical.choose_spec hsection
  refine ⟨n, v, σ, ?_⟩
  intro m
  have h := LinearMap.congr_fun hσ m
  simpa only [π, Fintype.linearCombination_apply, LinearMap.comp_apply,
    LinearMap.id_apply] using h

namespace FiniteDualBasis

variable (b : FiniteDualBasis (R := R) (M := M))

/-- The actual coordinate functional of a finite coefficient presentation. -/
def coefficient (j : Fin b.width) : M →ₗ[R] R :=
  (LinearMap.proj j).comp b.coordinate

/-- The finite coefficient decomposition has its literal reconstruction formula. -/
theorem coefficient_reconstruct (m : M) :
    ∑ j, b.coefficient j m • b.vector j = m :=
  b.reconstruct m

/-- Coordinate reconstruction is a linear identity, rather than a chosen
isomorphism to an unrelated coefficient module. -/
theorem presentation_identity :
    (Fintype.linearCombination R b.vector).comp b.coordinate = LinearMap.id := by
  ext m
  exact b.reconstruct m

/-- Tensoring the finite decomposition gives the actual finite coefficient formula. -/
theorem tmul_decomposition {X : Type*} [AddCommGroup X] [Module R X] (m : M) (x : X) :
    m ⊗ₜ[R] x = ∑ j, b.vector j ⊗ₜ[R] (b.coefficient j m • x) := by
  have h := congrArg (fun m' : M => m' ⊗ₜ[R] x) (b.coefficient_reconstruct m).symm
  refine h.trans ?_
  rw [TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl
  intro j _
  exact TensorProduct.smul_tmul (R := R) (R' := R) (M := M) (N := X)
    (b.coefficient j m) (b.vector j) x

end FiniteDualBasis

end Module
