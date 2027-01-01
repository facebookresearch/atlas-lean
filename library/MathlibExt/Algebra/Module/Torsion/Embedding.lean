/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Embedding finite torsion-free modules into finite free modules

The result is promoted from `FullProof.torsionfree_embedding` in the repository's
`FormalizedPapers.TheoreticalComputerScience.Haah2013.FractalGenerators.Basic` formalization
of Haah, *Commuting Pauli Hamiltonians as maps between free modules* (arXiv:1204.1063v4).
That version assumes a Noetherian domain and uses Noetherianity to obtain a finite presentation.
The proof here clears the denominators of a finite generating family instead, so the Noetherian
hypothesis is dropped and the Noetherian-domain statement is a special case.
-/

public section

open scoped nonZeroDivisors

namespace Module.IsTorsionFree

/-- A finitely generated torsion-free module over a domain admits a linear embedding into a
finite free module. The proof clears the denominators of the coordinates of a finite generating
family in a basis of the localized module over the fraction field. The case of a Noetherian
domain, where one can instead clear denominators using a finite presentation, is a special case. -/
theorem exists_injective_linearMap_fin {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] :
    ∃ (n : ℕ) (f : M →ₗ[R] (Fin n → R)), Function.Injective f := by
  let K := FractionRing R
  let V := LocalizedModule R⁰ M
  let η := LocalizedModule.mkLinearMap R⁰ M
  have hη : Function.Injective η :=
    (IsLocalizedModule.injective_iff_isRegular R⁰ η).mpr
      fun s ↦ (IsRegular.of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp s.property)).isSMulRegular
  have : Module.Finite K V := Module.Finite.equiv (IsLocalizedModule.isBaseChange R⁰ K η).equiv
  let n := Module.finrank K V
  let e : V ≃ₗ[K] (Fin n → K) := (Module.finBasis K V).equivFun
  let g : M →ₗ[R] (Fin n → K) := e.toLinearMap.restrictScalars R ∘ₗ η
  let coord : (Fin n → R) →ₗ[R] (Fin n → K) :=
    LinearMap.pi fun i ↦ (Algebra.linearMap R K).comp (LinearMap.proj i)
  have hcoord : Function.Injective coord := fun x y h ↦
    funext fun i ↦ IsFractionRing.injective R K (congrFun h i)
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples R⁰
    (Finset.univ : Finset (Fin k × Fin n)) (fun ij ↦ g (s ij.1) ij.2)
  have hle : LinearMap.range ((b : R) • g) ≤ LinearMap.range coord := by
    rw [LinearMap.range_eq_map, ← hs, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    choose a ha using fun j ↦ hb (i, j) (Finset.mem_univ _)
    refine ⟨a, funext fun j ↦ ?_⟩
    simp only [coord, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_proj, Function.eval, Algebra.linearMap_apply, LinearMap.smul_apply,
      Pi.smul_apply]
    rw [ha j]
  let h : M →ₗ[R] LinearMap.range coord := ((b : R) • g).codRestrict _ fun x ↦ hle ⟨x, rfl⟩
  refine ⟨n, (LinearEquiv.ofInjective coord hcoord).symm.toLinearMap ∘ₗ h, ?_⟩
  have hb0 : algebraMap R K (b : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
  intro x y hxy
  have hxy' : h x = h y := (LinearEquiv.ofInjective coord hcoord).symm.injective hxy
  have hxy'' : (b : R) • g x = (b : R) • g y := congrArg Subtype.val hxy'
  rw [← algebraMap_smul K, ← algebraMap_smul K (b : R) (g y)] at hxy''
  exact hη (e.injective (smul_right_injective _ hb0 hxy''))

end Module.IsTorsionFree
