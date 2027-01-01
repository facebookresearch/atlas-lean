/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationallyNoetherian
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Tests for equationally Noetherian linear groups and free groups

The theorems are applied to free groups of finite and of uncountable rank, to their subgroups and to
subgroups of `SL(m, ℤ)`. The equations `a * x = x * a`, whose coefficients `a` run through a set
`A`, show that the centralizer of `A` is the centralizer of a finite subset of `A`. This fails in an
infinite power of the symmetric group on three letters, so linearity cannot be dropped.
-/

namespace MathlibExtTest.GroupTheory.EquationallyNoetherian

open MathlibExt.GroupTheory
open Monoid (Coprod)

/-- Every system of equations over `G` in the unknowns `x₀, …, xₙ₋₁` has an equivalent finite
subsystem. -/
def FiniteSubsystems (G : Type*) [Group G] : Prop :=
  ∀ (n : ℕ) (S : Set (Coprod G (FreeGroup (Fin n)))), ∃ S₀ ⊆ S, S₀.Finite ∧
    ∀ x : Fin n → G, (∀ w ∈ S₀, Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w = 1) ↔
      ∀ w ∈ S, Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w = 1

theorem finiteSubsystems_of_isFreeGroup (G : Type*) [Group G] [IsFreeGroup G] :
    FiniteSubsystems G := fun _ S =>
  let ⟨S₀, hS, hf, h⟩ := equationallyNoetherian_of_isFreeGroup S
  ⟨S₀, hS, hf, Set.ext_iff.mp h⟩

theorem finiteSubsystems_of_injective {G R : Type*} [Group G] [CommRing R] [IsNoetherianRing R]
    {m : ℕ} (φ : G →* Matrix.SpecialLinearGroup (Fin m) R) (hφ : Function.Injective φ) :
    FiniteSubsystems G := fun _ S =>
  let ⟨S₀, hS, hf, h⟩ := equationallyNoetherian_of_injective_generalLinearGroup
    (Matrix.SpecialLinearGroup.toGL.comp φ) (Matrix.SpecialLinearGroup.toGL_injective.comp hφ) S
  ⟨S₀, hS, hf, Set.ext_iff.mp h⟩

example (n : ℕ) : FiniteSubsystems (FreeGroup (Fin n)) := finiteSubsystems_of_isFreeGroup _

example : FiniteSubsystems (FreeGroup (Set ℕ)) := finiteSubsystems_of_isFreeGroup _

example {α : Type*} (H : Subgroup (FreeGroup α)) : FiniteSubsystems H :=
  finiteSubsystems_of_isFreeGroup _

example {m : ℕ} (H : Subgroup (Matrix.SpecialLinearGroup (Fin m) ℤ)) : FiniteSubsystems H :=
  finiteSubsystems_of_injective H.subtype H.subtype_injective

/-- The centralizer of a set is the centralizer of one of its finite subsets. -/
theorem FiniteSubsystems.centralizer {G : Type*} [Group G] (hG : FiniteSubsystems G) (A : Set G) :
    ∃ A₀ ⊆ A, A₀.Finite ∧ Subgroup.centralizer A₀ = Subgroup.centralizer A := by
  let e (a : G) : Coprod G (FreeGroup (Fin 1)) :=
    Coprod.inl a * Coprod.inr (.of 0) * (Coprod.inl a)⁻¹ * (Coprod.inr (.of 0))⁻¹
  have he (a x : G) :
      Coprod.lift (MonoidHom.id G) (FreeGroup.lift fun _ => x) (e a) = 1 ↔ a * x = x * a := by
    simp [e, mul_inv_eq_iff_eq_mul]
  obtain ⟨A₀, hA, hf, h⟩ := Set.exists_subset_image_finite_and.mp (hG 1 (e '' A))
  refine ⟨A₀, hA, hf, Subgroup.ext fun x => ?_⟩
  simpa only [Set.forall_mem_image, he, ← Subgroup.mem_centralizer_iff] using h fun _ => x

/-- In an infinite power of the symmetric group on three letters, no finite subset of the
transpositions `(0 1)` of the factors has the same centralizer as all of them. -/
example : ¬ FiniteSubsystems (ℕ → Equiv.Perm (Fin 3)) := by
  intro hG
  let f (i : ℕ) : ℕ → Equiv.Perm (Fin 3) := Pi.mulSingle i (Equiv.swap 0 1)
  obtain ⟨I, -, hI, h⟩ := Set.exists_subset_image_finite_and.mp (hG.centralizer (f '' Set.univ))
  obtain ⟨j, hj⟩ := hI.exists_notMem
  have hx : Pi.mulSingle j (Equiv.swap 1 2) ∈ Subgroup.centralizer (f '' I) := by
    rintro _ ⟨i, hi, rfl⟩
    exact Pi.mulSingle_commute (ne_of_mem_of_not_mem hi hj) _ _
  rw [h] at hx
  have h1 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 * Equiv.swap 0 1 := by
    simpa [f] using congrFun (hx _ ⟨j, trivial, rfl⟩) j
  exact absurd h1 (by decide)

end MathlibExtTest.GroupTheory.EquationallyNoetherian
